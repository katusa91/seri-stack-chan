# -*- coding: utf-8 -*-
"""쎄리봇 화자(목소리) 등록 화면 + 식별 엔진. 태연봇/stick_relay와 독립이다.

사람마다 목소리를 몇 번 녹음해 두면(등록), 말소리가 들어올 때 '누구 목소리인지' 가려낸다(식별).
  - 엔진: WeSpeaker ResNet34 화자 임베딩(ONNX, 26MB). 처음 쓸 때 한 번 내려받는다. 음성 -> 256차원 벡터 -> 코사인 유사도.
  - 저장: Postgres(DATABASE_URL) 표 seri_speakers. DB가 없으면 메모리에만 저장(재시작하면 사라짐).
  - 화면: GET /seri/speaker   (로그인은 기존 구글 로그인 /api/auth/google 을 그대로 쓴다)
  - API : /api/speaker/{status,list,enroll,test,<id>}  /  /api/speaker/identify, /identify (릴레이와 같은 규격, SERI_SPK_TOKEN 필요)
  - 브리지: xiaozhi_bridge가 같은 프로세스에서 identify_pcm()을 바로 부른다 (XIAOZHI_SPEAKER_LOCAL=1).
환경변수: SERI_SPK_THRESHOLD(기본 0.50, 낮추면 관대) SERI_SPK_TOKEN SERI_SPK_MODEL_URL SERI_SPK_MODEL_PATH
필요 패키지: numpy onnxruntime kaldi-native-fbank
"""
import json, logging, os, tempfile, threading, time, urllib.request
import numpy as np
from flask import Response, jsonify, request

log = logging.getLogger("seri_speaker")
MODEL_URL = os.environ.get("SERI_SPK_MODEL_URL") or (
    "https://github.com/k2-fsa/sherpa-onnx/releases/download/speaker-recongition-models/wespeaker_en_voxceleb_resnet34_LM.onnx")
MODEL_PATH = os.environ.get("SERI_SPK_MODEL_PATH") or os.path.join(tempfile.gettempdir(), "seri_spk", "wespeaker_resnet34_LM.onnx")
THRESHOLD = float(os.environ.get("SERI_SPK_THRESHOLD") or 0.50)
TOKEN = (os.environ.get("SERI_SPK_TOKEN") or "").strip()
MIN_ENROLL_S, MIN_IDENT_S, MAX_S, SR = 3.0, 0.6, 30.0, 16000


# ---------- 엔진 ----------
class _Engine:
    def __init__(self):
        self.sess, self.err, self._lock, self._started = None, "", threading.Lock(), False

    def start(self):
        with self._lock:
            if self._started:
                return
            self._started = True
        threading.Thread(target=self._load, daemon=True).start()

    def _load(self):
        try:
            import onnxruntime as ort
            if not os.path.exists(MODEL_PATH):
                os.makedirs(os.path.dirname(MODEL_PATH), exist_ok=True)
                log.info("[seri_spk] 화자 모델 내려받는 중: %s", MODEL_URL)
                tmp = MODEL_PATH + ".part"
                with urllib.request.urlopen(MODEL_URL, timeout=120) as r, open(tmp, "wb") as f:
                    while True:
                        b = r.read(1 << 20)
                        if not b:
                            break
                        f.write(b)
                os.replace(tmp, MODEL_PATH)
            so = ort.SessionOptions()
            so.intra_op_num_threads = 2
            self.sess = ort.InferenceSession(MODEL_PATH, so, providers=["CPUExecutionProvider"])
            log.info("[seri_spk] 화자 모델 준비 완료")
        except Exception as e:
            self.err = f"{type(e).__name__}: {e}"[:200]
            log.exception("[seri_spk] 화자 모델 준비 실패")

    @property
    def status(self):
        return "ready" if self.sess else ("error" if self.err else "loading")

    @staticmethod
    def _fbank(x):          # x: float32, int16 크기(±32768) -> (T, 80)
        import kaldi_native_fbank as knf
        o = knf.FbankOptions()
        o.frame_opts.samp_freq, o.frame_opts.dither, o.frame_opts.snip_edges = SR, 0.0, True
        o.frame_opts.window_type = "hamming"
        o.mel_opts.num_bins = 80
        fb = knf.OnlineFbank(o)
        fb.accept_waveform(SR, x.tolist())
        fb.input_finished()
        return np.stack([fb.get_frame(i) for i in range(fb.num_frames_ready)]).astype(np.float32)

    def embed(self, pcm):    # pcm: int16 -> L2 정규화된 256차원 벡터
        f = self._fbank(pcm.astype(np.float32))
        f = f - f.mean(axis=0, keepdims=True)
        e = self.sess.run(None, {self.sess.get_inputs()[0].name: f[None]})[0][0].astype(np.float64)
        return e / (np.linalg.norm(e) + 1e-9)


ENGINE = _Engine()


def _speech_only(pcm):
    """앞뒤 무음을 잘라낸다. (잘라낸 음성, 초 단위 길이)"""
    n = len(pcm) // 320
    if n < 3:
        return pcm, len(pcm) / SR
    rms = np.sqrt((pcm[:n * 320].astype(np.float64).reshape(n, 320) ** 2).mean(axis=1))
    loud = np.where(rms > max(60.0, 0.12 * np.percentile(rms, 95)))[0]
    if len(loud) == 0:
        return pcm[:0], 0.0
    seg = pcm[loud[0] * 320:(loud[-1] + 1) * 320]
    return seg, len(seg) / SR


# ---------- 저장소 ----------
def _row(sid, name, call, emb_sum, n, at):
    return {"id": sid, "name": name, "call_name": call, "emb_sum": np.array(emb_sum, dtype=np.float64), "n": n,
            "created_at": str(at)[:16]}


class _MemStore:
    def __init__(self):
        self.rows, self.seq = {}, 0

    def list(self):
        return [dict(r) for r in self.rows.values()]

    def create(self, name, call, emb):
        self.seq += 1
        self.rows[self.seq] = _row(self.seq, name, call, emb, 1, time.strftime("%Y-%m-%d %H:%M"))
        return self.seq

    def add(self, sid, emb):
        r = self.rows.get(sid)
        if not r:
            return False
        r["emb_sum"], r["n"] = r["emb_sum"] + emb, r["n"] + 1
        return True

    def update(self, sid, name, call):
        r = self.rows.get(sid)
        if not r:
            return False
        r["name"], r["call_name"] = name or r["name"], call if call is not None else r["call_name"]
        return True

    def delete(self, sid):
        return self.rows.pop(sid, None) is not None


class _PgStore:
    def __init__(self, connect):
        self.connect, self._ready = connect, False

    def _conn(self):
        c = self.connect()
        if not self._ready:
            cur = c.cursor()
            cur.execute("CREATE TABLE IF NOT EXISTS seri_speakers (id SERIAL PRIMARY KEY, name TEXT NOT NULL, "
                        "call_name TEXT NOT NULL DEFAULT '', emb_sum TEXT NOT NULL, n_samples INT NOT NULL DEFAULT 1, "
                        "created_at TIMESTAMP NOT NULL DEFAULT NOW())")
            c.commit()
            cur.close()
            self._ready = True
        return c

    def _run(self, sql, args=(), fetch=None):
        c = self._conn()
        try:
            cur = c.cursor()
            cur.execute(sql, args)
            out = cur.fetchall() if fetch == "all" else (cur.fetchone() if fetch == "one" else cur.rowcount)
            c.commit()
            cur.close()
            return out
        finally:
            c.close()

    def list(self):
        rows = self._run("SELECT id, name, call_name, emb_sum, n_samples, created_at FROM seri_speakers ORDER BY id", fetch="all")
        return [_row(r[0], r[1], r[2], json.loads(r[3]), r[4], r[5]) for r in rows]

    def create(self, name, call, emb):
        return self._run("INSERT INTO seri_speakers (name, call_name, emb_sum) VALUES (%s, %s, %s) RETURNING id",
                         (name, call, json.dumps(emb.tolist())), fetch="one")[0]

    def add(self, sid, emb):
        c = self._conn()
        try:
            cur = c.cursor()
            cur.execute("SELECT emb_sum FROM seri_speakers WHERE id = %s FOR UPDATE", (sid,))
            r = cur.fetchone()
            if not r:
                return False
            s = np.array(json.loads(r[0])) + emb
            cur.execute("UPDATE seri_speakers SET emb_sum = %s, n_samples = n_samples + 1 WHERE id = %s", (json.dumps(s.tolist()), sid))
            c.commit()
            cur.close()
            return True
        finally:
            c.close()

    def update(self, sid, name, call):
        return self._run("UPDATE seri_speakers SET name = COALESCE(NULLIF(%s, ''), name), call_name = COALESCE(%s, call_name) WHERE id = %s",
                         (name or "", call, sid)) > 0

    def delete(self, sid):
        return self._run("DELETE FROM seri_speakers WHERE id = %s", (sid,)) > 0


_store = _MemStore()
_cache = {"at": 0.0, "rows": []}


def _speakers():
    if time.monotonic() - _cache["at"] > 30:
        _cache["rows"], _cache["at"] = _store.list(), time.monotonic()
    return _cache["rows"]


def _dirty():
    _cache["at"] = 0.0


def _centroid(r):
    v = r["emb_sum"]
    return v / (np.linalg.norm(v) + 1e-9)


# ---------- 식별 ----------
def _decode(buf):
    pcm = np.frombuffer(buf[:int(MAX_S * SR) * 2 + 2][: len(buf) // 2 * 2], dtype="<i2")
    return pcm[: int(MAX_S * SR)]


def score_pcm(buf):
    """buf: 16kHz mono PCM16 바이트 -> (이유 또는 None, 점수 목록[(점수, 행)...] 내림차순, 말한 초)"""
    ENGINE.start()
    if ENGINE.status != "ready":
        return "engine", [], 0.0
    pcm, sec = _speech_only(_decode(buf))
    if sec < MIN_IDENT_S:
        return "short", [], sec
    spk = _speakers()
    if not spk:
        return "no_voices", [], sec
    e = ENGINE.embed(pcm)
    return None, sorted(((float(e @ _centroid(r)), r) for r in spk), key=lambda x: -x[0]), sec


def identify_pcm(buf):
    """릴레이 /identify와 같은 모양의 결과. 브리지가 직접 부른다."""
    try:
        why, sc, sec = score_pcm(buf)
    except Exception as ex:
        log.warning("[seri_spk] 식별 오류 - %s", ex)
        return {"ok": False, "reason": "engine"}
    if why:
        return {"ok": False, "reason": why}
    best, row = sc[0]
    return {"ok": True, "match": best >= THRESHOLD, "name": row["name"], "call_name": row["call_name"],
            "score": round(best, 3), "margin": round(best - sc[1][0], 3) if len(sc) > 1 else None}


# ---------- 화면/API ----------
def install(app, db_connect=None, require_auth=None, autostart=False):
    global _store
    _store = _PgStore(db_connect) if db_connect else _MemStore()
    if not db_connect:
        log.warning("[seri_spk] DB 연결이 없어 등록한 목소리를 메모리에만 저장합니다 (재시작하면 사라짐)")
    if autostart:
        ENGINE.start()      # 화면을 열거나 식별 요청이 올 때 자동으로 시작되지만, 브리지가 바로 쓸 거면 미리 받아 둔다
    auth = require_auth or (lambda f: f)

    def clean(s, n):
        return " ".join(str(s or "").split())[:n]

    @app.get("/seri/speaker")
    def seri_speaker_page():
        return Response(PAGE, mimetype="text/html", headers={"Cache-Control": "no-store"})

    @app.get("/api/speaker/status")
    @auth
    def spk_status():
        ENGINE.start()
        return jsonify({"engine": ENGINE.status, "error": ENGINE.err, "threshold": THRESHOLD, "minEnrollSec": MIN_ENROLL_S})

    @app.get("/api/speaker/list")
    @auth
    def spk_list():
        return jsonify({"speakers": [{"id": r["id"], "name": r["name"], "call": r["call_name"], "n": r["n"], "at": r["created_at"]}
                                     for r in _store.list()]})

    @app.post("/api/speaker/enroll")
    @auth
    def spk_enroll():
        """body: 16kHz mono PCM16 원시 바이트. ?id=기존 사람 id (목소리 추가) 또는 ?name=&call= (새 사람)"""
        ENGINE.start()
        if ENGINE.status != "ready":
            return jsonify({"error": "engine", "message": "음성 분석 엔진을 준비하는 중이에요. 잠시 뒤에 다시 해 주세요." if ENGINE.status == "loading" else ENGINE.err}), 503
        pcm, sec = _speech_only(_decode(request.get_data()))
        if sec < MIN_ENROLL_S:
            return jsonify({"error": "short", "seconds": round(sec, 1), "message": f"말한 시간이 {sec:.1f}초예요. {MIN_ENROLL_S:.0f}초 넘게 또박또박 읽어 주세요."}), 400
        e = ENGINE.embed(pcm)
        sid = request.args.get("id", type=int)
        if sid:
            if not _store.add(sid, e):
                return jsonify({"error": "not_found"}), 404
        else:
            name = clean(request.args.get("name"), 30)
            if not name:
                return jsonify({"error": "name", "message": "이름을 적어 주세요."}), 400
            sid = _store.create(name, clean(request.args.get("call"), 20), e)
        _dirty()
        return jsonify({"ok": True, "id": sid, "seconds": round(sec, 1)})

    @app.post("/api/speaker/<int:sid>")
    @auth
    def spk_update(sid):
        d = request.get_json(force=True, silent=True) or {}
        ok = _store.update(sid, clean(d.get("name"), 30), clean(d.get("call"), 20) if "call" in d else None)
        _dirty()
        return jsonify({"ok": ok}), (200 if ok else 404)

    @app.delete("/api/speaker/<int:sid>")
    @auth
    def spk_delete(sid):
        ok = _store.delete(sid)
        _dirty()
        return jsonify({"ok": ok}), (200 if ok else 404)

    @app.post("/api/speaker/test")
    @auth
    def spk_test():
        try:
            why, sc, sec = score_pcm(request.get_data())
        except Exception as ex:
            return jsonify({"error": "engine", "message": str(ex)[:120]}), 500
        if why:
            msg = {"short": "말소리가 너무 짧아요.", "no_voices": "등록된 목소리가 아직 없어요.", "engine": "음성 분석 엔진을 준비하는 중이에요."}[why]
            return jsonify({"error": why, "message": msg}), 400
        return jsonify({"ok": True, "threshold": THRESHOLD, "seconds": round(sec, 1),
                        "scores": [{"name": r["name"], "call": r["call_name"], "score": round(s, 3)} for s, r in sc]})

    def _identify_http():
        if not TOKEN or request.args.get("token") != TOKEN:
            return jsonify({"ok": False, "reason": "unauthorized"}), 401
        return jsonify(identify_pcm(request.get_data()))

    app.add_url_rule("/identify", "seri_identify", _identify_http, methods=["POST"])
    app.add_url_rule("/api/speaker/identify", "seri_identify2", _identify_http, methods=["POST"])


PAGE = r"""<!doctype html>
<html lang="ko"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>목소리 등록</title>
<style>
:root{--bg:#eef2ee;--ink:#17211c;--mute:#5d6b63;--line:#c9d3cb;--jade:#1f7a5c;--jade-ink:#fff;--rec:#c8453b;--bar:#1f7a5c}
@media (prefers-color-scheme:dark){:root{--bg:#121a16;--ink:#e6efe8;--mute:#93a69b;--line:#2b3a32;--jade:#4cc29a;--jade-ink:#0c1511;--rec:#ef7a70;--bar:#4cc29a}}
*{box-sizing:border-box}html{background:var(--bg)}
body{margin:0 auto;max-width:560px;padding:calc(28px + env(safe-area-inset-top,0px)) 20px calc(48px + env(safe-area-inset-bottom,0px));color:var(--ink);
font:16px/1.6 "Pretendard","Apple SD Gothic Neo","Noto Sans KR","Malgun Gothic",system-ui,sans-serif}
h1{font-size:30px;line-height:1.25;letter-spacing:-.03em;margin:0 0 6px;font-weight:800}
h2{font-size:17px;margin:0 0 12px;font-weight:700}
p{margin:0;color:var(--mute)}
section{padding:26px 0;border-top:1px solid var(--line)}
header{padding-bottom:22px}
.row{display:flex;align-items:center;gap:12px;padding:12px 0;border-bottom:1px solid var(--line)}
.row:last-child{border-bottom:0}
.who{flex:1;min-width:0}.who b{display:block;font-size:17px}.who span{color:var(--mute);font-size:14px}
.dots{display:inline-flex;gap:3px;margin-left:6px;vertical-align:middle}.dots i{width:7px;height:7px;border-radius:50%;background:var(--line)}.dots i.on{background:var(--jade)}
button{font:inherit;cursor:pointer;border:1px solid var(--line);background:transparent;color:var(--ink);border-radius:10px;padding:8px 14px;min-height:40px}
button:hover{border-color:var(--jade)}button.main{background:var(--jade);color:var(--jade-ink);border-color:var(--jade);font-weight:700}
button.rec{background:var(--rec);border-color:var(--rec);color:#fff;font-weight:700}button.quiet{border:0;color:var(--mute);padding:8px}
button:disabled{opacity:.45;cursor:default}:focus-visible{outline:2px solid var(--jade);outline-offset:2px}
label{display:block;font-size:14px;color:var(--mute);margin:0 0 4px}
input{font:inherit;width:100%;padding:10px 12px;border:1px solid var(--line);border-radius:10px;background:transparent;color:var(--ink);min-height:44px}
.two{display:grid;grid-template-columns:1fr 1fr;gap:12px;margin-bottom:16px}
.script{margin:0 0 14px;padding:0;list-style:none}.script li{padding:8px 0 8px 14px;border-left:3px solid var(--jade);margin-bottom:8px;font-size:17px;color:var(--ink)}
canvas{display:block;width:100%;height:84px;margin:0 0 12px}
.bar{height:8px;border-radius:4px;background:var(--line);overflow:hidden;margin-top:5px}.bar i{display:block;height:100%;background:var(--jade)}
.sc{margin-bottom:12px}.sc.top b{color:var(--jade)}.sc div{display:flex;justify-content:space-between}
.msg{min-height:24px;margin-top:10px;font-size:15px}.msg.err{color:var(--rec)}.msg.ok{color:var(--jade)}
#login{display:none;padding:18px 0}.note{font-size:14px;margin-top:8px}
@media (prefers-reduced-motion:reduce){*{transition:none!important}}
</style></head><body>
<header><h1 id="title">쎄리가 알아듣는 목소리</h1>
<p>가족 목소리를 등록해 두면 쎄리가 누가 말하는지 구분해요. 목소리는 숫자로만 저장되고, 녹음 파일은 남기지 않아요.</p>
<p class="note" id="engine"></p></header>
<div id="login"><p style="margin-bottom:10px">로그인이 필요해요.</p><div id="gbtn"></div></div>
<div id="app" hidden>
<section><h2>등록된 사람</h2><div id="list"></div></section>
<section><h2 id="regTitle">새 사람 등록</h2>
<div class="two" id="nameRow"><div><label for="name">이름</label><input id="name" maxlength="30" placeholder="예: 아빠"></div>
<div><label for="call">쎄리가 부를 호칭</label><input id="call" maxlength="20" placeholder="예: 오빠"></div></div>
<p style="margin-bottom:10px">아래 문장을 평소 말하듯 읽어 주세요. 3문장이면 10초쯤 걸려요.</p>
<ul class="script"><li>쎄리야, 오늘 날씨가 어때? 우산을 챙겨야 할까?</li><li>음악 좀 틀어 줘. 조용하고 편안한 노래가 좋아.</li><li>지금 몇 시야? 내일 아침 일곱 시에 깨워 줘.</li></ul>
<canvas id="c1"></canvas>
<div style="display:flex;gap:8px"><button id="b1" class="main">녹음 시작</button><button id="cancel" class="quiet" hidden>새 사람 등록으로</button></div>
<div class="msg" id="m1"></div>
<p class="note">같은 사람도 두세 번 나눠 녹음하면 더 정확해요. 쎄리 앞에서 말하는 것처럼 같은 거리에서 읽어 주세요.</p></section>
<section><h2>목소리 확인</h2><p style="margin-bottom:12px">아무 말이나 3~5초 해 보세요. 누구와 얼마나 비슷한지 점수로 보여줘요.</p>
<canvas id="c2"></canvas><button id="b2">말해 보기</button><div class="msg" id="m2"></div><div id="scores"></div></section>
</div>
<script>
const $=s=>document.querySelector(s);let token=sessionStorage.getItem('seri_tok')||'',cfg={},target=null;
async function api(path,opt={}){const h=Object.assign({},opt.headers);if(token)h.Authorization='Bearer '+token;
 const r=await fetch(path,Object.assign({},opt,{headers:h}));if(r.status===401){await login(true);return api(path,opt)}
 const j=await r.json().catch(()=>({}));if(!r.ok)throw Object.assign(new Error(j.message||j.error||r.status),{j});return j}
function login(force){return new Promise(async res=>{if(!cfg.authRequired){return res()}if(token&&!force)return res();
 $('#login').style.display='block';$('#app').hidden=true;
 await new Promise(ok=>{if(window.google&&google.accounts)return ok();const s=document.createElement('script');s.src='https://accounts.google.com/gsi/client';s.onload=ok;document.head.appendChild(s)});
 google.accounts.id.initialize({client_id:cfg.googleClientId,callback:async({credential})=>{const r=await fetch('/api/auth/google',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({credential})});
  const j=await r.json();if(!r.ok){$('#gbtn').insertAdjacentHTML('afterend','<p class="msg err">허용된 계정이 아니에요.</p>');return}
  token=j.sessionToken;sessionStorage.setItem('seri_tok',token);$('#login').style.display='none';$('#app').hidden=false;res()}});
 google.accounts.id.renderButton($('#gbtn'),{theme:'outline',size:'large',locale:'ko'})})}
// ---- 녹음: 16kHz mono PCM16으로 바꿔 올린다 ----
function recorder(canvas,btn,maxSec,onDone){const ctx2=canvas.getContext('2d');let live=null,levels=[];
 function draw(){const dpr=devicePixelRatio||1,w=canvas.clientWidth*dpr,h=canvas.clientHeight*dpr;canvas.width=w;canvas.height=h;ctx2.clearRect(0,0,w,h);
  const st=getComputedStyle(document.documentElement),n=Math.floor(w/(6*dpr));ctx2.fillStyle=st.getPropertyValue('--bar');
  const v=levels.slice(-n);for(let i=0;i<v.length;i++){const bh=Math.max(2*dpr,Math.min(1,v[i]*5)*h);ctx2.fillRect(w-(v.length-i)*6*dpr,(h-bh)/2,3*dpr,bh)}
  if(!v.length){ctx2.globalAlpha=.35;ctx2.fillRect(0,h/2-1,w,2*dpr);ctx2.globalAlpha=1}}
 draw();
 async function start(){const stream=await navigator.mediaDevices.getUserMedia({audio:{channelCount:1,echoCancellation:false,noiseSuppression:false,autoGainControl:true}});
  const ac=new(window.AudioContext||window.webkitAudioContext)();
  await ac.audioWorklet.addModule(URL.createObjectURL(new Blob(["class R extends AudioWorkletProcessor{process(i){const c=i[0][0];if(c)this.port.postMessage(c.slice(0));return true}}registerProcessor('r',R)"],{type:'application/javascript'})));
  const node=new AudioWorkletNode(ac,'r'),chunks=[];ac.createMediaStreamSource(stream).connect(node);levels=[];
  node.port.onmessage=e=>{chunks.push(e.data);let s=0;for(const x of e.data)s+=x*x;levels.push(Math.sqrt(s/e.data.length));draw()};
  const t0=Date.now(),timer=setInterval(()=>{btn.textContent='그만하기 ('+Math.max(0,Math.ceil(maxSec-(Date.now()-t0)/1000))+')';if(Date.now()-t0>maxSec*1000)stop()},250);
  async function stop(){clearInterval(timer);live=null;stream.getTracks().forEach(t=>t.stop());const rate=ac.sampleRate;ac.close();node.disconnect();
   const n=chunks.reduce((a,c)=>a+c.length,0),all=new Float32Array(n);let o=0;for(const c of chunks){all.set(c,o);o+=c.length}
   const ratio=rate/16000,m=Math.floor(n/ratio),out=new Int16Array(m);
   for(let i=0;i<m;i++){const a=Math.floor(i*ratio),b=Math.max(a+1,Math.min(n,Math.floor((i+1)*ratio)));let s=0;for(let j=a;j<b;j++)s+=all[j];out[i]=Math.max(-1,Math.min(1,s/(b-a)))*32767}
   onDone(out.buffer)}
  live=stop}
 btn.onclick=async()=>{if(live){live();return}try{btn.classList.add('rec');await start()}catch(e){btn.classList.remove('rec');onDone(null,e)}};
 return{reset(label){btn.classList.remove('rec');btn.textContent=label;levels=[];draw()}}}
const say=(el,t,c)=>{el.textContent=t||'';el.className='msg '+(c||'')};
const dots=n=>'<span class="dots">'+[0,1,2,3,4].map(i=>'<i class="'+(i<n?'on':'')+'"></i>').join('')+'</span>';
const esc=s=>String(s).replace(/[&<>"]/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]));
async function refresh(){const [st,l]=await Promise.all([api('/api/speaker/status'),api('/api/speaker/list')]);
 $('#engine').textContent=st.engine==='ready'?'':(st.engine==='loading'?'음성 분석 엔진을 준비하고 있어요. 처음 한 번은 1분쯤 걸려요.':'음성 분석 엔진 오류: '+st.error);
 $('#list').innerHTML=l.speakers.length?l.speakers.map(s=>'<div class="row"><div class="who"><b>'+esc(s.name)+dots(s.n)+'</b><span>호칭 '+(esc(s.call)||'없음')+' · 녹음 '+s.n+'번</span></div>'
  +'<button data-add="'+s.id+'" data-n="'+esc(s.name)+'">목소리 추가</button><button class="quiet" data-ed="'+s.id+'" data-n="'+esc(s.name)+'" data-c="'+esc(s.call)+'">수정</button><button class="quiet" data-del="'+s.id+'" data-n="'+esc(s.name)+'">삭제</button></div>').join(''):'<p>아직 등록된 사람이 없어요.</p>'}
$('#list').onclick=async e=>{const b=e.target.closest('button');if(!b)return;
 if(b.dataset.add){target={id:b.dataset.add,name:b.dataset.n};$('#regTitle').textContent="'"+target.name+"' 목소리 추가";$('#nameRow').hidden=true;$('#cancel').hidden=false;$('#regTitle').scrollIntoView({behavior:'smooth'})}
 if(b.dataset.del&&confirm("'"+b.dataset.n+"' 목소리를 삭제할까요?")){await api('/api/speaker/'+b.dataset.del,{method:'DELETE'});refresh()}
 if(b.dataset.ed){const n=prompt('이름',b.dataset.n);if(n===null)return;const c=prompt('쎄리가 부를 호칭',b.dataset.c);if(c===null)return;
  await api('/api/speaker/'+b.dataset.ed,{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({name:n,call:c})});refresh()}};
$('#cancel').onclick=()=>{target=null;$('#regTitle').textContent='새 사람 등록';$('#nameRow').hidden=false;$('#cancel').hidden=true};
const r1=recorder($('#c1'),$('#b1'),20,async(buf,err)=>{$('#b1').classList.remove('rec');
 if(err){say($('#m1'),'마이크를 쓸 수 없어요. 브라우저의 마이크 권한을 허용해 주세요.','err');r1.reset('녹음 시작');return}
 const q=target?'id='+target.id:'name='+encodeURIComponent($('#name').value.trim())+'&call='+encodeURIComponent($('#call').value.trim());
 if(!target&&!$('#name').value.trim()){say($('#m1'),'이름을 먼저 적어 주세요.','err');r1.reset('녹음 시작');return}
 $('#b1').disabled=true;$('#b1').textContent='분석 중…';
 try{const j=await api('/api/speaker/enroll?'+q,{method:'POST',headers:{'Content-Type':'application/octet-stream'},body:buf});
  say($('#m1'),'등록했어요. ('+j.seconds+'초 분량)'+(target?'':' 같은 사람을 한 번 더 녹음하면 더 정확해져요.'),'ok');
  if(!target){target={id:j.id,name:$('#name').value.trim()};$('#regTitle').textContent="'"+target.name+"' 목소리 추가";$('#nameRow').hidden=true;$('#cancel').hidden=false}
  refresh()}catch(e){say($('#m1'),e.message,'err')}
 $('#b1').disabled=false;r1.reset('녹음 시작')});
const r2=recorder($('#c2'),$('#b2'),6,async(buf,err)=>{$('#b2').classList.remove('rec');
 if(err){say($('#m2'),'마이크를 쓸 수 없어요.','err');r2.reset('말해 보기');return}
 $('#b2').disabled=true;$('#b2').textContent='분석 중…';
 try{const j=await api('/api/speaker/test',{method:'POST',headers:{'Content-Type':'application/octet-stream'},body:buf});
  const best=j.scores[0],hit=best.score>=j.threshold;
  say($('#m2'),hit?"'"+best.name+"' 목소리로 인식했어요.":'등록된 목소리와 달라서 쎄리가 무시할 거예요. (기준 '+j.threshold.toFixed(2)+')',hit?'ok':'err');
  $('#scores').innerHTML=j.scores.map((s,i)=>'<div class="sc'+(i?'':' top')+'"><div><b>'+esc(s.name)+'</b><span>'+s.score.toFixed(2)+'</span></div><div class="bar"><i style="width:'+Math.max(0,Math.min(100,s.score*100))+'%"></i></div></div>').join('')}
 catch(e){say($('#m2'),e.message,'err');$('#scores').innerHTML=''}
 $('#b2').disabled=false;r2.reset('말해 보기')});
(async()=>{cfg=await fetch('/api/config').then(r=>r.json()).catch(()=>({}));if(cfg.personaName)$('#title').textContent=cfg.personaName+'가 알아듣는 목소리';
 await login();$('#login').style.display='none';$('#app').hidden=false;await refresh();setInterval(()=>{if(document.hidden)return;api('/api/speaker/status').then(s=>{if(s.engine!=='ready')refresh()}).catch(()=>{})},5000)})();
</script></body></html>
"""
