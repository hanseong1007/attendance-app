/* 경덕농수산 근태·연차관리 — 기기 간 암호화 동기화 (sync-att.js)
   ─────────────────────────────────────────────────────────────────────
   · 직원·근태 기록을 이 기기에서 AES-256-GCM 으로 잠가 구글 시트(Apps Script 웹앱)에 올리고,
     다른 기기에서 같은 계정으로 들어오면 내려받아 기록 단위로 합칩니다. 시트에는 암호문만 갑니다.
   · 지운 직원·기록은 '지운 시각'(무덤)을 남겨, 다른 기기에서 옛 자료가 되살아나지 않게 합니다.
     '모두 비우기'도 같은 방식이라 다른 기기·새로고침 뒤에도 지운 채로 남습니다.
   · 열쇠: 자료 열쇠(무작위 32바이트)는 시트의 공용 열쇠(kcat, 발주·업무일지·포털이 함께 쓰는 값)로
     감싸 문서 머리에 함께 둡니다(salt 칸). 그래서 계정으로 로그인해 kcat 을 받은 기기면
     비밀번호를 더 묻지 않고 열립니다. kcat 이 바뀌면 열쇠를 아는 기기가 다시 감싸 스스로 고칩니다.
   · 서버: 원물정보·생산일지·인사 자료와 같은 경덕 자료 서버(raw-sync)를 씁니다.
       get {doc} / put {doc, baseRev, by, n, salt, iv, ct} — baseRev 가 다르면 conflict
   · 문서 이름은 'att' 이고, 시험할 때는 주소에 ?sync=시험이름 을 붙여 다른 칸을 씁니다.
   ───────────────────────────────────────────────────────────────────── */
(function (global) {
  'use strict';

  var SYNC_URL = 'https://script.google.com/macros/s/AKfycbzJ0kX5DkdEge9EAlFZV4aatCf2TftroKtTwFZFJDs4XNvPaLGc0pZB8xOfP6YoLDSb/exec';
  var DOC_DEFAULT = 'att';
  var PBKDF2_ITER = 120000;
  var PUSH_DELAY = 900;      /* 자료가 바뀐 뒤 올리기까지 (연달아 고칠 때 한 번에) */
  var POLL_MS = 45000;       /* 다른 기기 자료 확인 주기 */
  var KCAT_LS = 'kd.sheet.kcat.v1';   /* 포털·발주·업무일지와 같은 공용 열쇠 자리 */
  var LS_PFX = 'att.sync.';

  var ST = {
    inited: false, doc: '', uid: '', userName: '',
    docData: null, rev: 0, key: null, keyAt: 0,
    status: 'idle', err: '', at: '', pushAt: '', pullAt: '',
    busy: false, pending: false, timer: null, poll: null,
    seeded: false, baseline: '', started: false, hooks: {}
  };

  /* ══════════ 작은 도구 ══════════ */
  function enc(s) { return new TextEncoder().encode(String(s)); }
  function dec(b) { return new TextDecoder().decode(b); }
  function randBytes(n) { var u = new Uint8Array(n); crypto.getRandomValues(u); return u; }
  function b64e(u8) {
    var s = '', n = u8.length, CH = 0x8000;
    for (var i = 0; i < n; i += CH) s += String.fromCharCode.apply(null, u8.subarray(i, Math.min(i + CH, n)));
    return btoa(s);
  }
  function b64d(s) {
    var bin = atob(s), out = new Uint8Array(bin.length);
    for (var i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i);
    return out;
  }
  function lsGet(k, fb) { try { var v = localStorage.getItem(k); return v == null ? fb : JSON.parse(v); } catch (e) { return fb; } }
  function lsSet(k, v) { try { localStorage.setItem(k, JSON.stringify(v)); return true; } catch (e) { return false; } }
  function pad2(n) { return (n < 10 ? '0' : '') + n; }
  function hhmm(d) {
    if (!d) return '';
    return pad2(d.getHours()) + ':' + pad2(d.getMinutes());
  }
  function atText(ms) {
    ms = Number(ms) || 0;
    if (!ms) return '';
    var d = new Date(ms);
    return pad2(d.getMonth() + 1) + '/' + pad2(d.getDate()) + ' ' + hhmm(d);
  }
  function errText(e) {
    var s = String((e && e.message) || e || '');
    if (/abort|timeout/i.test(s)) return '시간 초과';
    if (/Failed to fetch|NetworkError|Load failed/i.test(s)) return '인터넷 연결 없음';
    if (/conflict/.test(s)) return '다른 기기가 먼저 저장했습니다';
    return s || '알 수 없는 오류';
  }

  /* ══════════ 암호화 ══════════ */
  var kekCache = { kcat: '', key: null };
  function wrapKey(kcat) {
    /* kcat 으로부터 자료 열쇠를 감싸고 푸는 열쇠 — 문서마다 따로 */
    if (kekCache.key && kekCache.kcat === kcat && kekCache.doc === ST.doc) return Promise.resolve(kekCache.key);
    return crypto.subtle.importKey('raw', enc(String(kcat)), 'PBKDF2', false, ['deriveKey'])
      .then(function (km) {
        return crypto.subtle.deriveKey(
          { name: 'PBKDF2', salt: enc('attsync1|' + ST.doc), iterations: PBKDF2_ITER, hash: 'SHA-256' },
          km, { name: 'AES-GCM', length: 256 }, false, ['encrypt', 'decrypt']);
      })
      .then(function (k) { kekCache = { kcat: kcat, key: k, doc: ST.doc }; return k; });
  }
  function seal(key, obj) {
    var iv = randBytes(12);
    return crypto.subtle.encrypt({ name: 'AES-GCM', iv: iv }, key, enc(JSON.stringify(obj)))
      .then(function (ct) { return { iv: b64e(iv), ct: b64e(new Uint8Array(ct)) }; });
  }
  function unseal(key, ivB64, ctB64) {
    return crypto.subtle.decrypt({ name: 'AES-GCM', iv: b64d(ivB64) }, key, b64d(ctB64))
      .then(function (buf) { return JSON.parse(dec(new Uint8Array(buf))); });
  }
  /* 자료 열쇠(raw 32바이트)를 kcat 열쇠로 감싼 한 줄 → 문서 머리(salt 칸)에 저장 */
  function wrapDataKey(kcat) {
    return wrapKey(kcat).then(function (wk) {
      var iv = randBytes(12);
      return crypto.subtle.encrypt({ name: 'AES-GCM', iv: iv }, wk, ST.keyBytes)
        .then(function (ct) { return 'v1:' + b64e(iv) + ':' + b64e(new Uint8Array(ct)); });
    });
  }
  function unwrapDataKey(kcat, line) {
    var m = /^v1:([^:]+):(.+)$/.exec(String(line || ''));
    if (!m) return Promise.resolve(null);
    return wrapKey(kcat).then(function (wk) {
      return crypto.subtle.decrypt({ name: 'AES-GCM', iv: b64d(m[1]) }, wk, b64d(m[2]));
    }).then(function (buf) {
      var bytes = new Uint8Array(buf);
      if (bytes.length !== 32) return null;
      return crypto.subtle.importKey('raw', bytes, 'AES-GCM', false, ['encrypt', 'decrypt'])
        .then(function (k) { ST.keyBytes = bytes; return k; });
    }).catch(function () { return null; });
  }
  function newDataKey() {
    ST.keyBytes = randBytes(32);
    return crypto.subtle.importKey('raw', ST.keyBytes, 'AES-GCM', false, ['encrypt', 'decrypt']);
  }

  /* ══════════ 서버 ══════════ */
  function api(payload, timeoutMs) {
    var ms = timeoutMs || 25000;
    var body = {}, k;
    for (k in payload) body[k] = payload[k];
    body.ua = (navigator.userAgent || '').slice(0, 90);
    body.by = body.by || ST.uid || '';
    var ctl = (typeof AbortController !== 'undefined') ? new AbortController() : null;
    var t = setTimeout(function () { if (ctl) ctl.abort(); }, ms);
    return fetch(SYNC_URL, {
      method: 'POST', cache: 'no-store', redirect: 'follow',
      headers: { 'Content-Type': 'text/plain;charset=utf-8' },
      body: JSON.stringify(body), signal: ctl ? ctl.signal : undefined
    }).then(function (r) {
      if (!r.ok) throw new Error('HTTP ' + r.status);
      return r.text();
    }).then(function (txt) {
      clearTimeout(t);
      var j;
      try { j = JSON.parse(txt); } catch (e) { throw new Error('시트 응답을 읽지 못했습니다'); }
      if (!j || j.ok !== true) throw new Error((j && (j.error || j.message)) || '시트가 요청을 처리하지 못했습니다');
      return j;
    }).catch(function (e) { clearTimeout(t); throw e; });
  }

  /* ══════════ 문서 ══════════ */
  function blank() { return { v: 1, at: 0, emps: {}, recs: {}, delE: {}, delR: {} }; }
  /* 문서에 담긴 자료 모양을 비교할 짧은 지문 */
  function docSig(d) {
    d = d || {};
    return JSON.stringify({ e: d.emps || {}, r: d.recs || {}, dE: d.delE || {}, dR: d.delR || {} });
  }
  function loadLocal() {
    var d = lsGet(LS_PFX + 'doc.v1.' + ST.doc, null);
    if (!d || typeof d !== 'object' || !d.emps || !d.recs) return blank();
    d.delE = d.delE || {}; d.delR = d.delR || {};
    return d;
  }
  function saveLocal() {
    if (!ST.docData) return;
    lsSet(LS_PFX + 'doc.v1.' + ST.doc, ST.docData);
    lsSet(LS_PFX + 'rev.v1.' + ST.doc, ST.rev);
  }

  /* 화면의 지금 자료 → 문서(바뀐 것만 시각 갱신, 빠진 것은 무덤으로) */
  function captureState(immediate, noPush) {
    if (!ST.inited || !ST.docData) return false;
    var snap = ST.hooks.snapshot ? ST.hooks.snapshot() : null;
    if (!snap) return false;
    var json = JSON.stringify(snap);
    if (ST.seeded) {
      /* 이 기기가 방금 예시 자료로 시작했다면, 사용자가 손대기 전에는 올리지 않는다 */
      if (!ST.baseline) ST.baseline = json;
      if (json === ST.baseline) return false;
      ST.seeded = false;
    }
    var now = nextStamp(), changed = false, id;
    var doc = ST.docData, seen = {};

    (snap.employees || []).forEach(function (e) {
      if (!e || !e.id) return;
      seen[e.id] = 1;
      var row = { name: e.name || '', position: e.position || '', dept: e.dept || '',
                  hireDate: e.hireDate || '', allowance: Number(e.allowance) || 0,
                  leaveMode: e.leaveMode || 'manual' };
      var old = doc.emps[e.id];
      if (!old || !sameEmp(old, row)) {
        row.u = now;
        doc.emps[e.id] = row;
        delete doc.delE[e.id];
        changed = true;
      }
    });
    (snap.records || []).forEach(function (r) {
      if (!r || !r.id) return;
      seen[r.id] = 1;
      var row = { empId: r.empId || '', date: r.date || '', status: r.status || '',
                  in: r.in || '', out: r.out || '', memo: r.memo || '', createdAt: r.createdAt || '' };
      var old = doc.recs[r.id];
      if (!old || !sameRec(old, row)) {
        row.u = now;
        doc.recs[r.id] = row;
        delete doc.delR[r.id];
        changed = true;
      }
    });
    /* 화면에서 사라진 직원·기록 → 무덤(다른 기기에서도 지워지게) */
    Object.keys(doc.emps).forEach(function (k) {
      if (seen[k]) return;
      doc.delE[k] = now;
      delete doc.emps[k];
      changed = true;
    });
    Object.keys(doc.recs).forEach(function (k) {
      if (seen[k]) return;
      doc.delR[k] = now;
      delete doc.recs[k];
      changed = true;
    });
    if (changed) {
      doc.at = now;
      saveLocal();
      if (!noPush) schedule(immediate ? 0 : PUSH_DELAY);
    }
    return changed;
  }
  function sameEmp(a, b) {
    return String(a.name) === String(b.name) && String(a.position) === String(b.position) &&
      String(a.dept) === String(b.dept) && String(a.hireDate) === String(b.hireDate) &&
      Number(a.allowance) === Number(b.allowance) && String(a.leaveMode) === String(b.leaveMode);
  }
  function sameRec(a, b) {
    return String(a.empId) === String(b.empId) && String(a.date) === String(b.date) &&
      String(a.status) === String(b.status) && String(a.in) === String(b.in) &&
      String(a.out) === String(b.out) && String(a.memo) === String(b.memo);
  }
  var lastStamp = 0;
  function nextStamp() {
    var t = Date.now();
    if (t <= lastStamp) t = lastStamp + 1;
    lastStamp = t;
    return t;
  }

  function mergeDocs(L, R) {
    L = L || blank(); R = R || blank();
    var out = blank(), id;
    function pick(li, ri, del, into) {
      var lu = li ? (Number(li.u) || 0) : 0;
      var ru = ri ? (Number(ri.u) || 0) : 0;
      var item = (ri && ru > lu) ? ri : (li || ri);
      if (!item) return false;
      var iu = Number(item.u) || 0;
      if (del && del > iu) { return 'del'; }
      into[id] = item;
      return true;
    }
    var ids = {};
    Object.keys(L.emps || {}).forEach(function (k) { ids['e:' + k] = 1; });
    Object.keys(R.emps || {}).forEach(function (k) { ids['e:' + k] = 1; });
    Object.keys(L.recs || {}).forEach(function (k) { ids['r:' + k] = 1; });
    Object.keys(R.recs || {}).forEach(function (k) { ids['r:' + k] = 1; });
    Object.keys(ids).forEach(function (key) {
      id = key.slice(2);
      var isEmp = key.charAt(0) === 'e';
      var li = (isEmp ? L.emps : L.recs)[id];
      var ri = (isEmp ? R.emps : R.recs)[id];
      var del = Math.max(Number((isEmp ? L.delE : L.delR)[id]) || 0,
                         Number((isEmp ? R.delE : R.delR)[id]) || 0);
      var res = pick(li, ri, del, isEmp ? out.emps : out.recs);
      if (res === 'del') (isEmp ? out.delE : out.delR)[id] = del;
    });
    out.at = Math.max(Number(L.at) || 0, Number(R.at) || 0);
    return out;
  }

  function applyDoc(doc) {
    var emps = [], recs = [];
    Object.keys(doc.emps || {}).forEach(function (id) {
      var e = doc.emps[id];
      emps.push({ id: id, name: e.name, position: e.position, dept: e.dept,
                  hireDate: e.hireDate, allowance: e.allowance, leaveMode: e.leaveMode });
    });
    Object.keys(doc.recs || {}).forEach(function (id) {
      var r = doc.recs[id];
      recs.push({ id: id, empId: r.empId, date: r.date, status: r.status,
                  in: r.in, out: r.out, memo: r.memo, createdAt: r.createdAt });
    });
    if (ST.hooks.apply) ST.hooks.apply(emps, recs);
  }

  /* ══════════ 올리기 / 받기 ══════════ */
  function kcat() {
    var v = ST.hooks.kcat ? ST.hooks.kcat() : '';
    return /^[0-9a-fA-F]{16,64}$/.test(String(v || '')) ? String(v) : '';
  }
  function setStatus(s, err, detail) {
    ST.status = s;
    ST.err = err || '';
    ST.detail = detail || '';
    paint();
  }
  function paint() {
    if (ST.hooks.paint) ST.hooks.paint(info());
  }
  function info() {
    return {
      doc: ST.doc, status: ST.status, err: ST.err, detail: ST.detail || '', rev: ST.rev,
      at: ST.at, pushAt: ST.pushAt, pullAt: ST.pullAt,
      emps: ST.docData ? Object.keys(ST.docData.emps || {}).length : 0,
      recs: ST.docData ? Object.keys(ST.docData.recs || {}).length : 0,
      key: !!ST.key, kcat: !!kcat(),
      online: (typeof navigator === 'undefined') ? true : navigator.onLine !== false
    };
  }

  function schedule(ms) {
    if (ST.timer) clearTimeout(ST.timer);
    ST.timer = setTimeout(function () { ST.timer = null; push(); }, Math.max(0, ms || PUSH_DELAY));
  }

  function push(tries) {
    tries = tries || 0;
    if (!ST.key || !ST.docData) return Promise.resolve(false);
    if (!kcat()) {
      /* kcat 없이 올리면 열쇠 감싸개(salt)를 잃어 다른 기기가 못 열게 된다 — 계정 정보를 받은 뒤에 올린다 */
      setStatus('locked', '', 'push-nokcat');
      return Promise.resolve(false);
    }
    if (ST.busy) { ST.pending = true; return Promise.resolve(false); }
    ST.busy = true;
    setStatus('saving');
    var kc = kcat();
    var wrapP = wrapDataKey(kc);
    return wrapP.then(function (salt) {
      return seal(ST.key, ST.docData).then(function (box) {
        return api({
          action: 'put', doc: ST.doc, baseRev: ST.rev, n: info().emps + info().recs,
          salt: salt || '', iv: box.iv, ct: box.ct
        });
      });
    }).then(function (j) {
      ST.rev = Number(j.rev) || ST.rev;
      ST.pushAt = Date.now();
      ST.at = atText(ST.pushAt);
      saveLocal();
      ST.busy = false;
      pushRetry = 0;
      setStatus('ok');
      if (ST.pending) { ST.pending = false; schedule(200); }
      return true;
    }).catch(function (e) {
      ST.busy = false;
      var msg = String((e && e.message) || e);
      if (/conflict/.test(msg) && tries < 3) {
        /* 다른 기기가 먼저 올렸다 — 받아서 합친 뒤 다시 올린다.
           받은 자료를 열지 못했으면(열쇠가 다름) 덮어쓰지 않고 멈춘다. */
        return pull(true).then(function () {
          if (ST.status === 'locked' || ST.status === 'error') return false;
          return push(tries + 1);
        });
      }
      setStatus('error', errText(e), 'push:' + ((e && e.name) || e));
      retryPush();
      if (ST.pending) { ST.pending = false; schedule(3000); }
      return false;
    });
  }

  function pull(force) {
    if (!ST.started) return Promise.resolve(0);
    var kc = kcat();
    return api({ action: 'get', doc: ST.doc }).then(function (j) {
      var rev = Number(j.rev) || 0;
      if (!j.ct || !j.iv) { ST.rev = rev; return 0; }
      if (!force && rev === ST.rev && ST.docData) return 0;
      /* 문서에 실린 열쇠 감싸개(salt)가 기준 — 풀리면 그 열쇠를 쓴다 (다른 기기가 먼저 만든 문서 포함) */
      if (kc && j.salt) {
        return unwrapDataKey(kc, j.salt).then(function (k) {
          if (k) { ST.key = k; return readRemote(j, rev); }
          if (!ST.key) { setStatus('locked', '', 'unwrap'); retryUnlock(); return 0; }
          return readRemote(j, rev);
        });
      }
      if (!ST.key) {
        setStatus('locked', '', kc ? 'nosalt' : 'nokcat');
        if (!kc) retryUnlock();
        return 0;
      }
      return readRemote(j, rev);
    }).catch(function (e) {
      setStatus('error', errText(e));
      retryPull();
      return 0;
    });
  }
  function readRemote(j, rev) {
    return unseal(ST.key, j.iv, j.ct).then(function (remote) {
      if (!remote || remote.v !== 1) return 0;
      var before = ST.docData;
      var merged = mergeDocs(before, remote);
      var changed = JSON.stringify(merged) !== JSON.stringify(before || {});
      ST.docData = merged;
      ST.rev = rev;
      ST.pullAt = Date.now();
      ST.at = atText(ST.pullAt);
      saveLocal();
      unlockTries = 0;
      pullRetry = 0;
      /* 이 기기에만 있는 자료·무덤이 있으면 올려서 서로 맞춘다 */
      if (docSig(merged) !== docSig(remote)) schedule(PUSH_DELAY);
      if (!changed && before) { setStatus('ok'); return 0; }
      applyDoc(merged);
      setStatus('ok');
      /* 받은 자료에 이 기기에 없던 것이 있으면 그것도 올려 서로 맞춘다 */
      if (ST.hooks.changed) ST.hooks.changed(merged);
      return 1;
    }).catch(function (e) {
      if (/OperationError/i.test(String((e && e.name) || ''))) { setStatus('locked', '', 'decrypt:' + e.name); retryUnlock(); }
      else { setStatus('error', errText(e), 'unseal:' + ((e && e.name) || e)); retryPull(); }
      return 0;
    });
  }
  /* 열쇠를 못 열었을 때 — 잠깐 뒤 한 번 더 시도한다 (시트 응답이 덜 온 경우) */
  var unlockTries = 0;
  var pullRetry = 0, pushRetry = 0;
  function retryPull() {
    if (pullRetry >= 2) return;
    pullRetry++;
    setTimeout(function () { if (ST.started) pull(true); }, 5000);
  }
  function retryPush() {
    if (pushRetry >= 2) return;
    pushRetry++;
    setTimeout(function () { if (ST.started) push(); }, 5000);
  }
  function retryUnlock() {
    if (unlockTries >= 2) return;
    unlockTries++;
    setTimeout(function () {
      if (!ST.started || ST.key) return;
      pull(true);
    }, 4000);
  }

  /* ══════════ 시작 ══════════ */
  function docNameFromUrl() {
    try {
      var q = new URLSearchParams(location.search).get('sync');
      if (q && /^[a-z0-9._-]{1,40}$/i.test(q)) return q.toLowerCase();
    } catch (e) {}
    return '';
  }
  function start(opts) {
    opts = opts || {};
    ST.hooks = opts;
    ST.doc = docNameFromUrl() || (opts.docName || DOC_DEFAULT);
    ST.seeded = !!opts.seeded;
    /* 예시 자료로 시작한 기기 — 지금 화면을 기준선으로 잡아 두고, 사용자가 손댄 뒤에만 올린다 */
    if (ST.seeded && opts.snapshot) { try { ST.baseline = JSON.stringify(opts.snapshot()); } catch (e) {} }
    if (!ST.docData) ST.docData = loadLocal();
    ST.rev = Number(lsGet(LS_PFX + 'rev.v1.' + ST.doc, 0)) || 0;
    ST.started = true;
    ST.inited = true;
    unlockTries = 0;
    if (!ST.key && kcat()) {
      /* 이 기기에 이미 받아 둔 열쇠 감싸개가 있으면 먼저 연다 */
      api({ action: 'get', doc: ST.doc }).then(function (j) {
        if (!j.ct || !j.salt) return;
        return unwrapDataKey(kcat(), j.salt).then(function (k) { if (k) ST.key = k; });
      }).catch(function () {}).then(boot);
      return;
    }
    boot();

    function boot() {
      ST.pullAt = 0;
      setStatus(kcat() ? 'loading' : 'locked');
      /* 이 기기에만 있던 자료(업데이트 전에 입력한 자료)를 먼저 문서에 담아 둔다 —
         빈 시트와 합칠 때 지워지지 않고 그대로 올라가게. (예시 자료는 담지 않는다) */
      if (!ST.docData || !Object.keys(ST.docData.emps || {}).length) captureState(false, true);
      pull(true).then(function (n) {
        if (!ST.key) {
          /* 서버에 문서가 아직 없으면 이 기기 자료로 새로 만든다 (kcat 이 있어야 열쇠를 감쌀 수 있다) */
          if (kcat() && ST.rev === 0) {
            return newDataKey().then(function (k) { ST.key = k; return push(0); });
          }
          setStatus('locked');
          return;
        }
        if (n && ST.hooks.pulled) ST.hooks.pulled(n);
        captureState(false);
      });
    }
  }
  function kcatReady() {
    /* 계정 목록을 받아 kcat 이 새로 들어왔을 때 — 잠겨 있던 동기화를 다시 시작한다 */
    if (!ST.started) return;
    if (ST.key) { if (ST.status === 'locked') setStatus('ok'); return; }
    if (!kcat()) return;
    pull(true).then(function (n) {
      if (ST.key) { if (n && ST.hooks.pulled) ST.hooks.pulled(n); captureState(false); return; }
      if (ST.rev === 0) {
        return newDataKey().then(function (k) { ST.key = k; return push(0); });
      }
      setStatus('locked');
    });
  }
  function stop() {
    ST.started = false;
    if (ST.timer) { clearTimeout(ST.timer); ST.timer = null; }
    if (ST.poll) { clearInterval(ST.poll); ST.poll = null; }
    ST.key = null; ST.docData = null; ST.rev = 0;
    setStatus('off');
  }
  function startPolling() {
    if (ST.poll) return;
    ST.poll = setInterval(function () {
      if (document.visibilityState !== 'visible') return;
      if (ST.timer) return;          /* 올릴 것이 남아 있으면 먼저 보낸다 */
      pull(false).then(function (n) { if (n && ST.hooks.pulled) ST.hooks.pulled(n); });
    }, POLL_MS);
    document.addEventListener('visibilitychange', function () {
      if (document.visibilityState !== 'visible') return;
      if (!ST.started) return;
      pull(false).then(function (n) {
        if (n && ST.hooks.pulled) ST.hooks.pulled(n);
        if (ST.timer) { clearTimeout(ST.timer); ST.timer = null; push(); }
      });
    });
  }
  document.addEventListener('online', function () { if (ST.started) push(); });

  global.ATTSync = {
    start: start, stop: stop, capture: captureState, push: push, pull: pull,
    kcatReady: kcatReady, info: info, startPolling: startPolling,
    syncNow: function (force) {
      captureState(true);
      return pull(!!force).then(function () { return push(); });
    },
    pullNow: function () { return pull(true); },
    atText: atText, docName: function () { return ST.doc; }
  };
})(window);
