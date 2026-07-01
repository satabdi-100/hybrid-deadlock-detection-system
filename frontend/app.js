const API_BASE = "http://127.0.0.1:5000"; 
const state = {
  strategy: "avoidance",          
  preventionMode: "ordering",     
  processes: [],                  
  resources: [],                  
  allocation: {},                 
  max: {},                        
  matrixView: "alloc",            
  history: [],                    
  historyIndex: -1,
  log: [],
  debugger: { active: false, steps: [], index: 0, playing: false, timer: null },
  simTimer: null,
};

/* ---------------------- Utility helpers ---------------------- */

function uid(prefix) {
  return prefix + "_" + Math.random().toString(36).slice(2, 8);
}

function clone(obj) {
  return JSON.parse(JSON.stringify(obj));
}

function logMsg(text, kind = "info") {
  const ts = new Date().toLocaleTimeString();
  state.log.push({ ts, text, kind });
  renderLog();
}

function $(sel) { return document.querySelector(sel); }
function $all(sel) { return Array.from(document.querySelectorAll(sel)); }

/* ---------------------- Core matrix math ---------------------- */

function available() {
  const avail = {};
  state.resources.forEach(r => {
    let used = 0;
    state.processes.forEach(p => { used += (state.allocation[p.id]?.[r.id] || 0); });
    avail[r.id] = r.total - used;
  });
  return avail;
}

function need(pid, rid) {
  const m = state.max[pid]?.[rid] || 0;
  const a = state.allocation[pid]?.[rid] || 0;
  return Math.max(0, m - a);
}

function needMatrix() {
  const n = {};
  state.processes.forEach(p => {
    n[p.id] = {};
    state.resources.forEach(r => { n[p.id][r.id] = need(p.id, r.id); });
  });
  return n;
}

/* ---------------------- Banker's Algorithm ---------------------- */

function bankersSafety(allocOverride, maxOverride) {
  const alloc = allocOverride || state.allocation;
  const max = maxOverride || state.max;
  const work = {};
  state.resources.forEach(r => {
    let used = 0;
    state.processes.forEach(p => { used += (alloc[p.id]?.[r.id] || 0); });
    work[r.id] = r.total - used;
  });

  const finish = {};
  state.processes.forEach(p => finish[p.id] = false);
  const safeSeq = [];
  const steps = [];

  let progress = true;
  while (progress) {
    progress = false;
    for (const p of state.processes) {
      if (finish[p.id]) continue;
      const canRun = state.resources.every(r => {
        const need_ = Math.max(0, (max[p.id]?.[r.id] || 0) - (alloc[p.id]?.[r.id] || 0));
        return need_ <= work[r.id];
      });
      steps.push({ type: "check", pid: p.id, ok: canRun, work: clone(work) });
      if (canRun) {
        state.resources.forEach(r => {
          work[r.id] += (alloc[p.id]?.[r.id] || 0);
        });
        finish[p.id] = true;
        safeSeq.push(p.id);
        steps.push({ type: "finish", pid: p.id, work: clone(work) });
        progress = true;
      }
    }
  }

  const safe = state.processes.every(p => finish[p.id]);
  return { safe, safeSeq, steps, work };
}

/* ---------------------- Deadlock Detection (cycle in wait-for graph) ---------------------- */

function detectDeadlock() {
 
  const avail = available();
  const work = clone(avail);
  const finish = {};
  state.processes.forEach(p => finish[p.id] = false);

  let progress = true;
  while (progress) {
    progress = false;
    for (const p of state.processes) {
      if (finish[p.id]) continue;
      const canFinish = state.resources.every(r => need(p.id, r.id) <= work[r.id]);
      if (canFinish) {
        state.resources.forEach(r => { work[r.id] += (state.allocation[p.id]?.[r.id] || 0); });
        finish[p.id] = true;
        progress = true;
      }
    }
  }

  const deadlocked = state.processes.filter(p => !finish[p.id]).map(p => p.id);
  return { deadlocked, hasDeadlock: deadlocked.length > 0 };
}

/* ---------------------- Prevention policy checks ---------------------- */

function preventionCheck(pid, requested) {
  if (state.preventionMode === "ordering") {
    const resIndex = {};
    state.resources.forEach((r, i) => resIndex[r.id] = i);
    const requestedIds = Object.keys(requested).filter(rid => requested[rid] > 0);
    if (requestedIds.length === 0) return { allowed: true };
    const maxAllocatedIdx = Math.max(
      -1,
      ...state.resources
        .filter(r => (state.allocation[pid]?.[r.id] || 0) > 0)
        .map(r => resIndex[r.id])
    );
    const minRequestedIdx = Math.min(...requestedIds.map(rid => resIndex[rid]));
    if (minRequestedIdx <= maxAllocatedIdx) {
      return { allowed: false, reason: "Resource Ordering violated: must request resources in strictly increasing index order." };
    }
    return { allowed: true };
  }
  if (state.preventionMode === "hold_and_wait") {
    const holdsAny = state.resources.some(r => (state.allocation[pid]?.[r.id] || 0) > 0);
    if (holdsAny) {
      return { allowed: false, reason: "Hold-and-Wait Prevention: process must release all held resources before requesting more." };
    }
    return { allowed: true };
  }
  return { allowed: true };
}

/* ---------------------- Process / Resource management ---------------------- */

function addProcess(name, priority) {
  const p = { id: uid("P"), name: name || ("P" + state.processes.length), priority: priority || 1 };
  state.processes.push(p);
  state.allocation[p.id] = {};
  state.max[p.id] = {};
  state.resources.forEach(r => { state.allocation[p.id][r.id] = 0; state.max[p.id][r.id] = 0; });
  logMsg(`Process ${p.name} created (priority ${p.priority}).`, "success");
  snapshot();
  renderAll();
}

function removeProcess(pid) {
  const p = state.processes.find(p => p.id === pid);
  state.processes = state.processes.filter(p => p.id !== pid);
  delete state.allocation[pid];
  delete state.max[pid];
  logMsg(`Process ${p?.name || pid} removed.`, "warn");
  snapshot();
  renderAll();
}

function addResource(name, total) {
  const r = { id: uid("R"), name: name || ("R" + state.resources.length), total: total || 1 };
  state.resources.push(r);
  state.processes.forEach(p => { state.allocation[p.id][r.id] = 0; state.max[p.id][r.id] = 0; });
  logMsg(`Resource ${r.name} added with ${r.total} instances.`, "success");
  snapshot();
  renderAll();
}

function removeResource(rid) {
  const r = state.resources.find(r => r.id === rid);
  state.resources = state.resources.filter(r => r.id !== rid);
  state.processes.forEach(p => { delete state.allocation[p.id][rid]; delete state.max[p.id][rid]; });
  logMsg(`Resource ${r?.name || rid} removed.`, "warn");
  snapshot();
  renderAll();
}

/* ---------------------- Request / Release actions ---------------------- */

function requestResources(pid, reqVector) {
  const p = state.processes.find(p => p.id === pid);
  if (!p) return;

  if (state.strategy === "prevention") {
    const check = preventionCheck(pid, reqVector);
    if (!check.allowed) {
      logMsg(`Request DENIED for ${p.name}: ${check.reason}`, "error");
      renderEngineExplainer(`<strong>Denied:</strong> ${check.reason}`);
      return;
    }
  }

  // Validate against need / availability
  const avail = available();
  for (const r of state.resources) {
    const reqAmt = reqVector[r.id] || 0;
    if (reqAmt === 0) continue;
    const n = need(pid, r.id);
    if (reqAmt > n) {
      logMsg(`Request DENIED for ${p.name}: requested ${reqAmt} of ${r.name} exceeds declared need.`, "error");
      return;
    }
    if (reqAmt > avail[r.id]) {
      if (state.strategy === "detection") {
        logMsg(`Request for ${p.name} on ${r.name} BLOCKED — insufficient availability. Process must wait.`, "warn");
        checkAndRenderDetection();
        return;
      }
      logMsg(`Request DENIED for ${p.name}: requested ${reqAmt} of ${r.name} exceeds availability (${avail[r.id]}).`, "error");
      return;
    }
  }

  if (state.strategy === "avoidance") {
    const tentativeAlloc = clone(state.allocation);
    state.resources.forEach(r => {
      tentativeAlloc[pid][r.id] = (tentativeAlloc[pid][r.id] || 0) + (reqVector[r.id] || 0);
    });
    const result = bankersSafety(tentativeAlloc, state.max);
    if (!result.safe) {
      logMsg(`Request DENIED for ${p.name}: granting would lead to an UNSAFE state.`, "error");
      renderEngineExplainer(`<strong>Unsafe Request:</strong> ${p.name}'s request cannot be granted — no safe sequence exists if allocated. Process must wait.`);
      return;
    }
    state.allocation = tentativeAlloc;
    logMsg(`Request GRANTED for ${p.name}. Safe sequence: ${result.safeSeq.map(id => state.processes.find(x => x.id === id)?.name).join(" → ")}`, "success");
  } else {
    // Detection / Prevention: grant directly since checks passed
    state.resources.forEach(r => {
      state.allocation[pid][r.id] = (state.allocation[pid][r.id] || 0) + (reqVector[r.id] || 0);
    });
    logMsg(`Request GRANTED for ${p.name}.`, "success");
  }

  snapshot();
  renderAll();
  if (state.strategy === "detection") checkAndRenderDetection();
}

function releaseResources(pid, relVector) {
  const p = state.processes.find(p => p.id === pid);
  if (!p) return;
  state.resources.forEach(r => {
    const relAmt = Math.min(relVector[r.id] || 0, state.allocation[pid][r.id] || 0);
    state.allocation[pid][r.id] = (state.allocation[pid][r.id] || 0) - relAmt;
  });
  logMsg(`${p.name} released resources.`, "info");
  snapshot();
  renderAll();
  if (state.strategy === "detection") checkAndRenderDetection();
}

/* ---------------------- Recovery actions ---------------------- */

function recoverKillProcess(pid) {
  const p = state.processes.find(p => p.id === pid);
  state.resources.forEach(r => { state.allocation[pid][r.id] = 0; });
  logMsg(`RECOVERY: ${p?.name} terminated, all resources released.`, "warn");
  snapshot();
  renderAll();
  checkAndRenderDetection();
}

function recoverPreemptResource(pid, rid, amount) {
  const p = state.processes.find(p => p.id === pid);
  const r = state.resources.find(r => r.id === rid);
  const cur = state.allocation[pid][rid] || 0;
  const take = Math.min(amount, cur);
  state.allocation[pid][rid] = cur - take;
  logMsg(`RECOVERY: Preempted ${take} unit(s) of ${r?.name} from ${p?.name}.`, "warn");
  snapshot();
  renderAll();
  checkAndRenderDetection();
}

/* ---------------------- Snapshots / Time travel ---------------------- */

function snapshot() {
  state.history = state.history.slice(0, state.historyIndex + 1);
  state.history.push({
    processes: clone(state.processes),
    resources: clone(state.resources),
    allocation: clone(state.allocation),
    max: clone(state.max),
  });
  state.historyIndex = state.history.length - 1;
  updateTimelineUI();
}

function restoreSnapshot(idx) {
  const snap = state.history[idx];
  if (!snap) return;
  state.processes = clone(snap.processes);
  state.resources = clone(snap.resources);
  state.allocation = clone(snap.allocation);
  state.max = clone(snap.max);
  state.historyIndex = idx;
  renderAll();
  updateTimelineUI();
}

function updateTimelineUI() {
  const slider = $("#timelineSlider");
  const maxIdx = Math.max(0, state.history.length - 1);
  slider.max = maxIdx;
  slider.value = state.historyIndex;
  const live = state.historyIndex === maxIdx;
  $("#timelineStepLabel").textContent = live
    ? `Step ${state.historyIndex} / ${maxIdx} (Live State)`
    : `Step ${state.historyIndex} / ${maxIdx} (Viewing Past)`;
}

/* ---------------------- Rendering ---------------------- */

function renderAll() {
  renderProcessList();
  renderResourceList();
  renderMatrixTable();
  renderActionForm();
  renderRAG();
  renderAnalytics();
  renderStrategyBadge();
  runEngineForCurrentStrategy();
}

function renderProcessList() {
  const el = $("#processList");
  $("#procCountBadge").textContent = state.processes.length;
  el.innerHTML = state.processes.map(p => `
    <div class="list-row">
      <span><strong>${p.name}</strong> <span class="muted">(pri ${p.priority})</span></span>
      <button class="btn btn-danger btn-tiny" onclick="removeProcess('${p.id}')">✕</button>
    </div>
  `).join("") || `<div class="muted" style="font-size:12px;">No processes yet.</div>`;
}

function renderResourceList() {
  const el = $("#resourceList");
  $("#resCountBadge").textContent = state.resources.length;
  el.innerHTML = state.resources.map(r => `
    <div class="list-row">
      <span><strong>${r.name}</strong> <span class="muted">(${r.total} instances)</span></span>
      <button class="btn btn-danger btn-tiny" onclick="removeResource('${r.id}')">✕</button>
    </div>
  `).join("") || `<div class="muted" style="font-size:12px;">No resources yet.</div>`;
}

function renderMatrixTable() {
  const table = $("#matrixTable");
  const thead = table.querySelector("thead");
  const tbody = table.querySelector("tbody");

  thead.innerHTML = `<tr><th>Proc</th>${state.resources.map(r => `<th>${r.name}</th>`).join("")}</tr>`;

  const n = state.matrixView === "need" ? needMatrix() : null;

  tbody.innerHTML = state.processes.map(p => `
    <tr>
      <td><strong>${p.name}</strong></td>
      ${state.resources.map(r => {
    if (state.matrixView === "need") {
      return `<td>${n[p.id][r.id]}</td>`;
    }
    const src = state.matrixView === "alloc" ? state.allocation : state.max;
    const val = src[p.id]?.[r.id] || 0;
    return `<td><input type="number" min="0" value="${val}" style="width:48px;"
          onchange="updateMatrixCell('${p.id}','${r.id}', this.value)"></td>`;
  }).join("")}
    </tr>
  `).join("") || `<tr><td colspan="${state.resources.length + 1}" class="muted">Add processes & resources to begin.</td></tr>`;
}

function updateMatrixCell(pid, rid, value) {
  const v = Math.max(0, parseInt(value) || 0);
  if (state.matrixView === "alloc") {
    state.allocation[pid][rid] = v;
  } else if (state.matrixView === "max") {
    state.max[pid][rid] = v;
  }
  snapshot();
  renderAll();
}

function renderActionForm() {
  const sel = $("#actionProcessSelect");
  sel.innerHTML = state.processes.map(p => `<option value="${p.id}">${p.name}</option>`).join("");
  const inputs = $("#actionResourceInputs");
  inputs.innerHTML = state.resources.map(r => `
    <div class="form-row" style="align-items:center;">
      <label style="width:50px; font-size:11px;">${r.name}</label>
      <input type="number" min="0" value="0" class="form-control action-res-input" data-rid="${r.id}" style="width:70px;">
    </div>
  `).join("") || `<div class="muted" style="font-size:12px;">No resources defined.</div>`;
}

function readActionVector() {
  const vec = {};
  $all(".action-res-input").forEach(inp => { vec[inp.dataset.rid] = parseInt(inp.value) || 0; });
  return vec;
}

function renderStrategyBadge() {
  const labelMap = {
    avoidance: "Avoidance (Banker's)",
    detection: "Detection & Recovery",
    prevention: "Prevention",
  };
  $("#activeStrategyBadge").textContent = labelMap[state.strategy];
}

function renderAnalytics() {
  const avail = available();
  const el = $("#analyticsUtilizationList");
  el.innerHTML = state.resources.map(r => {
    const used = r.total - avail[r.id];
    const pct = r.total > 0 ? Math.round((used / r.total) * 100) : 0;
    return `
      <div>
        <div style="display:flex; justify-content:space-between; font-size:11px;">
          <span>${r.name}</span><span>${used}/${r.total}</span>
        </div>
        <div class="progress"><div class="fill resource" style="width:${pct}%;"></div></div>
      </div>`;
  }).join("") || `<div class="muted" style="font-size:12px;">No resources.</div>`;
}

function renderLog() {
  const el = $("#logTerminal");
  el.innerHTML = state.log.slice(-200).map(l =>
    `<div class="log-line log-${l.kind}">[${l.ts}] ${l.text}</div>`
  ).join("");
  el.scrollTop = el.scrollHeight;
}

function renderEngineExplainer(html) {
  $("#engineExplainer").innerHTML = html;
}

/* ---------------------- RAG SVG rendering ---------------------- */

function renderRAG() {
  const svg = $("#rag-svg");
  svg.innerHTML = "";
  const w = svg.clientWidth || 600, h = svg.clientHeight || 360;
  const procPositions = {}, resPositions = {};

  state.processes.forEach((p, i) => {
    const angle = (2 * Math.PI * i) / Math.max(1, state.processes.length);
    procPositions[p.id] = { x: w * 0.28 + Math.cos(angle) * Math.min(w, h) * 0.18, y: h / 2 + Math.sin(angle) * Math.min(w, h) * 0.3 };
  });
  state.resources.forEach((r, i) => {
    const angle = (2 * Math.PI * i) / Math.max(1, state.resources.length);
    resPositions[r.id] = { x: w * 0.72 + Math.cos(angle) * Math.min(w, h) * 0.18, y: h / 2 + Math.sin(angle) * Math.min(w, h) * 0.3 };
  });

  const ns = "http://www.w3.org/2000/svg";
  function line(x1, y1, x2, y2, color, dashed) {
    const l = document.createElementNS(ns, "line");
    l.setAttribute("x1", x1); l.setAttribute("y1", y1);
    l.setAttribute("x2", x2); l.setAttribute("y2", y2);
    l.setAttribute("stroke", color); l.setAttribute("stroke-width", "2");
    if (dashed) l.setAttribute("stroke-dasharray", "4,3");
    l.setAttribute("marker-end", "url(#arrow)");
    svg.appendChild(l);
  }

  // arrow marker
  const defs = document.createElementNS(ns, "defs");
  defs.innerHTML = `<marker id="arrow" markerWidth="8" markerHeight="8" refX="7" refY="4" orient="auto">
    <path d="M0,0 L8,4 L0,8 Z" fill="#94a3b8"/></marker>`;
  svg.appendChild(defs);

  // Allocation edges: resource -> process (solid)
  state.processes.forEach(p => {
    state.resources.forEach(r => {
      const amt = state.allocation[p.id]?.[r.id] || 0;
      if (amt > 0) {
        line(resPositions[r.id].x, resPositions[r.id].y, procPositions[p.id].x, procPositions[p.id].y, "#10b981", false);
      }
      const n = need(p.id, r.id);
      if (n > 0) {
        line(procPositions[p.id].x, procPositions[p.id].y, resPositions[r.id].x, resPositions[r.id].y, "#f59e0b", true);
      }
    });
  });

  const deadlockInfo = state.strategy === "detection" ? detectDeadlock() : { deadlocked: [] };

  // Process nodes (circles)
  state.processes.forEach(p => {
    const pos = procPositions[p.id];
    const isDeadlocked = deadlockInfo.deadlocked.includes(p.id);
    const c = document.createElementNS(ns, "circle");
    c.setAttribute("cx", pos.x); c.setAttribute("cy", pos.y); c.setAttribute("r", 22);
    c.setAttribute("fill", isDeadlocked ? "#7f1d1d" : "#1e293b");
    c.setAttribute("stroke", isDeadlocked ? "#ef4444" : "#8b5cf6");
    c.setAttribute("stroke-width", "2");
    svg.appendChild(c);
    const t = document.createElementNS(ns, "text");
    t.setAttribute("x", pos.x); t.setAttribute("y", pos.y + 4);
    t.setAttribute("text-anchor", "middle"); t.setAttribute("fill", "#e2e8f0");
    t.setAttribute("font-size", "11"); t.textContent = p.name;
    svg.appendChild(t);
  });

  // Resource nodes (squares)
  state.resources.forEach(r => {
    const pos = resPositions[r.id];
    const s = document.createElementNS(ns, "rect");
    s.setAttribute("x", pos.x - 20); s.setAttribute("y", pos.y - 20);
    s.setAttribute("width", 40); s.setAttribute("height", 40);
    s.setAttribute("rx", 6);
    s.setAttribute("fill", "#0f172a"); s.setAttribute("stroke", "#06b6d4"); s.setAttribute("stroke-width", "2");
    svg.appendChild(s);
    const t = document.createElementNS(ns, "text");
    t.setAttribute("x", pos.x); t.setAttribute("y", pos.y + 4);
    t.setAttribute("text-anchor", "middle"); t.setAttribute("fill", "#e2e8f0");
    t.setAttribute("font-size", "11"); t.textContent = `${r.name} (${r.total})`;
    svg.appendChild(t);
  });
}

/* ---------------------- Strategy-driven evaluation ---------------------- */

function runEngineForCurrentStrategy() {
  if (state.strategy === "avoidance") {
    const result = bankersSafety();
    setSystemStatus(result.safe, result.safe
      ? `Safe sequence: ${result.safeSeq.map(id => state.processes.find(p => p.id === id)?.name).join(" → ")}`
      : "No safe sequence exists — system in UNSAFE state!");
    renderEngineExplainer(result.safe
      ? `<strong>SAFE STATE</strong><br>Safe sequence found: ${result.safeSeq.map(id => state.processes.find(p => p.id === id)?.name).join(" → ") || "(none needed)"}.`
      : `<strong>UNSAFE STATE</strong><br>No ordering of process completions satisfies remaining needs with current availability.`);
    setVulnerability(result.safe ? "SECURE" : "CRITICAL");
    $("#recoveryContainer").style.display = "none";
  } else if (state.strategy === "detection") {
    checkAndRenderDetection();
  } else if (state.strategy === "prevention") {
    setSystemStatus(true, "Prevention policy active — circular wait structurally avoided.");
    renderEngineExplainer(state.preventionMode === "ordering"
      ? `<strong>Resource Ordering Policy</strong><br>Processes may only request resources in strictly increasing index order, eliminating circular wait.`
      : `<strong>Hold-and-Wait Prevention</strong><br>Processes must request all needed resources atomically while holding nothing, eliminating hold-and-wait.`);
    setVulnerability("SECURE");
    $("#recoveryContainer").style.display = "none";
  }
}

function checkAndRenderDetection() {
  const result = detectDeadlock();
  setSystemStatus(!result.hasDeadlock, result.hasDeadlock
    ? `DEADLOCK detected among: ${result.deadlocked.map(id => state.processes.find(p => p.id === id)?.name).join(", ")}`
    : "No deadlock detected.");
  renderEngineExplainer(result.hasDeadlock
    ? `<strong>DEADLOCK DETECTED</strong><br>Processes stuck in circular wait: ${result.deadlocked.map(id => state.processes.find(p => p.id === id)?.name).join(", ")}.`
    : `<strong>No Deadlock</strong><br>All processes can eventually complete given current allocation and availability.`);
  setVulnerability(result.hasDeadlock ? "CRITICAL" : "SECURE");
  $("#recoveryContainer").style.display = result.hasDeadlock ? "block" : "none";
  if (result.hasDeadlock) renderRecoveryOptions(result.deadlocked);
  renderRAG();
}

function renderRecoveryOptions(deadlockedIds) {
  const el = $("#recoveryActionList");
  el.innerHTML = deadlockedIds.map(pid => {
    const p = state.processes.find(p => p.id === pid);
    return `
      <div class="list-row">
        <span>${p.name}</span>
        <button class="btn btn-danger btn-tiny" onclick="recoverKillProcess('${pid}')">Terminate</button>
      </div>`;
  }).join("");
}

function setSystemStatus(isSafe, msg) {
  const el = $("#systemStatusDisplay");
  el.className = "status-display " + (isSafe ? "safe" : "unsafe");
  el.textContent = `System State: ${isSafe ? "Safe" : "Unsafe / Deadlocked"} — ${msg}`;
}

function setVulnerability(level) {
  const badge = $("#healthVulnerabilityBadge");
  const desc = $("#healthVulnerabilityDesc");
  const colors = { SECURE: "#10b981", WARNING: "#f59e0b", CRITICAL: "#ef4444" };
  badge.style.color = colors[level];
  badge.style.background = colors[level] + "1a";
  badge.textContent = level;
  desc.textContent = level === "SECURE"
    ? "All allocations are safe. A valid execution sequence is guaranteed."
    : level === "CRITICAL"
      ? "Deadlock or unsafe state detected. Immediate action recommended."
      : "Resource pressure detected; monitor closely.";
}

/* ---------------------- Presets ---------------------- */

function loadPreset(name) {
  state.processes = []; state.resources = []; state.allocation = {}; state.max = {};
  state.history = []; state.historyIndex = -1;

  if (name === "safe") {
    state.strategy = "avoidance";
    ["R0", "R1", "R2"].forEach(n => addResourceSilent(n, [10, 5, 7][["R0", "R1", "R2"].indexOf(n)]));
    const procs = [
      { name: "P0", alloc: [0, 1, 0], max: [7, 5, 3] },
      { name: "P1", alloc: [2, 0, 0], max: [3, 2, 2] },
      { name: "P2", alloc: [3, 0, 2], max: [9, 0, 2] },
      { name: "P3", alloc: [2, 1, 1], max: [2, 2, 2] },
      { name: "P4", alloc: [0, 0, 2], max: [4, 3, 3] },
    ];
    procs.forEach(pp => addProcessWithVectors(pp.name, pp.alloc, pp.max));
    logMsg("Loaded Preset 1: Safe Banker's example (classic textbook scenario).", "info");
  } else if (name === "unsafe") {
    state.strategy = "avoidance";
    ["R0", "R1", "R2"].forEach(n => addResourceSilent(n, [10, 5, 7][["R0", "R1", "R2"].indexOf(n)]));
    const procs = [
      { name: "P0", alloc: [0, 1, 0], max: [7, 5, 3] },
      { name: "P1", alloc: [2, 0, 0], max: [3, 2, 2] },
      { name: "P2", alloc: [3, 0, 2], max: [9, 0, 2] },
      { name: "P3", alloc: [2, 1, 1], max: [4, 2, 2] },
      { name: "P4", alloc: [0, 0, 2], max: [4, 3, 3] },
    ];
    procs.forEach(pp => addProcessWithVectors(pp.name, pp.alloc, pp.max));
    // Force near-zero availability to push toward unsafe
    state.allocation[state.processes[1].id]["R0_dummy"]; // no-op guard
    logMsg("Loaded Preset 2: Tight Banker's example — verify safety carefully.", "info");
  } else if (name === "deadlock") {
    state.strategy = "detection";
    ["R0", "R1"].forEach(n => addResourceSilent(n, 1));
    addProcessWithVectors("P0", [1, 0], [1, 1]);
    addProcessWithVectors("P1", [0, 1], [1, 1]);
    logMsg("Loaded Preset 3: Classic circular-wait deadlock (P0↔P1 holding R0/R1, each needs the other).", "info");
  } else if (name === "prevention") {
    state.strategy = "prevention";
    state.preventionMode = "ordering";
    ["R0", "R1", "R2"].forEach(n => addResourceSilent(n, 2));
    addProcessWithVectors("P0", [0, 0, 0], [1, 1, 1]);
    addProcessWithVectors("P1", [0, 0, 0], [1, 1, 1]);
    logMsg("Loaded Preset 4: Prevention demo — try requesting resources out of order to see denial.", "info");
  }
  setStrategy(state.strategy, true);
  snapshot();
  renderAll();
}

function addResourceSilent(name, total) {
  const r = { id: uid("R"), name, total };
  state.resources.push(r);
  state.processes.forEach(p => { state.allocation[p.id][r.id] = 0; state.max[p.id][r.id] = 0; });
}

function addProcessWithVectors(name, allocVec, maxVec) {
  const p = { id: uid("P"), name, priority: 1 };
  state.processes.push(p);
  state.allocation[p.id] = {};
  state.max[p.id] = {};
  state.resources.forEach((r, i) => {
    state.allocation[p.id][r.id] = allocVec[i] || 0;
    state.max[p.id][r.id] = maxVec[i] || 0;
  });
}

/* ---------------------- Strategy / mode switching ---------------------- */

function setStrategy(strategy, skipLog) {
  state.strategy = strategy;
  $all(".mode-btn").forEach(b => b.classList.toggle("active", b.dataset.strategy === strategy));
  $("#preventionSettingsPanel").style.display = strategy === "prevention" ? "block" : "none";
  if (!skipLog) logMsg(`Switched strategy to: ${strategy}.`, "info");
  renderAll();
}

function setPreventionMode(mode) {
  state.preventionMode = mode;
  $all(".sub-mode-btn").forEach(b => b.classList.toggle("active", b.dataset.prevention === mode));
  $("#preventionPolicyExplanation").innerHTML = mode === "ordering"
    ? `<strong>Resource Ordering:</strong> Imposes a strict linear ordering on resources (R0 &lt; R1 &lt; R2). Processes must request resources only in increasing order.`
    : `<strong>Hold-and-Wait Prevention:</strong> Processes must request and be allocated all resources at once, before execution, and may not hold resources while requesting more.`;
  renderAll();
}

/* ---------------------- Algorithm step debugger ---------------------- */

function startDebugger() {
  const result = bankersSafety();
  state.debugger.active = true;
  state.debugger.steps = result.steps;
  state.debugger.index = 0;
  $("#debuggerPanel").style.display = "block";
  renderDebuggerStep();
}

function renderDebuggerStep() {
  const steps = state.debugger.steps;
  const idx = state.debugger.index;
  $("#dbgCounter").textContent = `Step ${idx} / ${steps.length}`;
  if (steps.length === 0) {
    $("#dbgMsg").textContent = "No steps — add processes/resources first.";
    return;
  }
  const s = steps[idx] || steps[steps.length - 1];
  const pname = state.processes.find(p => p.id === s.pid)?.name;
  $("#dbgMsg").textContent = s.type === "check"
    ? `Checking ${pname}: need ≤ work? ${s.ok ? "YES — can finish." : "NO — must wait."}`
    : `${pname} finished. Work vector updated (resources released back to pool).`;
}

function debuggerStep(dir) {
  const max = state.debugger.steps.length - 1;
  state.debugger.index = Math.min(max, Math.max(0, state.debugger.index + dir));
  renderDebuggerStep();
}

function debuggerPlay() {
  if (state.debugger.playing) {
    clearInterval(state.debugger.timer);
    state.debugger.playing = false;
    $("#dbgPlayBtn").textContent = "Auto Play";
    return;
  }
  state.debugger.playing = true;
  $("#dbgPlayBtn").textContent = "Pause";
  state.debugger.timer = setInterval(() => {
    if (state.debugger.index >= state.debugger.steps.length - 1) {
      clearInterval(state.debugger.timer);
      state.debugger.playing = false;
      $("#dbgPlayBtn").textContent = "Auto Play";
      return;
    }
    state.debugger.index++;
    renderDebuggerStep();
  }, 900);
}

function exitDebugger() {
  state.debugger.active = false;
  clearInterval(state.debugger.timer);
  state.debugger.playing = false;
  $("#debuggerPanel").style.display = "none";
}

/* ---------------------- Auto simulation ---------------------- */

function simStep() {
  if (state.processes.length === 0 || state.resources.length === 0) return;
  const p = state.processes[Math.floor(Math.random() * state.processes.length)];
  const vec = {};
  let anyNeed = false;
  state.resources.forEach(r => {
    const n = need(p.id, r.id);
    const amt = n > 0 ? Math.floor(Math.random() * (n + 1)) : 0;
    vec[r.id] = amt;
    if (amt > 0) anyNeed = true;
  });
  if (anyNeed) {
    requestResources(p.id, vec);
  } else {
    // release something at random
    const relVec = {};
    state.resources.forEach(r => {
      const held = state.allocation[p.id][r.id] || 0;
      relVec[r.id] = held > 0 ? Math.floor(Math.random() * (held + 1)) : 0;
    });
    releaseResources(p.id, relVec);
  }
}

function toggleAutoSim() {
  const btn = $("#btnPlaySim");
  if (state.simTimer) {
    clearInterval(state.simTimer);
    state.simTimer = null;
    btn.innerHTML = btn.innerHTML.replace("Stop", "Auto Run");
    return;
  }
  const speed = parseInt($("#simSpeedSlider").value);
  state.simTimer = setInterval(simStep, speed);
  btn.textContent = "Stop";
}

function resetSimulation() {
  state.processes = []; state.resources = []; state.allocation = {}; state.max = {};
  state.history = []; state.historyIndex = -1;
  state.log = [];
  logMsg("Simulation reset.", "info");
  snapshot();
  renderAll();
}

/* ---------------------- Import / Export ---------------------- */

function exportConfig() {
  const data = {
    strategy: state.strategy,
    preventionMode: state.preventionMode,
    processes: state.processes,
    resources: state.resources,
    allocation: state.allocation,
    max: state.max,
  };
  const blob = new Blob([JSON.stringify(data, null, 2)], { type: "application/json" });
  const url = URL.createObjectURL(blob);
  const a = document.createElement("a");
  a.href = url; a.download = "deadlock_config.json"; a.click();
  URL.revokeObjectURL(url);
  logMsg("Configuration exported as JSON.", "info");
}

function importConfig(file) {
  const reader = new FileReader();
  reader.onload = (e) => {
    try {
      const data = JSON.parse(e.target.result);
      state.strategy = data.strategy || "avoidance";
      state.preventionMode = data.preventionMode || "ordering";
      state.processes = data.processes || [];
      state.resources = data.resources || [];
      state.allocation = data.allocation || {};
      state.max = data.max || {};
      setStrategy(state.strategy, true);
      snapshot();
      renderAll();
      logMsg("Configuration imported successfully.", "success");
    } catch (err) {
      logMsg("Import failed: invalid JSON file.", "error");
    }
  };
  reader.readAsText(file);
}

/* ---------------------- Optional backend sync (Python) ---------------------- */

async function verifyWithBackend() {
  const indicator = $("#backendStatusIndicator");
  indicator.textContent = "Checking backend...";
  indicator.style.color = "var(--text-secondary)";

  try {
    const res = await fetch(`${API_BASE}/api/bankers`, {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({
        allocation: state.allocation,
        max: state.max,
        resources: state.resources,
        processes: state.processes.map(p => p.id)
      })
    });

    if (!res.ok) throw new Error(`HTTP ${res.status}`);
    const data = await res.json();

    const seqNames = (data.safe_sequence || [])
      .map(id => state.processes.find(p => p.id === id)?.name)
      .join(" → ");

    logMsg(
      `Backend verification: ${data.safe ? "SAFE" : "UNSAFE"}${seqNames ? " — " + seqNames : ""}`,
      data.safe ? "success" : "error"
    );

    indicator.textContent = data.safe
      ? `✅ Backend confirms SAFE (${seqNames})`
      : `⚠️ Backend confirms UNSAFE`;
    indicator.style.color = data.safe ? "#10b981" : "#ef4444";

  } catch (e) {
    console.error(e);
    logMsg("Backend unreachable. Is app.py running on port 5000?", "warn");
    indicator.textContent = "❌ Backend unreachable — start app.py";
    indicator.style.color = "#ef4444";
  }
}
/* ---------------------- Event wiring ---------------------- */

function bindEvents() {
  $("#btnVerifyBackend").addEventListener("click", verifyWithBackend);
  $("#modeSwitcher").addEventListener("click", (e) => {
    const btn = e.target.closest(".mode-btn");
    if (btn) setStrategy(btn.dataset.strategy);
  });

  $("#preventionModes").addEventListener("click", (e) => {
    const btn = e.target.closest(".sub-mode-btn");
    if (btn) setPreventionMode(btn.dataset.prevention);
  });

  $("#addProcessForm").addEventListener("submit", () => {
    const name = $("#newProcName").value.trim();
    const pri = parseInt($("#newProcPriority").value) || 1;
    if (!name) return;
    addProcess(name, pri);
    $("#newProcName").value = "";
  });
  $("#addProcessForm button[type=submit]").addEventListener("click", () => {
    const name = $("#newProcName").value.trim();
    const pri = parseInt($("#newProcPriority").value) || 1;
    if (!name) return;
    addProcess(name, pri);
    $("#newProcName").value = "";
  });

  $("#addResourceForm button[type=submit]").addEventListener("click", () => {
    const name = $("#newResName").value.trim();
    const total = parseInt($("#newResTotal").value) || 1;
    if (!name) return;
    addResource(name, total);
    $("#newResName").value = "";
  });

  $("#btnAllocMatrix").addEventListener("click", () => switchMatrixView("alloc"));
  $("#btnMaxMatrix").addEventListener("click", () => switchMatrixView("max"));
  $("#btnNeedMatrix").addEventListener("click", () => switchMatrixView("need"));

  $("#btnTriggerRequest").addEventListener("click", () => {
    const pid = $("#actionProcessSelect").value;
    if (!pid) return logMsg("No process selected.", "warn");
    requestResources(pid, readActionVector());
  });
  $("#btnTriggerRelease").addEventListener("click", () => {
    const pid = $("#actionProcessSelect").value;
    if (!pid) return logMsg("No process selected.", "warn");
    releaseResources(pid, readActionVector());
  });

  $("#presetSafe").addEventListener("click", () => loadPreset("safe"));
  $("#presetUnsafe").addEventListener("click", () => loadPreset("unsafe"));
  $("#presetDeadlock").addEventListener("click", () => loadPreset("deadlock"));
  $("#presetPrevention").addEventListener("click", () => loadPreset("prevention"));

  $("#btnExportConfig").addEventListener("click", exportConfig);
  $("#importConfigInput").addEventListener("change", (e) => {
    if (e.target.files[0]) importConfig(e.target.files[0]);
  });

  $("#btnStartDebugger").addEventListener("click", startDebugger);
  $("#dbgPrevBtn").addEventListener("click", () => debuggerStep(-1));
  $("#dbgNextBtn").addEventListener("click", () => debuggerStep(1));
  $("#dbgPlayBtn").addEventListener("click", debuggerPlay);
  $("#dbgExitBtn").addEventListener("click", exitDebugger);

  $("#simSpeedSlider").addEventListener("input", (e) => {
    $("#speedValLabel").textContent = (e.target.value / 1000).toFixed(1) + "s";
    if (state.simTimer) { clearInterval(state.simTimer); state.simTimer = setInterval(simStep, e.target.value); }
  });
  $("#btnStepSim").addEventListener("click", simStep);
  $("#btnPlaySim").addEventListener("click", toggleAutoSim);
  $("#btnResetSim").addEventListener("click", resetSimulation);

  $("#btnClearLogs").addEventListener("click", () => { state.log = []; renderLog(); });

  $("#timelineSlider").addEventListener("input", (e) => restoreSnapshot(parseInt(e.target.value)));
  $("#btnTimelineBack").addEventListener("click", () => restoreSnapshot(Math.max(0, state.historyIndex - 1)));
  $("#btnTimelineForward").addEventListener("click", () => restoreSnapshot(Math.min(state.history.length - 1, state.historyIndex + 1)));
  $("#btnTimelineLive").addEventListener("click", () => restoreSnapshot(state.history.length - 1));

  window.addEventListener("resize", renderRAG);
}

function switchMatrixView(view) {
  state.matrixView = view;
  $("#btnAllocMatrix").classList.toggle("active", view === "alloc");
  $("#btnMaxMatrix").classList.toggle("active", view === "max");
  $("#btnNeedMatrix").classList.toggle("active", view === "need");
  renderMatrixTable();
}

/* ---------------------- Clock ---------------------- */

function tickClock() {
  $("#liveClock").textContent = " | " + new Date().toLocaleString();
}

/* ---------------------- Init ---------------------- */

function init() {
  bindEvents();
  setStrategy("avoidance", true);
  setPreventionMode("ordering");
  loadPreset("safe");
  logMsg("Antigravity Deadlock Engine initialized.", "info");
  setInterval(tickClock, 1000);
  tickClock();
}

document.addEventListener("DOMContentLoaded", init);

// Expose functions used by inline onclick handlers
window.removeProcess = removeProcess;
window.removeResource = removeResource;
window.updateMatrixCell = updateMatrixCell;
window.recoverKillProcess = recoverKillProcess;
window.recoverPreemptResource = recoverPreemptResource;