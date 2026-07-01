from flask import Flask, request, jsonify
from flask_cors import CORS
from typing import Dict, List
import copy

app = Flask(__name__)
CORS(app)  

def compute_need(pid: str, rid: str, allocation: Dict, max_demand: Dict) -> int:
    m = max_demand.get(pid, {}).get(rid, 0)
    a = allocation.get(pid, {}).get(rid, 0)
    return max(0, m - a)


def compute_available(resources: List[Dict], allocation: Dict) -> Dict[str, int]:
    avail = {}
    for r in resources:
        rid = r["id"]
        used = sum(allocation.get(pid, {}).get(rid, 0) for pid in allocation)
        avail[rid] = r["total"] - used
    return avail


def bankers_safety(processes: List[str], resources: List[Dict],
                    allocation: Dict, max_demand: Dict):
    """
    Classic Banker's Algorithm safety check.
    Returns dict: { safe: bool, safe_sequence: [...], steps: [...] }
    """
    work = compute_available(resources, allocation)
    finish = {pid: False for pid in processes}
    safe_sequence = []
    steps = []

    progress = True
    while progress:
        progress = False
        for pid in processes:
            if finish[pid]:
                continue
            can_run = all(
                compute_need(pid, r["id"], allocation, max_demand) <= work[r["id"]]
                for r in resources
            )
            steps.append({"type": "check", "pid": pid, "ok": can_run, "work": dict(work)})
            if can_run:
                for r in resources:
                    rid = r["id"]
                    work[rid] += allocation.get(pid, {}).get(rid, 0)
                finish[pid] = True
                safe_sequence.append(pid)
                steps.append({"type": "finish", "pid": pid, "work": dict(work)})
                progress = True

    safe = all(finish.values())
    return {"safe": safe, "safe_sequence": safe_sequence, "steps": steps, "final_work": work}


def detect_deadlock(processes: List[str], resources: List[Dict],
                     allocation: Dict, max_demand: Dict):
    """
    Deadlock detection algorithm (single-instance + multi-instance generalized):
    Simulates which processes can finish given current allocation/need/availability.
    Any process that can never finish is part of a deadlock.
    """
    work = compute_available(resources, allocation)
    finish = {pid: False for pid in processes}

    progress = True
    while progress:
        progress = False
        for pid in processes:
            if finish[pid]:
                continue
            can_finish = all(
                compute_need(pid, r["id"], allocation, max_demand) <= work[r["id"]]
                for r in resources
            )
            if can_finish:
                for r in resources:
                    rid = r["id"]
                    work[rid] += allocation.get(pid, {}).get(rid, 0)
                finish[pid] = True
                progress = True

    deadlocked = [pid for pid in processes if not finish[pid]]
    return {"deadlocked": deadlocked, "has_deadlock": len(deadlocked) > 0}


def check_resource_ordering(pid: str, requested: Dict[str, int],
                             allocation: Dict, resources: List[Dict]):
    """Resource Ordering prevention policy: resources must be requested
    only in strictly increasing index order, eliminating circular wait."""
    res_index = {r["id"]: i for i, r in enumerate(resources)}
    requested_ids = [rid for rid, amt in requested.items() if amt > 0]
    if not requested_ids:
        return {"allowed": True}

    held_indices = [
        res_index[r["id"]] for r in resources
        if allocation.get(pid, {}).get(r["id"], 0) > 0
    ]
    max_held_idx = max(held_indices) if held_indices else -1
    min_requested_idx = min(res_index[rid] for rid in requested_ids)

    if min_requested_idx <= max_held_idx:
        return {
            "allowed": False,
            "reason": "Resource Ordering violated: must request resources in "
                      "strictly increasing index order.",
        }
    return {"allowed": True}


def check_hold_and_wait(pid: str, allocation: Dict, resources: List[Dict]):
    """Hold-and-Wait prevention policy: a process must not request more
    resources while already holding some."""
    holds_any = any(allocation.get(pid, {}).get(r["id"], 0) > 0 for r in resources)
    if holds_any:
        return {
            "allowed": False,
            "reason": "Hold-and-Wait Prevention: process must release all held "
                      "resources before requesting more.",
        }
    return {"allowed": True}



# REST endpoints


@app.route("/api/health", methods=["GET"])
def health():
    return jsonify({"status": "ok", "service": "Antigravity Deadlock Engine API"})


@app.route("/api/bankers", methods=["POST"])
def api_bankers():
    """
    Body: {
      "processes": ["P0","P1",...],
      "resources": [{"id":"R0","name":"R0","total":10}, ...],
      "allocation": {"P0": {"R0":0,"R1":1,"R2":0}, ...},
      "max": {"P0": {"R0":7,"R1":5,"R2":3}, ...}
    }
    """
    data = request.get_json(force=True)
    processes = data.get("processes", [])
    resources = data.get("resources", [])
    allocation = data.get("allocation", {})
    max_demand = data.get("max", {})

    result = bankers_safety(processes, resources, allocation, max_demand)
    return jsonify(result)


@app.route("/api/detect", methods=["POST"])
def api_detect():
    data = request.get_json(force=True)
    processes = data.get("processes", [])
    resources = data.get("resources", [])
    allocation = data.get("allocation", {})
    max_demand = data.get("max", {})

    result = detect_deadlock(processes, resources, allocation, max_demand)
    return jsonify(result)


@app.route("/api/request", methods=["POST"])
def api_request_resources():
    """
    Validates and (if avoidance strategy) tentatively grants a resource
    request, returning whether it's safe to grant.

    Body adds: { "pid": "P1", "request": {"R0":1,"R1":0}, "strategy": "avoidance" }
    """
    data = request.get_json(force=True)
    processes = data.get("processes", [])
    resources = data.get("resources", [])
    allocation = copy.deepcopy(data.get("allocation", {}))
    max_demand = data.get("max", {})
    pid = data.get("pid")
    req_vector = data.get("request", {})
    strategy = data.get("strategy", "avoidance")
    prevention_mode = data.get("prevention_mode", "ordering")

    # Prevention policy check
    if strategy == "prevention":
        check = (check_resource_ordering(pid, req_vector, allocation, resources)
                 if prevention_mode == "ordering"
                 else check_hold_and_wait(pid, allocation, resources))
        if not check["allowed"]:
            return jsonify({"granted": False, "reason": check["reason"]})

    # Need / availability validation
    available = compute_available(resources, allocation)
    for r in resources:
        rid = r["id"]
        amt = req_vector.get(rid, 0)
        if amt == 0:
            continue
        if amt > compute_need(pid, rid, allocation, max_demand):
            return jsonify({"granted": False, "reason": f"Request exceeds declared need for {rid}."})
        if amt > available[rid]:
            return jsonify({"granted": False, "reason": f"Request exceeds availability for {rid}."})

    if strategy == "avoidance":
        tentative = copy.deepcopy(allocation)
        tentative.setdefault(pid, {})
        for r in resources:
            rid = r["id"]
            tentative[pid][rid] = tentative[pid].get(rid, 0) + req_vector.get(rid, 0)
        safety = bankers_safety(processes, resources, tentative, max_demand)
        if not safety["safe"]:
            return jsonify({"granted": False, "reason": "Granting would lead to an unsafe state."})
        return jsonify({"granted": True, "allocation": tentative, "safe_sequence": safety["safe_sequence"]})

    # detection / prevention: grant directly since checks passed
    allocation.setdefault(pid, {})
    for r in resources:
        rid = r["id"]
        allocation[pid][rid] = allocation[pid].get(rid, 0) + req_vector.get(rid, 0)
    return jsonify({"granted": True, "allocation": allocation})


@app.route("/api/recover", methods=["POST"])
def api_recover():
    """
    Recovery actions for deadlock: kill process or preempt a resource.
    Body: { "action": "kill"|"preempt", "pid": "P1", "rid": "R0", "amount": 1,
            "allocation": {...} }
    """
    data = request.get_json(force=True)
    allocation = copy.deepcopy(data.get("allocation", {}))
    action = data.get("action")
    pid = data.get("pid")

    if action == "kill":
        if pid in allocation:
            allocation[pid] = {rid: 0 for rid in allocation[pid]}
        return jsonify({"allocation": allocation, "message": f"{pid} terminated; resources released."})

    if action == "preempt":
        rid = data.get("rid")
        amount = data.get("amount", 1)
        cur = allocation.get(pid, {}).get(rid, 0)
        take = min(amount, cur)
        allocation.setdefault(pid, {})[rid] = cur - take
        return jsonify({"allocation": allocation, "message": f"Preempted {take} of {rid} from {pid}."})

    return jsonify({"error": "Unknown recovery action."}), 400


if __name__ == "__main__":
    app.run(debug=True, port=5000)