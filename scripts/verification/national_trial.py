"""Reviewed manual regression qualification, never the ordinary gate."""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from verification import partition_trial as trial
from verification import run_ci_workers as ci
from verification import run_regressions as rr
from verification import package_artifact_cache as pkg

ROOT = trial.ROOT
SHARD_INDICES = ci.SHARDS["national"]  # Original public trial scope.


def trial_scope(lane):
    if lane not in ci.SHARDS:
        raise ValueError("unknown regression qualification lane")
    return ci.SHARDS[lane]


def source_identity(lane="national"):
    trial_scope(lane)
    env = os.environ
    if (env.get("GITHUB_EVENT_NAME") != "workflow_dispatch" or
            env.get("GITHUB_REPOSITORY") != "lean-cn-law/lean-cn-law" or
            env.get("GITHUB_SHA") != env.get("APPROVED_PARTITION_SHA")):
        raise ValueError("not an approved manual regression trial")
    head = trial.git("rev-parse", "HEAD").decode().strip()
    base = env.get("CNLAW_CI_TRUSTED_BASE_SHA", "")
    if (head != env["GITHUB_SHA"] or not re.fullmatch(r"[0-9a-f]{40}", base) or
            not env["GITHUB_RUN_ID"].isdigit() or not env["GITHUB_RUN_ATTEMPT"].isdigit()):
        raise ValueError("missing reviewed source or protected baseline")
    if (trial.git("diff", "--name-only", "HEAD").strip() or
            trial.git("ls-files","--others","--exclude-standard","-z","--","*.lean")):
        raise ValueError("changed source")
    result = dict(repo=env["GITHUB_REPOSITORY_ID"],run=env["GITHUB_RUN_ID"],
                  attempt=env["GITHUB_RUN_ATTEMPT"],commit=head,
                  tree=trial.git("rev-parse","HEAD^{tree}").decode().strip(),base=base)
    # Keep the already qualified National receipt format unchanged. A Core
    # receipt is additionally bound to its lane and cannot become National.
    if lane != "national":
        result["lane"] = lane
    return result


def full_identity(lane="national"):
    result = dict(trial.identity(), baseline=source_identity(lane)["base"])
    if lane != "national":
        result["qualification_lane"] = lane
    return result


def discover(root=ROOT):
    sys.path.insert(0, str(root))
    loader = unittest.TestLoader()
    cases = list(rr.cases(loader.discover(str(root / "scripts/tests"))))
    if loader.errors:
        raise ValueError("National qualification test discovery failed: " + "\n".join(loader.errors))
    return cases


def read_plan(path, lane="national"):
    data = json.loads(path.read_text(encoding="utf-8"))
    if set(data) != {"identity","matrix","digest","warm_targets","groups"} or data["identity"] != source_identity(lane):
        raise ValueError("cross-run/source National qualification plan")
    if data["digest"] != rr.matrix_digest(data["matrix"]):
        raise ValueError("matrix plan digest mismatch")
    if data["matrix"]["indices"] != list(trial_scope(lane)) or data["matrix"]["count"] != 4:
        raise ValueError("wrong original regression shard scope")
    return data


def validate_seed_plan(plan):
    if set(plan) != {"identity","matrix","digest","warm_targets","groups"}:
        raise ValueError("wrong National seed plan")
    if plan["digest"] != rr.matrix_digest(plan["matrix"]):
        raise ValueError("seed matrix digest mismatch")
    if set(plan["groups"]) != {"common"} or not plan["groups"]["common"]:
        raise ValueError("missing seed project closure")
    common = plan["groups"]["common"]
    targets = plan["warm_targets"]
    tracked = set(trial.git("ls-files","-z","--","*.lean").decode().split("\0"))
    if (common != sorted(set(common)) or not targets or len(targets) != len(set(targets))
            or not set(targets) <= set(common)):
        raise ValueError("incorrect seed target coverage")
    for m in common:
        if not trial.valid_module_name(m) or trial.source_path_for_module(m).as_posix() not in tracked:
            raise ValueError("unverified warm project owner")
    if any(m in ("CnLaw", "Main") for m in common):
        raise ValueError("aggregate root cannot seed isolated tests")


def seed(plan_path, seed_path, lane="national"):
    ident = full_identity(lane)
    original = source_identity(lane)
    discovered = discover()
    matrix = rr.matrix_plan(discovered, trial_scope(lane), other_parts=3)
    trial.resolve_packages()
    targets = list(ci.planned_warm_targets(ROOT))
    ci.prepare_regressions(ROOT, targets)
    trial.build(targets, stock=True, label="national-warm")
    closure = ci.query_module_import_closures(ROOT, targets)
    modules = set(targets).union(*(closure.values()))
    tracked = set(trial.git("ls-files","-z","--","*.lean").decode().split("\0"))
    project = sorted(m for m in modules if trial.valid_module_name(m)
                     and trial.source_path_for_module(m).as_posix() in tracked)
    plan = dict(identity=original,matrix=matrix,digest=rr.matrix_digest(matrix),
                warm_targets=targets,groups={"common":project})
    validate_seed_plan(plan)
    trial.build(project, stock=True, label="national-seed")
    with tempfile.TemporaryDirectory(prefix="national-warm-",dir=ROOT/".lake") as folder:
        snapshot = Path(folder)/"packages"
        paths = {trial.source_path_for_module(m).with_suffix("").as_posix()
                 for m in modules if trial.valid_module_name(m)}
        if not pkg.save_snapshot(ROOT,snapshot,paths):
            raise ValueError("no locked package seed")
        files = trial.project_rows(project)
        files.update({"packages/"+q.relative_to(snapshot).as_posix():q
                      for q in snapshot.rglob("*") if q.is_file()})
        trial.packet(seed_path,ident,"common",plan,files)
    plan_path.write_text(json.dumps(plan,sort_keys=True),encoding="utf-8")
    if full_identity(lane)!=ident or source_identity(lane)!=original:
        raise ValueError("seed changed during build")
    with Path(os.environ["GITHUB_OUTPUT"]).open("a",encoding="utf-8") as out:
        out.write("matrix="+json.dumps(list(matrix["slots"]),separators=(",",":"))+"\n")
    print(lane.title(),"qualification discovery",len(discovered),"slots",
          {s:len(ids) for s,ids in matrix["slots"].items()},flush=True)


def complete_received(common):
    # Module packets intentionally exclude native binaries. Only the actual
    # official stale status (exit 3) can trigger ordinary local completion
    # from the exact locked sources. A proof failure is never a cache miss.
    trial.build(common, label="national-received-completion",
                maximum_threads=2, limit=2000, resume=True)
    trial.build(common, stock=True, label="national-received")


def ordinary_seed(plan, work):
    """Rebuild only from the exact pinned private checkout, never the seed."""
    targets = list(ci.planned_warm_targets(work))
    if targets != plan["warm_targets"]:
        raise ValueError("different actual warm target plan")
    print("National incompatible ABI; no project/package artifacts imported; ordinary local build",flush=True)
    ci.prepare_regressions(work, targets)
    trial.build(targets, stock=True, label="national-abi-local-warm")
    closure = ci.query_module_import_closures(work, targets)
    modules = set(targets).union(*(closure.values()))
    tracked = set(trial.git("ls-files","-z","--","*.lean").decode().split("\0"))
    project = sorted(m for m in modules if trial.valid_module_name(m)
                     and trial.source_path_for_module(m).as_posix() in tracked)
    if project != plan["groups"]["common"]:
        raise ValueError("different actual local project closure")
    trial.build(project, stock=True, label="national-abi-local-stock")


def install_seed(plan, artifact, work):
    lane = plan.get("identity", {}).get("lane", "national")
    ident = full_identity(lane)
    before = trial.ROOT
    # One-shot isolated CLI: packet identity is established in the original
    # reviewed checkout, all package/project writes stay in the private tree.
    trial.ROOT = work
    try:
        trial.resolve_packages()
        with tempfile.TemporaryDirectory(prefix="national-receive-",dir=work/".lake") as path:
            stage = Path(path)
            def same_plan(received):
                validate_seed_plan(received)
                if received != plan:
                    raise ValueError("seed and independent plan differ")
            try:
                record = trial.read_packet(artifact,ident,"common",stage,plan_validator=same_plan)
            except trial.PartitionABIIncompatible:
                ordinary_seed(plan, work)
                return
            if record["plan"] != plan:
                raise ValueError("seed and independent plan differ")
            trial.install_packages(stage,record)
            trial.install_projects(stage,record)
            common = plan["groups"]["common"]
            expected = {q: row["sha"] for q,row in record["files"].items()
                        if q.startswith("project/")}
            before_pieces = {q: trial.digest(p) for q,p in trial.project_rows(common).items()}
            if any(before_pieces.get(q)!=h for q,h in expected.items()):
                raise ValueError("restored project seed changed before completion")
            complete_received(common)
            after_pieces = {q: trial.digest(p) for q,p in trial.project_rows(common).items()}
            print("National project seed pieces",json.dumps(dict(
                transported=len(expected),unchanged=sum(after_pieces.get(q)==h for q,h in expected.items()),
                changed=sum(after_pieces.get(q)!=h for q,h in expected.items()),
                new_pieces=len(set(after_pieces)-set(expected)))),flush=True)
        # The actual original warm planner is run on this exact source/ABI;
        # a producer cannot arbitrarily omit a changed required warm target.
        actual = list(ci.planned_warm_targets(work))
        if actual != plan["warm_targets"]:
            raise ValueError("different actual warm target plan")
    finally:
        trial.ROOT = before


def worker(plan_path, seed_path, slot, result_path, lane="national"):
    plan=read_plan(plan_path, lane)
    if slot not in plan["matrix"]["slots"]:
        raise ValueError("unknown National trial slot")
    source=source_identity(lane)
    with tempfile.TemporaryDirectory(prefix="national-regression-") as folder:
        work=Path(folder)
        ci.checkout(ROOT,work,source["commit"])
        if "-corpus-" not in slot:
            install_seed(plan, seed_path, work)
        env=ci.set_context(dict(os.environ,CNLAW_TEST_LEAN_HEADER="1",LEAN_NUM_THREADS="1"),ROOT)
        # Consume neither credentials nor code from a shared writable seed.
        env.pop("GH_TOKEN",None)
        subprocess.run([sys.executable,"scripts/verification/run_regressions.py",
            "--matrix-plan",str(plan_path),"--matrix-slot",slot,
            "--matrix-receipt",str(result_path)],cwd=work,env=env,check=True)


def core_primary_script(workflow):
    """Use the unchanged ordinary workflow's exact primary CHECKS script.

    A manual trial does not claim PR-only branch or aggregate equivalence.
    Reject ambiguous, moved, or malformed boundaries rather than selecting
    a shorter proof list. The reviewed workflow remains the single source.
    """
    if not isinstance(workflow, str):
        raise ValueError("invalid ordinary Core workflow")
    marker = "          python3 scripts/verification/run_ci_workers.py core <<'CHECKS'\n"
    end = "          CHECKS\n"
    if workflow.count(marker) != 1:
        raise ValueError("missing or ambiguous ordinary Core primary")
    before, suffix = workflow.split(marker, 1)
    verify = before.rpartition("\n  verify:\n")[2]
    if (not verify or re.search(r"(?m)^  [\w-]+:$", verify) or
            verify.count("      - name: Core proofs, PR gates and regression shards 0 and 2\n") != 1):
        raise ValueError("ordinary Core script outside its required step")
    body, delimiter, rest = suffix.partition(end)
    if (not delimiter or not body.strip() or
            not rest.startswith("\n      - name: Verify independent-layer coverage, Pairing build & axiom audit (core layer)\n") or
            any(line and not line.startswith("          ") for line in body.splitlines())):
        raise ValueError("unexpected ordinary Core script boundary")
    return "\n".join(line[10:] for line in body.splitlines())


def primary(plan_path, seed_path, stage, partitions=None, lane="national", *,
            left_common=None, right_common=None):
    plan = read_plan(plan_path, lane)
    if (left_common is not None or right_common is not None) and (lane != "core" or partitions is None):
        raise ValueError("replacement parents require the Core full partition")
    if stage == "core" and lane == "core":
        if seed_path is not None or partitions is None or len(partitions) != 3:
            raise ValueError("Core primary requires only the complete ordinary partition")
        workflow = trial.git("show", "HEAD:.github/workflows/ci.yml")
        if (ROOT / ".github/workflows/ci.yml").read_bytes() != workflow:
            raise ValueError("ordinary Core workflow differs from reviewed source")
        commands = (core_primary_script(workflow.decode("utf-8")),)
    elif lane != "national":
        raise ValueError("wrong original primary scope")
    elif stage == "national":
        if partitions is not None:
            raise ValueError("ordinary partition is reserved for NormVerify")
        commands = (
            "python3 scripts/verify_all.py --stage national",
            "python3 scripts/verify_coverage.py --audit-independent --layer national --no-base --reuse-local-package-build",
        )
    elif stage == "norm-verify":
        commands = ("python3 scripts/verify_all.py --stage norm-verify",)
    else:
        raise ValueError("unknown National primary stage")
    if partitions is None:
        install_seed(plan, seed_path, ROOT)
    else:
        # Do not mix separate regression and ordinary partition artifacts.
        # Existing full receipt, exact-source/ABI, and stock Lake validation
        # run in this checkout before independent overlay generation.
        if len(partitions) != 3:
            raise ValueError("incomplete ordinary partition")
        # The same complete original assembler authenticates producer,
        # children, optional rebuilt parents, original plan and runtime ABI.
        # An incompatible ABI takes its ordinary stock-checked local route;
        # source/corruption errors never fall back to an unverified cache.
        parents = [flag for name,path in (("--left-common",left_common),
                                          ("--right-common",right_common))
                   if path is not None for flag in (name,str(path))]
        subprocess.run([sys.executable, "scripts/verification/partition_trial.py",
                        "assemble", *map(str, partitions), *parents], cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory(prefix="national-primary-") as folder:
        env = ci.primary_env(folder, False)
        if lane == "core":
            # Ordinary classification explicitly sets true for manual work.
            # The optional trial only runs workflow_dispatch, not PR-only gates.
            env.update(NEEDS_BROWSER_TESTS="true", TRANSITION="")
        subprocess.run(["bash", "-eo", "pipefail", "-c", "\n".join(commands)],
                       cwd=ROOT, env=env, check=True)


def verify_core_primary_jobs(jobs, source):
    # Require the actual official job metadata, not just the worker result
    # archives. Only the Core opt-in aggregate adds this independent check.
    for name in ("Core trial seed", "Core trial primary proofs"):
        rows = [job for job in jobs if job["name"] == name]
        if len(rows) != 1:
            raise ValueError("missing or duplicate Core primary job")
        job, = rows
        if (job["run_id"] != int(source["run"]) or job["head_sha"] != source["commit"] or
                job["status"] != "completed" or job["conclusion"] != "success"):
            raise ValueError("unsuccessful or foreign Core primary job")


def aggregate(plan_path, directory, lane="national"):
    plan=read_plan(plan_path, lane)
    source=source_identity(lane)
    api=f"repos/{os.environ['GITHUB_REPOSITORY']}/actions"
    def get(path):
        return subprocess.check_output(["gh","api",api+"/"+path],timeout=60).decode()
    data=json.loads(get(f"runs/{source['run']}/attempts/{source['attempt']}/jobs?per_page=100"))
    if data["total_count"]!=len(data["jobs"]):
        raise ValueError("incomplete official qualification job inventory")
    if lane == "core":
        verify_core_primary_jobs(data["jobs"], source)
    prefix = lane.title() + " qualification ("
    jobs={s:f"{prefix}{s})" for s in plan["matrix"]["slots"]}
    actual_names=[j["name"] for j in data["jobs"] if j["name"].startswith(prefix)]
    if sorted(actual_names)!=sorted(jobs.values()):
        raise ValueError("extra or missing official National worker")
    from verification.partition_wait import collect_named, read_job_log, receipt_pattern
    pattern=receipt_pattern(lane.upper()+"_PACKET", "[0-9]+-(?:corpus|probes|replays|other)-[0-9]+")
    receipts=collect_named(data["jobs"],lambda j:read_job_log(api,j),source["run"],source["commit"],jobs,pattern)
    if receipts is None:
        raise ValueError("missing successful official National worker")
    results=[]
    for slot,(artifact,digest) in receipts.items():
        out=directory/(slot+".json")
        subprocess.run(["bash","scripts/verification/partition_download.sh",artifact,digest,
            f"{lane}-trial-{slot}-{source['attempt']}",str(out)],check=True,timeout=600)
        results.append(json.loads(out.read_text(encoding="utf-8")))
    os.environ.pop("GH_TOKEN",None)
    rr.verify_matrix_receipts(discover(),plan["matrix"],source,results)
    print(f"{lane.upper()} QUALIFICATION MATRIX PASSED; ordinary {lane} gate unchanged",flush=True)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("phase",choices=("seed","worker","primary","aggregate"))
    p.add_argument("plan",type=Path)
    p.add_argument("other",type=Path,nargs="?")
    p.add_argument("--slot")
    p.add_argument("--receipt",type=Path)
    p.add_argument("--primary-stage",choices=("national","norm-verify","core"))
    p.add_argument("--lane",choices=tuple(ci.SHARDS),default="national")
    p.add_argument("--partition",nargs=3,type=Path)
    p.add_argument("--left-common",type=Path)
    p.add_argument("--right-common",type=Path)
    a=p.parse_args()
    core_primary = a.phase == "primary" and a.primary_stage == "core" and a.lane == "core"
    if (a.other is None) != core_primary:
        p.error("ordinary seed/output path required except for the partition-only Core primary")
    if (a.left_common is not None or a.right_common is not None) and not core_primary:
        p.error("replacement common parents require the partition-only Core primary")
    if a.phase=="seed":seed(a.plan,a.other,a.lane)
    elif a.phase=="primary":
        if not a.primary_stage:p.error("--primary-stage is required for primary")
        primary(a.plan,a.other,a.primary_stage,a.partition,a.lane,
                left_common=a.left_common,right_common=a.right_common)
    elif a.phase=="worker":worker(a.plan,a.other,a.slot,a.receipt,a.lane)
    else:aggregate(a.plan,a.other,a.lane)


if __name__=="__main__":
    main()
