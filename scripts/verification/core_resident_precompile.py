"""Reviewed same-checkout cold author prepass for the actual required Core.

The original Core build still receives every module and runs all its gates.
This optional manual trial cannot authorize PR/default acceleration or trust
an externally restored author artifact.
"""
from pathlib import Path
import hashlib
import json
import os
import subprocess
import sys
import time

from lean_module_path import source_path_for_module, valid_module_name
from verification.check_architecture_imports import formalized_modules
from verification.history_qualification import (
    actual_author_outputs, author_output_names, require_reviewed_source,
    require_ab_parity, seal,
)
from verification.partition_trial import build, digest, package_targets, resolve_packages, run
from verification.static_header import job as frontend

ROOT = Path(__file__).resolve().parents[2]
APPROVAL = "APPROVED_CORE_RESIDENT_SHA"


def cold_authors(root, modules):
    """Never remove an existing output, including incomplete or warm hints."""
    build_root = root / ".lake/build"
    return [m for m in modules if not any(
        (build_root / q).exists() or (build_root / q).is_symlink()
        for q in author_output_names(m))]


def independent_cold_roots(cold, closures):
    """Only roots no other cold author imports, using actual Lake transImports.

    Preparing a selected root's dependencies cannot build another selected
    author. Shared or dependent authors remain on ordinary Lake.
    """
    if (len(cold) != len(set(cold)) or set(closures) != set(cold) or
            any(not valid_module_name(m) for m in cold)):
        raise ValueError("incomplete actual cold author closure roster")
    for module, dependencies in closures.items():
        if (not isinstance(dependencies, set) or module in dependencies or
                any(not valid_module_name(d) for d in dependencies)):
            raise ValueError("malformed actual Lake author closure")
    imported = set().union(*closures.values()) if cold else set()
    return [m for m in cold if m not in imported]


def driver_sha(root):
    # Existing reviewed Git source authority includes this scheduler,
    # even though the native adapter's seal enumerates its own files.
    relative = Path(__file__).resolve().relative_to(root).as_posix()
    committed = subprocess.check_output(["git","show","HEAD:"+relative],cwd=root)
    actual = hashlib.sha256(committed).hexdigest()
    if actual != digest(root/relative):
        raise ValueError("reviewed Core scheduler source changed")
    return actual


def qualify_prepass(root, project_modules, closure_lookup):
    """Run before other Core/regression compilers start in the official root."""
    if os.getenv("CNLAW_CORE_RESIDENT_REQUEST")!="true" or os.getenv("CORE_RESIDENT_CONFLICT")!="false":
        raise ValueError("explicit separate reviewed Core resident qualification required")
    sha = os.environ[APPROVAL]
    require_reviewed_source(sha, root=root)
    if sys.platform != "linux" or root.resolve() != ROOT or root != frontend.root:
        raise ValueError("reviewed Core resident prepass requires original Linux checkout")
    frontend.trusted_trial_context(os.environ, approval=APPROVAL)
    input_driver = driver_sha(root)
    started = time.monotonic()
    source_set = set(formalized_modules(root))
    candidates = [m for m in project_modules if m in source_set]
    if len(candidates)!=len(set(candidates)) or source_set != set(candidates):
        raise ValueError("formalized author omitted from original Core roster")
    tracked = set(subprocess.check_output(
        ["git","ls-files","-z","--","*.lean"],cwd=root,text=True,encoding="utf8").split("\0"))
    if any((p:=source_path_for_module(m).as_posix()) not in tracked or
           not (root/p).is_file() or (root/p).resolve()!=root/p for m in candidates):
        raise ValueError("untracked/noncanonical Core author source")
    cold = cold_authors(root,candidates)
    if not cold:
        print("Reviewed Core resident prepass: no cold author targets; original ordinary Core",flush=True)
        return None
    resolve_packages()
    try:
        # The same bounded actual Lake transImports query used by the
        # existing Core scheduler, not an inferred source graph.
        closures = closure_lookup(root,cold)
        leaves = independent_cold_roots(cold,closures)
    except (OSError,ValueError,subprocess.CalledProcessError) as exc:
        # No native compiler has run. Preserve the original ordinary path
        # with the actual planning reason rather than treating it as a pass.
        print(f"Reviewed Core resident prepass unavailable before build: {exc}; original ordinary Core",flush=True)
        return None
    if not leaves:
        print("Reviewed Core resident prepass: no independent cold roots; original ordinary Core",flush=True)
        return None
    dependencies = set().union(*(closures[m] for m in leaves))
    if dependencies & set(leaves):
        raise ValueError("selected Core author appears in prepared dependency closure")
    local = {m for m in dependencies if source_path_for_module(m).as_posix() in tracked}
    deps = sorted(local | set(package_targets({"external":sorted(dependencies-local)})))
    build(deps,label="core-resident-dependencies",maximum_threads=2,limit=2000)
    build(deps,stock=True,label="core-resident-dependencies")
    run(["lake","--no-cache","build",*frontend.preparation_targets(True)],
        label="core-resident-tools",threads=2)
    run(["lake","env",sys.executable,str(frontend.tools/"native_controls.py")],
        label="core-resident-original-controls",threads=1)
    # Actual control dependencies can have produced ordinary outputs.
    # They do not count as acceleration and are never removed.
    requested = cold_authors(root,leaves)
    if not requested:
        print("Reviewed Core resident prepass: preparation warmed every root; original ordinary Core",flush=True)
        return None
    prepared = time.monotonic()
    workers=frontend.resident_cpu_limit()
    def execute(args,env):
        transport=["STATIC_JOB="+env["STATIC_JOB"]]
        if "CNLAW_RESIDENT_LEAN" in env:transport.append("CNLAW_RESIDENT_LEAN="+env["CNLAW_RESIDENT_LEAN"])
        run(["env",*transport,*args],label="core-resident-author-actual",threads=workers)
    paths=[source_path_for_module(m).as_posix() for m in requested]
    # Real cold native/fallback compile. Keep the original per-worker
    # actual ordinary byte/diagnostic controls. Failure after launch is
    # fatal, never hidden by the final ordinary Core.
    receipt=frontend.cold_resident_build(paths,execute,approval=APPROVAL,workers=workers,trim_header=True)
    compiled=time.monotonic()
    if (receipt["requested"]!=len(requested) or receipt["resident"]+receipt["ordinary_fallback"]!=len(requested)
            or (receipt["resident"] and not receipt["ordinary_comparisons"])):
        raise ValueError("incomplete actual Core resident/fallback receipt")
    build(requested,stock=True,label="core-resident-author")
    actual=actual_author_outputs(requested,root=root)
    result=dict(candidate=sha,driver=input_driver,modules=requested,actual=actual,receipt=receipt,
        counts=dict(original_core=len(project_modules),formalized=len(candidates),cold=len(cold),
                    dependency_ordinary=len(cold)-len(leaves),warmed_during_preparation=len(leaves)-len(requested)),
        preparation_seconds=prepared-started,author_wall_seconds=compiled-prepared,
        stock_inventory_seconds=time.monotonic()-compiled)
    print("Provisional reviewed Core resident prepass "+json.dumps({
        "candidate":sha,"counts":result["counts"],"requested":len(requested),"resident":receipt["resident"],
        "ordinary_fallback":receipt["ordinary_fallback"],"source":receipt["source"],
        "preparation_seconds":result["preparation_seconds"],"author_wall_seconds":result["author_wall_seconds"],
        "stock_inventory_seconds":result["stock_inventory_seconds"]},sort_keys=True),flush=True)
    return result


def finish_prepass(root,result):
    """Called only after the unchanged required Core and regression workers."""
    if result is None:return
    require_reviewed_source(result["candidate"],root=root)
    frontend.trusted_trial_context(os.environ,approval=APPROVAL)
    if driver_sha(root)!=result["driver"] or frontend.fingerprint(frontend.manifest())!=result["receipt"]["source"]:
        raise ValueError("reviewed Core resident source changed after prepass")
    started=time.monotonic()
    build(result["modules"],stock=True,label="core-resident-final-stock")
    actual=actual_author_outputs(result["modules"],root=root)
    require_ab_parity(result["actual"],actual)
    # A changed real trace means ordinary Core may have recompiled that
    # author. Do not count an identical artifact from a second build as a
    # successful reuse or acceleration qualification.
    if actual["traces"]!=result["actual"]["traces"]:
        raise ValueError("original Core did not retain exact prepass author traces")
    print("Reviewed Core resident prepass retained by original required Core "+json.dumps({
        "candidate":result["candidate"],"counts":result["counts"],"requested":len(result["modules"]),
        "resident":result["receipt"]["resident"],"ordinary_fallback":result["receipt"]["ordinary_fallback"],
        "ordinary_comparisons":result["receipt"]["ordinary_comparisons"],
        "preparation_seconds":result["preparation_seconds"],"author_wall_seconds":result["author_wall_seconds"],
        "stock_inventory_seconds":result["stock_inventory_seconds"],"final_stock_inventory_seconds":time.monotonic()-started,
        "artifact_sha":seal(actual["artifacts"]),"setup_sha":seal(actual["setups"]),
        "diagnostic_sha":seal(actual["diagnostics"]),"trace_sha":seal(actual["traces"]),
        "original_core_and_regressions_passed":True},sort_keys=True),flush=True)
