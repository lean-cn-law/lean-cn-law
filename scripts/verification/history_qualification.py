"""Reviewed exact manual native-history qualification, not a replacement for Core CI."""
from pathlib import Path
import os
import json
import hashlib
import time
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from verification.constitution_history_audit import build_targets, HISTORY_SUPPORT
from verification.partition_trial import build, resolve_packages, package_targets, allowed, project_rows, digest, run
from check_term_import_cycles import header_imports
from lean_module_path import source_path_for_module
from verification.verify import verify_constitution_history
from verification.run_registered_audits import registered_audits, run_audits


def require_reviewed_source(sha: str, *, root: Path = ROOT) -> None:
    if (not re.fullmatch(r"[0-9a-f]{40}", sha) or
            os.environ.get("GITHUB_REPOSITORY") != "lean-cn-law/lean-cn-law" or
            os.environ.get("GITHUB_EVENT_NAME") != "workflow_dispatch" or
            sha != os.environ.get("GITHUB_SHA") or
            subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip() != sha or
            subprocess.check_output(["git", "status", "--porcelain", "--untracked-files=no"],
                                    cwd=root, text=True).strip()):
        raise ValueError("qualification requires the reviewed current official Git commit")


def require_unbuilt(modules: list[str], *, root: Path = ROOT) -> None:
    # No timing can claim actual article compilation if a warm author's
    # artifact was restored or was transitively produced during preparation.
    for module in modules:
        for name in allowed(module):
            p = root / ".lake/build" / name
            if p.exists() or p.is_symlink():
                raise ValueError(f"article was already built before measurement: {module}")


def measure_history_compilation(targets: list[str], *, root: Path = ROOT, resident: bool = False) -> dict:
    """Separate exact actual author compilation from its dependency/support build."""
    authors = [m for m in targets if m not in HISTORY_SUPPORT]
    support = [m for m in targets if m in HISTORY_SUPPORT]
    if not authors or len(set(targets)) != len(targets):
        raise ValueError("empty or repeated actual history targets")
    tracked = set(subprocess.check_output(["git", "ls-files", "-z", "--", "*.lean"],
                                          cwd=root, text=True, encoding="utf-8").split("\0"))
    paths = [source_path_for_module(m).as_posix() for m in authors]
    if not all(p in tracked and (root / p).is_file() for p in paths):
        raise ValueError("untracked native author")
    start = time.monotonic()
    # Use the actual Lean header parser and pinned Lake environment, not text
    # heuristics or a law-specific dependency list.
    imports = set().union(*header_imports(root, paths))
    direct = imports - set(authors)
    local = {m for m in direct if source_path_for_module(m).as_posix() in tracked}
    dependencies = sorted(local | set(package_targets({"external": sorted(direct - local)})))
    require_unbuilt(authors, root=root)
    build(dependencies, label="history-author-dependencies", maximum_threads=2)
    build(dependencies, stock=True, label="history-author-dependencies")
    require_unbuilt(authors, root=root)
    if resident:
        # Opt-in only, same reviewed approval and existing native controls.
        # Tool preparation is outside the measured cold author stage.
        from verification.static_header import job as frontend
        if root.resolve()!=frontend.root:
            raise ValueError("resident frontend requires the reviewed actual root")
        frontend.trusted_trial_context(os.environ,approval="APPROVED_HISTORY_SHA")
        run(['lake','--no-cache','build',*frontend.preparation_targets(True)],label='history-resident-tools',threads=2)
        run(['lake','env',sys.executable,str(frontend.tools/'native_controls.py')],label='history-resident-controls',threads=1)
        require_unbuilt(authors, root=root)
    ready = time.monotonic()
    resident_receipt = None
    if resident:
        # The original roster is passed intact. Only the real source detector
        # chooses accelerated calls; the remaining targets use ordinary Lean.
        workers=frontend.resident_cpu_limit()
        def execute(args,env):
            transport=['STATIC_JOB='+env['STATIC_JOB']]
            if 'CNLAW_RESIDENT_LEAN' in env:transport.append('CNLAW_RESIDENT_LEAN='+env['CNLAW_RESIDENT_LEAN'])
            run(['env',*transport,*args],label='history-resident-actual',threads=workers)
        resident_receipt=frontend.cold_resident_build(paths,execute,approval="APPROVED_HISTORY_SHA",workers=workers)
        if resident_receipt["requested"]!=len(authors) or resident_receipt["resident"]+resident_receipt["ordinary_fallback"]!=len(authors):
            raise ValueError("incomplete original author compile roster")
    else:
        build(authors, label="history-author-compilation", maximum_threads=2)
    compiled = time.monotonic()
    build(authors, stock=True, label="history-author-compilation")
    artifacts = project_rows(authors)
    def seal(rows):
        return hashlib.sha256(json.dumps(rows, sort_keys=True).encode("utf-8")).hexdigest()
    receipt = {"authors": len(authors), "dependency_targets": dependencies,
               "source_roster_sha": seal({p: digest(root / p) for p in paths}),
               "artifact_sha": seal({name: digest(path) for name, path in artifacts.items()}),
               "artifact_count": len(artifacts), "preparation_seconds": ready - start,
               "author_compile_wall_seconds": compiled - ready,
               }
    if resident_receipt is not None:
        receipt["resident"] = resident_receipt
    verified = time.monotonic()
    receipt["author_stock_and_inventory_seconds"] = verified - compiled
    # The original support and complete stock build remain mandatory.
    build(support, label="history-support", maximum_threads=2)
    build(targets, stock=True, label="history-qualification")
    receipt["support_and_full_stock_seconds"] = time.monotonic() - verified
    print("Native author actual compile " + json.dumps(receipt, sort_keys=True), flush=True)
    return receipt


def main() -> None:
    require_reviewed_source(os.environ["APPROVED_HISTORY_SHA"], root=ROOT)
    subprocess.run([sys.executable, "scripts/verification/generate_constitution_historical_corpus.py"], cwd=ROOT, check=True)
    targets = build_targets(ROOT)
    resolve_packages()
    mode=os.getenv("CNLAW_HISTORY_RESIDENT","false")
    if mode not in ("true","false"):
        raise ValueError("invalid reviewed history compiler mode")
    if mode=="true":
        measure_history_compilation(targets, root=ROOT, resident=True)
    else:
        measure_history_compilation(targets, root=ROOT)
    started = time.monotonic()
    verify_constitution_history()
    print(f"Native history audit seconds: {time.monotonic() - started:.3f}", flush=True)
    # Existing registered native-source regression, not a legal model in CI.
    audits = registered_audits("supervisory-source-geometry", root=ROOT)
    if not audits:
        raise ValueError("missing registered supervisory source-geometry audit")
    started = time.monotonic()
    run_audits(audits, root=ROOT)
    print(f"Native registered source-geometry audit seconds: {time.monotonic() - started:.3f}", flush=True)
    require_reviewed_source(os.environ["APPROVED_HISTORY_SHA"], root=ROOT)


if __name__ == "__main__":
    main()
