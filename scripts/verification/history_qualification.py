"""Reviewed exact manual native-history qualification, not a replacement for Core CI."""
from pathlib import Path
import os
import json
import hashlib
import time
import tempfile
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


def seal(rows):
    return hashlib.sha256(json.dumps(rows, sort_keys=True).encode("utf-8")).hexdigest()


def author_output_names(module: str) -> set[str]:
    # Existing transport inventory plus LakeNative cold-only sidecars.
    stem = source_path_for_module(module).with_suffix('').as_posix()
    return allowed(module) | {f"{tree}/{stem}{suffix}" for tree, suffixes in {
        "lib/lean": (".ltar", ".ltar.hash"),
        "ir": (".setup.json", ".bc", ".bc.hash", ".ltar", ".ltar.hash"),
    }.items() for suffix in suffixes}


def actual_author_outputs(authors: list[str], *, root: Path) -> dict:
    # Full independent cold ordinary output comparison, not just the
    # resident worker cohort's original representative diagnostic controls.
    from verification.package_artifact_cache import no_links
    build_root = root / ".lake/build"
    if not build_root.is_dir() or build_root.resolve() != build_root:
        raise ValueError("noncanonical actual build root")
    rows, setup, traces, diagnostics, inventory = {}, {}, {}, {}, {}
    for module in authors:
        stem = source_path_for_module(module).with_suffix('').as_posix()
        required = [f"lib/lean/{stem}.olean", f"lib/lean/{stem}.ilean",
                    f"ir/{stem}.c", f"ir/{stem}.setup.json", f"lib/lean/{stem}.trace"]
        names = author_output_names(module)
        for name in sorted(names):
            path = build_root / name
            if not path.exists() and not path.is_symlink():
                continue
            if not path.is_file() or not no_links(root, path):
                raise ValueError("linked or nonregular actual author output: " + name)
            inventory[name] = {"sha": digest(path), "bytes": path.stat().st_size}
        if any(name not in inventory for name in required):
            raise ValueError("missing actual author output: " + module)
        for name in required[:3]:
            rows[name] = inventory[name]
        setup[module] = inventory[required[3]]
        trace = json.loads((build_root / required[4]).read_bytes())
        if trace.get("synthetic") is not False or not trace.get("outputs", {}).get("o"):
            raise ValueError("missing actual compiler trace: " + module)
        # Pinned Lake Actions.compileLeanModule calls rawProc, then logs
        # every parsed SerialMessage and remaining stdout/stderr. Its one
        # initial verbose command differs by the reviewed compiler shim;
        # compare every subsequent actual log entry, including warnings.
        log = trace.get("log")
        if (not isinstance(log, list) or not log or
                not all(isinstance(e, dict) and set(e)=={"level","message"} and
                        isinstance(e["level"], str) and isinstance(e["message"], str) for e in log) or
                log[0]["level"] != "trace" or
                not log[0]["message"].startswith(".> LEAN_PATH=") or
                str(root/source_path_for_module(module)) not in log[0]["message"] or
                not log[0]["message"].endswith(" --json")):
            raise ValueError("missing actual Lake diagnostic log: " + module)
        diagnostics[module] = log[1:]
        traces[module] = inventory[required[4]]
    if len(rows) != 3*len(authors) or len(setup) != len(authors) or len(traces) != len(authors) or len(diagnostics) != len(authors):
        raise ValueError("incomplete actual A/B output roster")
    return dict(artifacts=rows, setups=setup, traces=traces, diagnostics=diagnostics, inventory=inventory)


def preserve_author_outputs(authors, outputs, backup, *, root):
    # The reviewed disposable job exclusively owns these exact cold outputs.
    # Retain bytes until the comparison ends, not broad clean/remove.
    from verification.package_artifact_cache import no_links
    if backup.resolve() != backup or backup.parent != root / ".lake" or not backup.is_dir():
        raise ValueError("noncanonical private A/B backup")
    build_root = root / ".lake/build"
    expected = set().union(*(author_output_names(m) for m in authors))
    if not outputs["inventory"].keys() <= expected:
        raise ValueError("unexpected actual output path")
    for name in sorted(expected):
        path = build_root / name
        if path.exists() or path.is_symlink():
            if name not in outputs["inventory"] or not path.is_file() or not no_links(root, path):
                raise ValueError("actual author output inventory drift")
            row = outputs["inventory"][name]
            if {"sha": digest(path), "bytes": path.stat().st_size} != row:
                raise ValueError("actual author output bytes drift")
            dest = backup / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            if dest.exists() or dest.is_symlink():
                raise ValueError("A/B backup collision")
            os.replace(path, dest)
            if {"sha": digest(dest), "bytes": dest.stat().st_size} != row:
                raise ValueError("actual ordinary output preservation failed")
        elif name in outputs["inventory"]:
            raise ValueError("missing inventoried actual author output")
    if any((build_root / name).exists() or (build_root / name).is_symlink() for name in expected):
        raise ValueError("author output remained warm")


def require_ab_parity(ordinary, candidate):
    for kind in ("artifacts", "setups", "diagnostics"):
        if ordinary[kind] != candidate[kind]:
            mismatches = sorted(k for k in ordinary[kind].keys() | candidate[kind].keys()
                                if ordinary[kind].get(k) != candidate[kind].get(k))
            raise ValueError(f"full cold A/B {kind} differ: {mismatches}")
    if ordinary["traces"].keys() != candidate["traces"].keys():
        raise ValueError("full cold A/B trace roster differs")


def measure_history_compilation(targets: list[str], *, root: Path = ROOT, resident: bool = False,
                                full_ab: bool = False, profile: bool = False) -> dict:
    """Separate exact actual author compilation from its dependency/support build."""
    if profile and (full_ab or not resident or os.environ.get("CNLAW_HISTORY_PROFILE")!="true"):
        raise ValueError("explicit separate reviewed profile required")
    if full_ab and (not resident or os.environ.get("CNLAW_HISTORY_FULL_AB") != "true"):
        raise ValueError("full A/B requires explicit reviewed resident history mode")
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
        tools=frontend.preparation_targets(True)
        if profile and os.getenv("CNLAW_HISTORY_NATIVE_COMMAND_PROFILE","false")=="true":
            tools.append("cnlaw-static-resident-native-command")
        run(['lake','--no-cache','build',*tools],label='history-resident-tools',threads=2)
        run(['lake','env',sys.executable,str(frontend.tools/'native_controls.py')],label='history-resident-controls',threads=1)
        require_unbuilt(authors, root=root)
    prepared = ready = time.monotonic()
    resident_receipt = None
    ab_receipt = None
    if resident:
        # The original roster is passed intact. Only the real source detector
        # chooses accelerated calls; the remaining targets use ordinary Lean.
        workers=frontend.resident_cpu_limit()
        def execute(args,env):
            transport=['STATIC_JOB='+env['STATIC_JOB']]
            if 'CNLAW_RESIDENT_LEAN' in env:transport.append('CNLAW_RESIDENT_LEAN='+env['CNLAW_RESIDENT_LEAN'])
            run(['env',*transport,*args],label='history-resident-actual',threads=workers)
        if full_ab:
            # Match actual worker capacity on both cold builds. Verify the
            # original protected source seal before/after each, without
            # changing the shared dependencies or ordinary compiler.
            files = frontend.manifest()
            ordinary_start = time.monotonic()
            if any((root / ".lake/build" / q).exists() or (root / ".lake/build" / q).is_symlink()
                   for m in authors for q in author_output_names(m)):
                raise ValueError("full A/B ordinary author output already built")
            run(["lake","--no-cache","build",*("+"+m+":olean" for m in authors)],
                label="history-full-ab-ordinary", threads=workers)
            ordinary_wall = time.monotonic() - ordinary_start
            stock_start = time.monotonic()
            build(authors, stock=True, label="history-full-ab-ordinary")
            ordinary = actual_author_outputs(authors, root=root)
            ordinary_stock = time.monotonic() - stock_start
            if files != frontend.manifest():
                raise ValueError("reviewed source drift after ordinary compile")
            with tempfile.TemporaryDirectory(prefix="history-full-ab-", dir=root/".lake") as td:
                preserve_author_outputs(authors, ordinary, Path(td), root=root)
                ready = time.monotonic()
                resident_receipt=frontend.cold_resident_build(paths,execute,approval="APPROVED_HISTORY_SHA",workers=workers,trim_header=True)
                compiled = time.monotonic()
                build(authors, stock=True, label="history-author-compilation")
                actual = actual_author_outputs(authors, root=root)
                require_ab_parity(ordinary, actual)
                if files != frontend.manifest() or resident_receipt["source"] != frontend.fingerprint(files):
                    raise ValueError("reviewed source drift during full A/B")
                if resident_receipt["ordinary_comparisons"] <= 0 or resident_receipt["resident"] <= 0:
                    raise ValueError("missing actual native diagnostic comparisons")
                ab_receipt = dict(ordinary_wall_seconds=ordinary_wall,
                    ordinary_stock_inventory_seconds=ordinary_stock,
                    resident_wall_seconds=compiled-ready,
                    workers=workers, compared_outputs=len(actual["artifacts"]),
                    compared_setups=len(actual["setups"]), artifact_sha=seal(actual["artifacts"]),
                    setup_sha=seal(actual["setups"]),
                    compared_lake_diagnostics=len(actual["diagnostics"]), lake_diagnostic_sha=seal(actual["diagnostics"]),
                    ordinary_actual_trace_sha=seal(ordinary["traces"]),
                    candidate_actual_trace_sha=seal(actual["traces"]),
                    ordinary_diagnostic_comparisons=resident_receipt["ordinary_comparisons"],
                    shared_source_seal=frontend.fingerprint(files))
        elif profile:
            resident_receipt=frontend.cold_resident_build(paths,execute,approval="APPROVED_HISTORY_SHA",
                workers=workers,trim_header=True,profile=True)
            if "profile" not in resident_receipt:
                raise ValueError("missing actual exclusive profile receipt")
        else:
            # The exact protected Linux resident history path has passed full-roster
            # artifact/setup/diagnostic A/B. The ordinary path remains unchanged.
            resident_receipt=frontend.cold_resident_build(paths,execute,approval="APPROVED_HISTORY_SHA",workers=workers,trim_header=True)
        if resident_receipt["requested"]!=len(authors) or resident_receipt["resident"]+resident_receipt["ordinary_fallback"]!=len(authors):
            raise ValueError("incomplete original author compile roster")
    else:
        build(authors, label="history-author-compilation", maximum_threads=2)
    if ab_receipt is None:
        compiled = time.monotonic()
        build(authors, stock=True, label="history-author-compilation")
    artifacts = project_rows(authors)
    receipt = {"authors": len(authors), "dependency_targets": dependencies,
               "source_roster_sha": seal({p: digest(root / p) for p in paths}),
               "artifact_sha": seal({name: digest(path) for name, path in artifacts.items()}),
               "artifact_count": len(artifacts), "preparation_seconds": prepared - start,
               "author_compile_wall_seconds": resident_receipt["total_seconds"] if profile else compiled - ready,
               }
    if resident_receipt is not None:
        receipt["resident"] = resident_receipt
    if ab_receipt is not None:
        receipt["full_ab"] = ab_receipt
    if profile:
        receipt["profile_diagnostic_seconds"]=resident_receipt["profile"]["profile_total_seconds"]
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
    profile_mode=os.getenv("CNLAW_HISTORY_PROFILE","false")
    native_profile=os.getenv("CNLAW_HISTORY_NATIVE_COMMAND_PROFILE","false")
    if native_profile not in ("true","false") or (native_profile=="true" and profile_mode!="true"):
        raise ValueError("native command profile requires separate reviewed profile mode")
    if profile_mode not in ("true","false"):
        raise ValueError("invalid reviewed profile qualification mode")
    if profile_mode=="true":
        if (os.getenv("CNLAW_HISTORY_RESIDENT")!="true" or
                os.getenv("CNLAW_HISTORY_FULL_AB","false")!="false" or
                os.getenv("CNLAW_HISTORY_SHARED_SEAL","false")!="false"):
            raise ValueError("separate reviewed resident profile required")
        from verification.history_frontend_profile import main as qualify_profile
        qualify_profile()
        return
    shared_mode=os.getenv("CNLAW_HISTORY_SHARED_SEAL","false")
    if shared_mode not in ("true","false"):
        raise ValueError("invalid reviewed shared history qualification mode")
    if shared_mode=="true":
        if os.getenv("CNLAW_HISTORY_RESIDENT")!="true" or os.getenv("CNLAW_HISTORY_FULL_AB","false")!="false":
            raise ValueError("shared scope requires distinct reviewed resident qualification")
        from verification.static_header.shared_qualification import main as qualify_shared
        qualify_shared()
        return
    subprocess.run([sys.executable, "scripts/verification/generate_constitution_historical_corpus.py"], cwd=ROOT, check=True)
    targets = build_targets(ROOT)
    resolve_packages()
    mode=os.getenv("CNLAW_HISTORY_RESIDENT","false")
    full_ab=os.getenv("CNLAW_HISTORY_FULL_AB","false")
    if full_ab not in ("true","false") or (full_ab=="true" and mode!="true"):
        raise ValueError("invalid reviewed full A/B history mode")
    if mode not in ("true","false"):
        raise ValueError("invalid reviewed history compiler mode")
    if full_ab=="true":
        measure_history_compilation(targets, root=ROOT, resident=True, full_ab=True)
    elif mode=="true":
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
