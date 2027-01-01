#!/usr/bin/env python3
"""Unified end-to-end verification script for lean-cn-law.

Runs:
1. Corpus SHA-256 checksum verification against `corpus/manifest.json`
2. Skeleton & results/ synchronization check (`build_skeleton.py --check`)
3. Balanced lexer scan for zero `sorry` / `admit` / custom `axiom` declarations
4. Build every enumerated source module with Lean 4.36.0
5. Use Lean's parser and compiled declaration metadata to inventory explicit public theorems;
   check their active audit commands and every SEMANTIC_FAULTS `lean_decl`
6. Executable audit run (`lake exe cnlaw-audit`)
7. Kernel axiom audit with complete per-declaration results and the standard axiom allowlist
8. Run standalone judgment replays in filename order
"""

from __future__ import annotations

import argparse
from collections.abc import Iterable, Iterator
from concurrent.futures import ThreadPoolExecutor
import contextlib
import json
import os
import pathlib
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

from lean_module_path import module_name_for_path, project_modules_from_sources, source_path_for_module
from verification.embedded_article_tests import (
    SEMANTICS_TEST_ROOT, discover_embedded_articles, read_embedded_article_tests,
)


def run_cmd(
    cmd: list[str],
    cwd: pathlib.Path = ROOT,
    *,
    input_text: str | None = None,
    display_output: bool = True,
    stream_build: str | None = None,
    env: dict[str, str] | None = None,
) -> str:
    # Leave the runner's live build output visible. The module list can exceed
    # the CI log line limit; print a compact description, not the entire argv.
    print(f"+ {stream_build or ' '.join(cmd)}", flush=True)
    started = time.monotonic()
    proc = subprocess.run(
        cmd,
        cwd=cwd,
        env=env,
        input=input_text,
        stdout=None if stream_build else subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    elapsed = time.monotonic() - started
    if proc.stdout is not None and (display_output or proc.returncode != 0):
        print(proc.stdout, end="" if proc.stdout.endswith("\n") else "\n")
    print(f"Verification command: {elapsed:.3f}s (exit {proc.returncode})", flush=True)
    if proc.returncode != 0:
        raise RuntimeError(f"Command failed with exit code {proc.returncode}: {stream_build or ' '.join(cmd)}")
    return proc.stdout or ""


def lean_cmd(inner: str) -> list[str]:
    if os.name == "nt":
        wsl_root = "/mnt/" + ROOT.drive[0].lower() + ROOT.as_posix()[2:]
        return [
            "wsl",
            "bash",
            "-lc",
            f'export PATH="$HOME/.elan/bin:$PATH"; cd "{wsl_root}" && {inner}',
        ]
    if os.environ.get("CNLAW_CI_LAKE"):
        # CI has selected the pinned toolchain and a private Lake launcher.
        # A login shell would replace the worker's PATH and bypass the lock.
        return ["bash", "-c", inner]
    return ["bash", "-lc", f'export PATH="$HOME/.elan/bin:$PATH"; {inner}']


def _embedded_reader(flags: list[str], shared: bool):
    if not shared:
        return lean_cmd(shlex.join(["lake", "env", "lean", *flags])), {}
    from verification.run_registered_audits import resolve_lean_environment

    # Preserve the worker's reader/writer exclusion for each independent
    # process. Never keep a reader lock across the prerequisite build.
    prefix = []
    if os.environ.get("CNLAW_CI_LAKE"):
        launcher = shutil.which("lake")
        if not launcher or not pathlib.Path(launcher).is_absolute() or (
                pathlib.Path(launcher).read_bytes() != pathlib.Path(__file__).with_name("ci_lake.sh").read_bytes()):
            return _embedded_reader(flags, False)
        prefix = ["flock", "-s", launcher + ".lock"]
    started = time.monotonic()
    binary, env = resolve_lean_environment(
        ROOT, dict(os.environ), launcher=lambda argv: lean_cmd(shlex.join(argv)))
    print(f"Embedded Lake environment {shlex.join(flags)}: {time.monotonic() - started:.3f}s", flush=True)
    return [*prefix, binary, *flags], {"env": env}


def run_embedded_articles(articles: Iterable[str], *, shared: bool = False) -> None:
    """Build the union of actual suite imports once, then check each suite separately.

    The same extracted stdin goes to Lean's native dependency scanner and the
    eventual test invocation. Spool it instead of retaining every suite in memory.
    A failed or empty dependency scan aborts before any test is run.
    """
    lean_root = (pathlib.PurePosixPath("/mnt/" + ROOT.drive[0].lower() + ROOT.as_posix()[2:])
                 if os.name == "nt" else None)
    prerequisites: dict[str, None] = {}
    with tempfile.TemporaryDirectory(prefix="cnlaw-embedded-tests-") as directory:
        staged: list[tuple[pathlib.Path, pathlib.Path]] = []
        articles = list(articles)
        if not articles:
            return
        shared = shared and len(articles) > 1 and sys.platform == "linux"
        scan, scan_options = _embedded_reader(["--src-deps", "--stdin"], shared)
        for index, article in enumerate(articles):
            embedded = ROOT / SEMANTICS_TEST_ROOT / article
            source = read_embedded_article_tests(embedded)
            dependencies = run_cmd(scan, input_text=source, display_output=False, **scan_options)
            targets = project_modules_from_sources(ROOT, dependencies, lean_root=lean_root)
            if not targets:
                raise RuntimeError(f"No repository imports found in {embedded.relative_to(ROOT)}")
            for target in targets:
                if not (ROOT / source_path_for_module(target)).is_file():
                    raise RuntimeError(f"Missing repository import {target} in {embedded.relative_to(ROOT)}")
                prerequisites[target] = None
            payload = pathlib.Path(directory) / f"{index}.lean"
            payload.write_bytes(source.encode("utf-8"))
            staged.append((embedded.relative_to(ROOT), payload))
        _build_batched_targets(list(prerequisites))
        check, check_options = _embedded_reader(["--stdin"], shared)
        for embedded, payload in staged:
            print(f"Embedded article tests: {embedded}", flush=True)
            run_cmd(check, input_text=payload.read_bytes().decode("utf-8"), **check_options)


def run_embedded_article(article: str) -> None:
    run_embedded_articles([article])


POSIX_ARG_STRLEN_BUDGET = 98304  # Safe byte budget below Linux MAX_ARG_STRLEN (131072).


def _build_batched_targets(targets: list[str], *, stream: bool = False) -> None:
    """Build explicit Lean targets within OS command-line / single-argv limits."""
    if not targets:
        return
    if os.name == "nt":
        limit = 32767  # UTF-16 code units, including the terminating NUL.
        prefix = subprocess.list2cmdline(lean_cmd("lake build"))
        base = len(prefix.encode("utf-16-le", errors="surrogatepass")) // 2 + 1
        label = "Windows command-line limit"
        unit = "UTF-16 units"
    else:
        limit = POSIX_ARG_STRLEN_BUDGET
        prefix = lean_cmd("lake build")[-1]
        base = len(prefix.encode("utf-8")) + 1
        label = "POSIX single-argument limit"
        unit = "UTF-8 bytes"

    def build(batch: list[str]) -> None:
        cmd = lean_cmd("lake build " + " ".join(batch))
        if stream and os.name != "nt":
            audit = batch[0] == "cnlaw-audit"
            prefix = "cnlaw-audit and " if audit else ""
            run_cmd(cmd, stream_build=f"lake build {prefix}{len(batch) - int(audit)} explicit modules")
        else:
            run_cmd(cmd)

    used = base
    batch: list[str] = []
    # Each target is safe ASCII module/target name, adding one space + len.
    for target in targets:
        cost = 1 + len(target.encode("utf-8")) if os.name != "nt" else 1 + len(target)
        if base + cost > limit:
            raise RuntimeError(
                f"Lean build target {target[:80]!r} exceeds {label} "
                f"({base + cost} {unit}, limit {limit})."
            )
        if batch and used + cost > limit:
            build(batch)
            batch = []
            used = base
        batch.append(target)
        used += cost
    if batch:
        build(batch)


def build_project_modules(modules: list[str]) -> None:
    """Build all explicit targets within Windows and Linux execve argv limits."""
    _build_batched_targets(["cnlaw-audit", *modules], stream=True)


def lean_file_path(path: pathlib.PurePath, *, platform: str | None = None) -> str:
    """Translate host paths for the existing Windows-to-WSL Lean runner."""
    if (os.name if platform is None else platform) != "nt":
        return str(path)
    windows_path = pathlib.PureWindowsPath(path)
    if not re.fullmatch(r"[A-Za-z]:", windows_path.drive) or not windows_path.is_absolute():
        raise RuntimeError(f"Unsupported path for WSL Lean runner: {path}")
    return "/mnt/" + windows_path.drive[0].lower() + windows_path.as_posix()[2:]


def strip_lean_comments_and_strings(text: str) -> str:
    """Retain the purity scanner's handling of escaped string newlines."""
    from sync_registry import strip_lean_comments_and_strings as strip

    return strip(text, preserve_escaped_newlines=False)


def verify_corpus_checksums(manifest: dict | None = None) -> None:
    from corpus_checksums import read_verified_corpus, registered_archived_texts

    from corpus_manifest import load_corpus_manifest
    if manifest is None:
        manifest = load_corpus_manifest(ROOT)
    corpora = manifest.get("corpora", [])
    texts = corpora + manifest.get("historical_editions", []) + registered_archived_texts(manifest)
    verified_directories = {}
    for entry in texts:
        try:
            verified = read_verified_corpus(ROOT, entry)
            if entry.get("format") == "per_article_dir":
                verified_directories[entry["id"]] = verified
        except ValueError as error:
            raise RuntimeError(str(error)) from error
    print(f"Verified SHA-256 checksums for {len(texts)} current and historical corpus entries.")
    from corpus_sources import verify_official_corpus
    from civil_sources import verify_civil_corpus

    pinned = verify_official_corpus(ROOT, manifest, verified_directories=verified_directories)
    print(f"Verified independent body pins and edition metadata for {pinned} registered official sources.")
    verify_civil_corpus(ROOT, corpora)
    if (ROOT / "scripts/onboard_national_source.py").is_file():
        from onboard_national_source import verify_corpus_national_tree

        try:
            nat_shards = verify_corpus_national_tree(ROOT)
        except ValueError as error:
            raise RuntimeError(str(error)) from error
        if nat_shards:
            print(f"Verified SHA-256 checksums and skeleton parity for {nat_shards} corpus/national shard(s).")


def project_lean_modules() -> list[str]:
    """Enumerate source modules independently of the root library's imports."""
    paths = sorted((ROOT / "CnLaw").rglob("*.lean")) + [ROOT / "CnLaw.lean", ROOT / "Main.lean"]
    from sync_registry import is_advisory_norm_module, is_semantics_test

    modules = []
    for path in paths:
        if (path == ROOT / "CnLaw" / "AxiomAudit.lean" or is_advisory_norm_module(path)
                or is_semantics_test(path, ROOT)):
            continue
        try:
            modules.append(module_name_for_path(path.relative_to(ROOT)))
        except ValueError as error:
            raise RuntimeError(str(error)) from error
    return modules


def run_native_inventory_query(command: str, modules: list[str] | None = None) -> object:
    """Run the pinned Lean parser/metadata helper and require machine-readable output."""
    # Only compile the inventory helper itself, which depends on Lean alone.
    # Lake checks the target for this checkout before every use. The same
    # source parser and compiled-environment audit still run on every module.
    native = ""
    if modules and sys.platform == "linux" and os.environ.get("CNLAW_NATIVE_INVENTORY") == "1":
        library = run_cmd(lean_cmd("lake -q query +CnLawNormVerify.Inventory:dynlib"),
                          display_output=False).strip()
        if not library or "\n" in library or not library.endswith(".so"):
            raise RuntimeError("Lake did not return an inventory shared library")
        native = f" --load-dynlib={shlex.quote(library)}"
    else:
        run_cmd(lean_cmd("lake build CnLawNormVerify.Inventory"), display_output=False)
    helper = "import CnLawNormVerify.Inventory\n"
    imports = "\n".join(f"import {module}" for module in modules or [])
    source = imports + "\n" + helper + "\nopen Lean Elab Command\n" + command + "\n"
    output = run_cmd(
        # This machine-readable inventory also imports deprecated compatibility
        # modules deliberately. Ordinary compilation and changed-file conformance
        # still report their use; silence only this built-in warning for JSON.
        lean_cmd(f"lake env lean -j4{native} -Dlinter.deprecated.module=false --stdin"),
        input_text=source, display_output=False,
    )
    try:
        return json.loads(output)
    except json.JSONDecodeError as error:
        raise RuntimeError("Native Lean inventory returned malformed JSON.") from error


def read_active_audit_declarations(audit_path: pathlib.Path) -> set[str]:
    path_literal = json.dumps(lean_file_path(audit_path), ensure_ascii=False)
    result = run_native_inventory_query(
        "run_cmd do\n"
        f"  let names ← liftIO <| CnLawAudit.parseAudit (← Lean.getEnv) {path_literal}\n"
        "  liftIO <| IO.println <| Lean.Json.compress <| Lean.toJson (names.map Lean.Name.toString)"
    )
    if not isinstance(result, list) or any(not isinstance(name, str) or not name for name in result):
        raise RuntimeError("Native Lean audit parser returned invalid declaration names.")
    return set(result)


@contextlib.contextmanager
def inventory_request_file(payload: object) -> Iterator[str]:
    """Write a JSON request payload to a temp file and yield its Lean string literal path."""
    with tempfile.TemporaryDirectory(prefix="cnlaw-inventory-req-") as tmp:
        req_path = pathlib.Path(tmp) / "request.json"
        req_path.write_text(json.dumps(payload, ensure_ascii=False), encoding="utf-8", newline="\n")
        yield json.dumps(lean_file_path(req_path), ensure_ascii=False)


def collect_native_theorems(
    modules: list[str], replays: list[pathlib.Path] | None = None,
) -> tuple[list[str], dict[str, set[str]], set[str]]:
    payload = {
        "root": lean_file_path(ROOT),
        "modules": modules,
        "audit": lean_file_path(ROOT / "CnLaw" / "AxiomAudit.lean"),
        "replays": [lean_file_path(p) for p in (replays or [])],
    }
    with inventory_request_file(payload) as req_literal:
        result = run_native_inventory_query(
            f"run_cmd CnLawAudit.collectInventoryFile {req_literal}",
            modules,
        )
    if not isinstance(result, dict) or not isinstance(result.get("theorems"), list):
        raise RuntimeError("Native Lean inventory returned invalid theorem records.")
    by_file: dict[str, set[str]] = {source_path_for_module(module).as_posix(): set() for module in modules}
    public: set[str] = set()
    module_set = set(modules)
    for record in result["theorems"]:
        if (
            not isinstance(record, dict)
            or not isinstance(record.get("name"), str)
            or not record["name"]
            or not isinstance(record.get("module"), str)
            or record["module"] not in module_set
        ):
            raise RuntimeError(f"Invalid native theorem record: {record!r}")
        name = record["name"]
        if name in public:
            raise RuntimeError(f"Duplicate native theorem record: {name}")
        public.add(name)
        by_file[source_path_for_module(record["module"]).as_posix()].add(name)
    audited = result.get("audited")
    if not isinstance(audited, list) or any(not isinstance(name, str) or not name for name in audited):
        raise RuntimeError("Native Lean inventory returned invalid audit declarations.")
    if not public:
        raise RuntimeError("Native Lean inventory found no public theorems.")
    print(f"Verified native inventory: {len(public)} explicit public theorems in {len(modules)} source modules.")
    return sorted(public), by_file, set(audited)


# Fixed-tree classification and live execution must select the same replay.
PROPERTY_REPLAY_PATHS = (
    "tests/judgments/PropertyOvercharge.lean",
    "Tests/Judgments/PropertyOvercharge.lean",
)


def judgment_replays() -> list[pathlib.Path]:
    directory = ROOT / "scripts" / "judgments"
    # Path equality need not match the volume's case sensitivity.
    property_files = [ROOT / rel for rel in PROPERTY_REPLAY_PATHS if (ROOT / rel).is_file()]
    if len(property_files) > 1:
        current, legacy = property_files
        if not current.samefile(legacy):
            raise RuntimeError("Duplicate PropertyOvercharge.lean replay paths")
        # A sibling fixture can determine the spelling of tests/ on disk.
        # The replay directory itself distinguishes Judgments from judgments.
        property_files = [
            path for path in property_files if path.parent.name in os.listdir(path.parent.parent)
        ]
        if len(property_files) != 1:
            raise RuntimeError("Ambiguous PropertyOvercharge.lean replay paths")
    candidates = [*directory.glob("*.lean"), *property_files]
    return sorted((p for p in candidates if p.is_file()), key=lambda p: p.name)


def verify_constitution_history() -> None:
    from verification.constitution_history_audit import render_repository

    run_cmd([sys.executable, "scripts/verification/generate_constitution_historical_corpus.py"])
    # The driver imports the real, separately compiled article modules.
    # Use a repository-relative path also accessible to the WSL toolchain.
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake", prefix="history-") as tmp:
        driver = pathlib.Path(tmp) / "History.lean"
        driver.write_bytes(render_repository().encode("utf-8"))
        relative = driver.relative_to(ROOT).as_posix()
        run_cmd(lean_cmd(f"lake env lean --run {shlex.quote(relative)}"))


def run_judgment_replays(replays: list[pathlib.Path]) -> None:
    for path in replays:
        relative = path.relative_to(ROOT).as_posix()
        try:
            run_cmd(lean_cmd(f"lake env lean --run {shlex.quote(relative)}"), cwd=ROOT)
        except RuntimeError as error:
            raise RuntimeError(f"Judgment replay failed: {relative}") from error


def stable_data_programs() -> list[pathlib.Path]:
    """Exact standalone producers requiring both purity and native declaration checks."""
    from verification.norm_verify_scope import STABLE_DATA_EXPORTS

    return [ROOT / producer for producer in STABLE_DATA_EXPORTS]


def run_stable_data_checks() -> None:
    """Check the real generated bytes without overwriting the tracked artifact."""
    from verification.norm_verify_scope import STABLE_DATA_EXPORTS

    for producer, artifact in STABLE_DATA_EXPORTS.items():
        for relative in (producer, artifact):
            if not (ROOT / relative).is_file():
                raise RuntimeError(f"Missing stable data verification source: {relative}")
        run_cmd(lean_cmd(
            f"lake env lean --run {shlex.quote(producer)} --check {shlex.quote(artifact)}"
        ), cwd=ROOT)


def normverify_lean_files(root: pathlib.Path = ROOT) -> list[pathlib.Path]:
    """Enumerate CnLawNormVerify and generated advisory NormVerify Lean files."""
    from sync_registry import is_advisory_norm_module

    files: list[pathlib.Path] = []
    if (root / "CnLawNormVerify.lean").is_file():
        files.append(root / "CnLawNormVerify.lean")
    if (root / "CnLawNormVerify").is_dir():
        files.extend(sorted((root / "CnLawNormVerify").rglob("*.lean")))
    if (root / "CnLaw").is_dir():
        files.extend(p for p in sorted((root / "CnLaw").rglob("*.lean")) if is_advisory_norm_module(p))
    return files


def check_no_sorry_or_custom_axiom(replays: list[pathlib.Path] | None = None) -> None:
    normverify_extra = sorted((ROOT / "CnLawNormVerify").rglob("*.lean")) if (ROOT / "CnLawNormVerify").is_dir() else []
    if (ROOT / "CnLawNormVerify.lean").is_file():
        normverify_extra.append(ROOT / "CnLawNormVerify.lean")
    lean_files = sorted((ROOT / "CnLaw").rglob("*.lean")) + [ROOT / "CnLaw.lean", ROOT / "Main.lean"] + normverify_extra
    lean_files.extend(replays or [])
    bad_hits: list[str] = []
    sorry_pat = re.compile(r"\b(sorry|sorryAx|admit|native_decide)\b")
    axiom_pat = re.compile(r"(?:^|\s)(?:(?:private|protected|noncomputable|@\[[^\]]*\])\s+)*axiom\s+")

    for f in lean_files:
        raw = f.read_text(encoding="utf-8")
        # Comment and string removal never concatenates identifier parts.
        if not any(word in raw for word in ("sorry", "admit", "native_decide", "axiom")):
            continue
        cleaned = strip_lean_comments_and_strings(raw)
        if sorry_pat.search(cleaned):
            bad_hits.append(f"{f.relative_to(ROOT)}: contains sorry/sorryAx/admit/native_decide")
        if "axiom" in cleaned and axiom_pat.search(cleaned):
            bad_hits.append(f"{f.relative_to(ROOT)}: contains custom axiom declaration")

    if bad_hits:
        raise RuntimeError("Forbidden proof placeholders found:\n  " + "\n  ".join(bad_hits))
    print(
        f"Verified {len(lean_files)} Lean files: 0 sorry/sorryAx/admit, "
        "0 custom axiom declarations."
    )


def verify_scanner_matches_native_inventory(
    public_theorems: list[str],
    root: pathlib.Path = ROOT,
) -> None:
    """Fail closed if the fast Python theorem scanner in sync_registry diverges from Lean's native inventory."""
    import sync_registry

    scanned = set(sync_registry.discover_public_theorems(root))
    native = set(public_theorems)
    if scanned != native:
        missing = sorted(native - scanned)[:20]
        extra = sorted(scanned - native)[:20]
        raise RuntimeError(
            "sync_registry.discover_public_theorems diverged from Lean's native theorem inventory "
            f"(missing={missing!r}, extra={extra!r})"
        )


def render_live_audit_source(
    modules: list[str],
    public_theorems: list[str],
    file_to_theorems: dict[str, set[str]],
) -> str:
    """Build a self-contained Lean audit script covering every live explicit public theorem."""
    import_mods = [
        mod for mod in modules
        if file_to_theorems.get(source_path_for_module(mod).as_posix())
    ]
    if not import_mods:
        import_mods = [mod for mod in modules if mod != "Main"]
    lines = [f"import {mod}" for mod in sorted(import_mods)]
    lines.append("")
    for decl in sorted(public_theorems):
        lines.append(f"#print axioms {decl}")
    return "\n".join(lines) + "\n"


def verify_axiom_audit_and_fault_decls(
    public_theorems: list[str],
    file_to_theorems: dict[str, set[str]],
    audited: set[str] | None = None,
    *,
    require_manifest_coverage: bool = True,
) -> set[str]:
    if audited is None:
        audited = read_active_audit_declarations(ROOT / "CnLaw" / "AxiomAudit.lean")

    missing_audit = [thm for thm in public_theorems if thm not in audited]
    if missing_audit and require_manifest_coverage:
        raise RuntimeError(
            "Public theorems missing from CnLaw/AxiomAudit.lean:\n  " + "\n  ".join(missing_audit)
        )

    from build_skeleton import SEMANTIC_FAULTS  # noqa: E402

    missing_fault_decls = []
    for f in SEMANTIC_FAULTS:
        decl = f["lean_decl"]
        lfile = f["lean_file"]
        if lfile not in file_to_theorems or decl not in file_to_theorems[lfile]:
            missing_fault_decls.append(f"{decl} (expected in {lfile})")
    if missing_fault_decls:
        raise RuntimeError(
            "SEMANTIC_FAULTS declarations missing from declared Lean files:\n  "
            + "\n  ".join(missing_fault_decls)
        )
    if missing_audit:
        print(
            f"Note: CnLaw/AxiomAudit.lean has {len(audited)} manifest entries vs {len(public_theorems)} "
            f"live public theorems ({len(missing_audit)} pending post-merge --sync-audit refresh); "
            f"all {len(public_theorems)} live theorems will be kernel-audited directly."
        )
    else:
        print(
            f"Verified AxiomAudit.lean coverage ({len(public_theorems)} public theorems) "
            f"and {len(SEMANTIC_FAULTS)} SEMANTIC_FAULTS declarations."
        )
    return audited


def verify_axiom_output_allowlist(audit_out: str, expected_decls: set[str]) -> None:
    """Require a complete Lean audit record for every active ``#print axioms``.

    Lean emits either a possibly wrapped axiom list or an explicit axiom-free
    record. Parse the entire output so an empty, truncated or changed output
    format cannot silently pass the allowlist check.
    """
    if not expected_decls:
        raise RuntimeError("Axiom audit has no expected declarations.")

    allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
    # Match the surrounding record once and look up the exact canonical
    # name in the inventory. Apostrophes are legal even at the end of a
    # declaration name. Keep the inventory-driven parser for unusual
    # quoted identifiers containing a possible record separator or newline.
    names_pattern = r"[^\n]+?"
    if any("\n" in name or re.search(r"'[ \t]+", name) for name in expected_decls):
        names_pattern = "|".join(re.escape(name) for name in sorted(expected_decls, key=len, reverse=True))
    record_re = re.compile(
        rf"'(?P<decl>{names_pattern})'[ \t]+(?:"
        r"does not depend on any axioms|"
        r"depends on axioms:\s*\[(?P<axioms>[^\[\]]*)\])(?=\s|$)"
    )
    seen: set[str] = set()
    pos = 0
    while pos < len(audit_out):
        if audit_out[pos].isspace():
            pos += 1
            continue
        match = record_re.match(audit_out, pos)
        if match is None:
            unknown = re.match(r"'([^'\n]+)'[ \t]+(?:depends on axioms:|does not depend on any axioms)", audit_out[pos:])
            if unknown and unknown.group(1) not in expected_decls:
                raise RuntimeError(f"Unexpected declaration in axiom audit output: {unknown.group(1)}")
            excerpt = audit_out[pos:pos + 160]
            raise RuntimeError(f"Malformed or unexpected axiom audit output: {excerpt!r}")

        decl = match.group("decl")
        if decl not in expected_decls:
            raise RuntimeError(f"Unexpected declaration in axiom audit output: {decl}")
        if decl in seen:
            raise RuntimeError(f"Duplicate declaration in axiom audit output: {decl}")
        seen.add(decl)

        axioms = match.group("axioms")
        items = [x.strip() for x in axioms.split(",")] if axioms and axioms.strip() else []
        if any(not item for item in items):
            raise RuntimeError(f"Malformed axiom list for {decl}: {axioms!r}")
        disallowed = [x for x in items if x not in allowed_axioms]
        if disallowed:
            raise RuntimeError(f"Disallowed axioms detected for {decl}: {disallowed}")
        pos = match.end()

    missing = expected_decls - seen
    if missing:
        raise RuntimeError("Declarations missing from axiom audit output:\n  " + "\n  ".join(sorted(missing)))


def build_explicit_targets(targets: list[str]) -> None:
    """Build explicit Lean module targets within Windows and Linux execve argv limits."""
    _build_batched_targets(targets)


def verify_normverify_axiom_audit(root: pathlib.Path = ROOT) -> None:
    """Kernel-audit all public theorems in CnLawNormVerify and CnLaw/Generated/**/NormVerify.lean (#2034)."""
    import sync_registry

    files = normverify_lean_files(root)
    if not files:
        return
    modules: list[str] = []
    root_main_modules: set[str] = set()
    scanned_theorems: set[str] = set()
    root_main_pat = re.compile(r"(?m)^def\s+main\b")
    for path in files:
        parts = path.relative_to(root).with_suffix("").parts
        if any(not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", part) for part in parts):
            raise RuntimeError(f"Unsupported NormVerify Lean module path: {path.relative_to(root)}")
        mod = ".".join(parts)
        modules.append(mod)
        raw = path.read_text(encoding="utf-8")
        scanned_theorems.update(sync_registry.scan_public_theorems_in_source(raw))
        if root_main_pat.search(strip_lean_comments_and_strings(raw)):
            root_main_modules.add(mod)

    if root.resolve() == ROOT.resolve():
        from verification.norm_verify_generation import build_temporary, load_registrations
        build_temporary(load_registrations(), modules)
    else:
        build_explicit_targets(modules)

    primary_batch: list[str] = []
    isolated_batches: list[list[str]] = []
    seen_root_main = False
    for mod in modules:
        if mod in root_main_modules:
            if not seen_root_main:
                seen_root_main = True
                primary_batch.append(mod)
            else:
                isolated_batches.append([mod])
        else:
            primary_batch.append(mod)

    inventory_batches = ([primary_batch] if primary_batch else []) + isolated_batches
    file_to_theorems: dict[str, set[str]] = {source_path_for_module(mod).as_posix(): set() for mod in modules}
    public_theorems: set[str] = set()
    for batch in inventory_batches:
        batch_set = set(batch)
        with inventory_request_file(batch) as batch_literal:
            query = (
                "run_cmd do\n"
                "  let env ← Lean.getEnv\n"
                f"  let targets ← liftIO <| CnLawAudit.readModuleNamesFile {batch_literal}\n"
                "  for mod in targets do\n"
                "    unless env.header.moduleNames.contains mod do\n"
                "      Lean.throwError \"NormVerify module was not imported: {mod}\"\n"
                "  let mut entries : Array Lean.Json := #[]\n"
                "  for (name, ci) in env.constants.toList do\n"
                "    if let some idx := env.getModuleIdxFor? name then\n"
                "      let mod := env.header.moduleNames[idx.toNat]!\n"
                "      if targets.contains mod then\n"
                "        if (match ci with | .axiomInfo _ => true | _ => false) then\n"
                "          Lean.throwError \"Custom axiom forbidden in NormVerify module {mod}: {name}\"\n"
                "        if ci.isTheorem && !Lean.isPrivateName name && !env.isProjectionFn name then\n"
                "          if (← Lean.findDeclarationRangesCore? name).isSome then\n"
                "            entries := entries.push <| Lean.Json.mkObj [\n"
                "              (\"name\", Lean.toJson name.toString),\n"
                "              (\"module\", Lean.toJson mod.toString)]\n"
                "  liftIO <| IO.println <| Lean.Json.compress <| Lean.Json.mkObj [(\"theorems\", Lean.toJson entries)]"
            )
            result = run_native_inventory_query(query, batch)
        if not isinstance(result, dict) or not isinstance(result.get("theorems"), list):
            raise RuntimeError("Native Lean inventory returned invalid NormVerify theorem records.")
        for record in result["theorems"]:
            if (
                not isinstance(record, dict)
                or not isinstance(record.get("name"), str)
                or not record["name"]
                or record.get("module") not in batch_set
            ):
                raise RuntimeError(f"Invalid native NormVerify theorem record: {record!r}")
            name = record["name"]
            if name in public_theorems:
                raise RuntimeError(f"Duplicate native NormVerify theorem record: {name}")
            public_theorems.add(name)
            file_to_theorems[source_path_for_module(record["module"]).as_posix()].add(name)

    native_set = set(public_theorems)
    if scanned_theorems != native_set:
        missing = sorted(native_set - scanned_theorems)[:20]
        extra = sorted(scanned_theorems - native_set)[:20]
        raise RuntimeError(
            "Python theorem scanner diverged from Lean native inventory on NormVerify modules "
            f"(missing={missing!r}, extra={extra!r})"
        )
    if not native_set:
        raise RuntimeError("NormVerify axiom audit found no public theorems.")

    # Keep modules with independent root-level main declarations separate
    # through both inventory collection and the final #print axioms queries.
    for batch in inventory_batches:
        batch_names = {name for mod in batch
                       for name in file_to_theorems[source_path_for_module(mod).as_posix()]}
        if not batch_names:
            continue
        norm_audit_source = render_live_audit_source(batch, sorted(batch_names), file_to_theorems)
        norm_audit_out = run_cmd(
            lean_cmd("lake env lean --stdin"),
            input_text=norm_audit_source,
            display_output=False,
        )
        if "sorryAx" in norm_audit_out:
            raise RuntimeError("NormVerify axiom audit detected sorryAx!")
        if "error:" in norm_audit_out:
            raise RuntimeError("NormVerify axiom audit reported errors!")
        verify_axiom_output_allowlist(norm_audit_out, batch_names)
    print(
        f"Verified kernel axiom allowlist {{propext, Classical.choice, Quot.sound}} "
        f"for all {len(native_set)} NormVerify public theorems across {len(modules)} modules."
    )


def verify_generated_examples() -> None:
    """Compile independent examples against the already built project."""
    from test_article_order import lean_article_order_checks
    from tax_schedules import comprehensive_schedule_check
    from norm_batch import CorpusIndex, compile_lines, render_lean
    from retirement_appendices import CORPUS_ID, lean_appendix_checks

    run_cmd(lean_cmd("lake env lean --stdin"), input_text=lean_article_order_checks())
    index = CorpusIndex()
    for fixture, expected in (("norm_candidates.jsonl", [1, 2]), ("norm_excerpt.jsonl", [1])):
        with (ROOT / "scripts/tests/fixtures" / fixture).open("rb") as candidates:
            batch = compile_lines(candidates, index)
        if [record["line"] for record in batch["accepted"]] != expected:
            raise RuntimeError(f"Unexpected accepted records in the norm compiler fixture {fixture}")
        run_cmd(lean_cmd("lake env lean --stdin"), input_text=render_lean(batch, index))
    corpus = (ROOT / "corpus" / "income_tax_law.md").read_text(encoding="utf-8")
    run_cmd(lean_cmd("lake env lean --stdin"), input_text=comprehensive_schedule_check(corpus))
    print("Verified both income-tax schedules and the Lean comprehensive-income formula.")
    retirement = (ROOT / "corpus" / f"{CORPUS_ID}.md").read_text(encoding="utf-8")
    run_cmd(lean_cmd("lake env lean --stdin"), input_text=lean_appendix_checks(retirement))
    print("Verified all four retirement appendices against the Lean retirement formulas.")


def verify_live_skeleton_proofs() -> None:
    """Verify freshly merged SkeletonProofs in Lean when sharded corpus PRs leave global SkeletonProofs.lean at base."""
    import build_skeleton

    built = build_skeleton.build_all_outputs(ROOT)
    skel_path = ROOT / "CnLaw" / "Generated" / "SkeletonProofs.lean"
    expected = build_skeleton._normalize_output_text(built["outputs"][skel_path])
    current = skel_path.read_text(encoding="utf-8").replace("\r\n", "\n") if skel_path.is_file() else ""
    if current == expected:
        return
    print("Global SkeletonProofs.lean differs from live merged manifest; verifying fresh SkeletonProofs in Lean kernel...")
    run_cmd(lean_cmd("lake env lean --stdin"), input_text=expected, display_output=False)
    print("Verified live merged SkeletonProofs in Lean 4 kernel.")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Unified end-to-end verification suite for lean-cn-law.")
    parser.add_argument(
        "--strict-audit-manifest",
        action="store_true",
        help="Require CnLaw/AxiomAudit.lean on disk to match the auto-generated full manifest byte-for-byte.",
    )
    parser.add_argument(
        "--external-regressions",
        action="store_true",
        help="CI only: scripts/tests run on separate required regression workers.",
    )
    parser.add_argument("--static-batch", metavar="APPROVED_SHA256",
                        help="After all regular gates, compare trusted static sources with formal declarations.")
    args = parser.parse_args(argv)

    import sync_registry

    from corpus_checksums import verify_corpus_inventory

    from corpus_manifest import load_corpus_manifest

    manifest = load_corpus_manifest(ROOT)
    verify_corpus_inventory(ROOT, manifest)
    verify_corpus_checksums(manifest)
    from income_tax_tables import verify_income_tax_tables

    verify_income_tax_tables(ROOT)
    if not args.external_regressions:
        run_cmd([sys.executable, "-m", "unittest", "discover", "-s", "scripts/tests"])
    else:
        print("scripts/tests delegated to required isolated CI regression workers.")
    if args.strict_audit_manifest:
        run_cmd([sys.executable, "scripts/build_skeleton.py", "--check"])
    else:
        run_cmd([sys.executable, "scripts/build_skeleton.py", "--check-topic"])
    run_cmd([sys.executable, "scripts/sync_contributors.py", "--check"])
    run_cmd([sys.executable, "-m", "unittest", "discover", "-s", "scripts", "-p", "test_*.py"])
    from draft_replay import render as render_draft, replay as replay_draft

    for directory, fixture in (("draft_labor", "draft-labor"), ("draft_schedule", "draft-schedule")):
        evidence = ROOT / "results" / directory
        replay_path = ROOT / "tests" / "fixtures" / fixture / "Replay.lean"
        source, names = render_draft(json.loads((evidence / "result.json").read_bytes()))
        if not names or source.encode() != replay_path.read_bytes():
            raise RuntimeError(f"Missing or stale draft replay in tests/fixtures/{fixture}/Replay.lean")
        replay_draft(source, names)
        print(f"Verified {len(names)} draft arithmetic claims in {directory}.")
    replays = judgment_replays()
    standalone = replays + stable_data_programs()
    check_no_sorry_or_custom_axiom(standalone)
    modules = project_lean_modules()
    build_project_modules(modules)
    # Independent registered National source shards are checked only after
    # the actual author compilation. This never claims partial authors cover
    # a whole article, and does not repeat Constitution history generation.
    source_shards=[sys.executable,"scripts/verification/generate_national_corpus_shards.py"]
    review_inventory=os.environ.get("CNLAW_REVIEW_INVENTORY")
    if review_inventory:
        # Only the optional common review reader. Author and independent
        # archive targets were already built above by the ordinary Core gate.
        run_cmd(lean_cmd("lake build CnLawNormVerify.ReviewCompetitionSelection"))
        source_shards.extend(["--review-inventory",review_inventory])
    run_cmd(source_shards)
    verify_constitution_history()
    run_stable_data_checks()
    run_cmd(lean_cmd("lake build CnLawNormVerify.SyntaxStructure"))
    run_embedded_articles(
        (article.relative_to(ROOT / SEMANTICS_TEST_ROOT).as_posix()
         for article in discover_embedded_articles(ROOT)),
        shared=args.external_regressions and "CNLAW_CI_LAKE" in os.environ,
    )
    run_cmd([sys.executable, "scripts/verification/run_registered_audits.py"])
    run_cmd([sys.executable, "scripts/verification/run_registered_audits.py", "--tag", "source-concordance"])
    run_cmd(lean_cmd("lake build CnLaw.Kernel.Interpretation.Authority.CitedSelection "
                     "CnLaw.Kernel.Normative.ConductScope "
                     "CnLaw.Semantics.Constitutional.Legislation.Promulgation"))
    verify_live_skeleton_proofs()
    # Keep local verification sequential. The CI examples use stdin, no
    # output modules, and none depend on the inventory helper's Lake target.
    if args.external_regressions:
        with ThreadPoolExecutor(max_workers=1) as pool:
            examples = pool.submit(verify_generated_examples)
            inventory = collect_native_theorems(modules, standalone)
            examples.result()
    else:
        inventory = collect_native_theorems(modules, standalone)
        verify_generated_examples()
    public_theorems, file_to_theorems, audited_decls = inventory
    verify_scanner_matches_native_inventory(public_theorems, ROOT)
    verify_axiom_audit_and_fault_decls(
        public_theorems,
        file_to_theorems,
        audited_decls,
        require_manifest_coverage=args.strict_audit_manifest,
    )
    run_cmd(lean_cmd("lake exe cnlaw-audit"))
    if args.strict_audit_manifest:
        expected_manifest = sync_registry.render_axiom_audit(ROOT)
        actual_manifest = (ROOT / "CnLaw" / "AxiomAudit.lean").read_text(encoding="utf-8").replace("\r\n", "\n")
        if actual_manifest != expected_manifest:
            raise RuntimeError(
                "CnLaw/AxiomAudit.lean is out of sync with auto-generated manifest; "
                "run `python scripts/sync_registry.py --sync-audit`."
            )
        audit_out = run_cmd(lean_cmd("lake env lean CnLaw/AxiomAudit.lean"), display_output=False)
        expected_set = audited_decls
    else:
        live_audit_source = render_live_audit_source(modules, public_theorems, file_to_theorems)
        audit_out = run_cmd(
            lean_cmd("lake env lean --stdin"),
            input_text=live_audit_source,
            display_output=False,
        )
        expected_set = set(public_theorems)
    if "sorryAx" in audit_out:
        raise RuntimeError("Axiom audit detected sorryAx!")
    if "error:" in audit_out:
        raise RuntimeError("Axiom audit reported errors!")
    verify_axiom_output_allowlist(audit_out, expected_set)
    print(
        f"Verified kernel axiom allowlist {{propext, Classical.choice, Quot.sound}} "
        f"for all {len(expected_set)} public theorems."
    )
    verify_normverify_axiom_audit(ROOT)
    run_judgment_replays(replays)
    if args.static_batch is not None:
        if not re.fullmatch(r"[a-f0-9]{64}", args.static_batch):
            raise ValueError("Expected a lowercase SHA-256 source signature")
        run_cmd(lean_cmd("python3 scripts/verify_static_batch.py --verify --approve " + args.static_batch))
    print("\nALL VERIFICATION CHECKS PASSED SUCCESSFULLY.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
