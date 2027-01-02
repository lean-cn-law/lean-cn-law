#!/usr/bin/env python3
"""Fixed-Git-tree verification coverage audit, independent-layer axiom check, and explicit E2E dispatcher.

Closes verification coverage gaps tracked in #2034:
1. Independently enumerates every tracked `.lean` file and `scripts/tests/*.py` file from a
   fixed Git tree (`git ls-tree -r -z <ref>`) and classifies every object with explicit
   obligations or documented exemptions (failing closed on unclassified objects).
2. Builds all independent-layer Lean modules (`CnLawNormVerify`, `CnLawNormVerify.*` including
   `Pairing`, and advisory `CnLaw/Generated/**/NormVerify.lean`) and kernel-audits all explicit
   public theorems using Lean's compiled environment metadata (`CnLawAudit.collectModuleTheorems`)
   and strict axiom allowlist checking, without coupling core `CnLaw` to `CnLawNormVerify` or
   `CnLawNational`.
3. Provides explicit entrypoints, path-based trigger selection, and transparent status reporting
   (`passed` / `not_run` / `exempt`) for the Lean suites in EXPLICIT_E2E_TESTS.
4. Emits and verifies structured JSON evidence records binding commit SHA, Git tree OID, per-file
   blob SHAs, built targets, audited theorem sets, and explicit E2E outcomes.
"""

from __future__ import annotations

import argparse
import ast
from contextlib import contextmanager
from dataclasses import dataclass, replace
import fnmatch
import json
import os
from pathlib import Path, PurePosixPath
import re
import shlex
import shutil
import subprocess
import sys
import tarfile
import tempfile
from typing import Iterator

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

from verify import (  # noqa: E402
    PROPERTY_REPLAY_PATHS,
    lean_cmd,
    lean_file_path,
    strip_lean_comments_and_strings,
    verify_axiom_output_allowlist,
)

from verification.norm_verify_scope import STABLE_DATA_EXPORTS
from verification.verify_norm_verify_audit import import_batches

# Reviewed compiler/tool modules in the existing independent audit scope.
# Adding an arbitrary file under CnLawTools must still fail fixed-tree coverage.
INDEPENDENT_TOOL_PATHS = frozenset({
    "CnLawTools/Constitution.lean",
    "CnLawTools/HeaderCache/Detect.lean",
    "CnLawTools/HeaderCache/LakeNative.lean",
    "CnLawTools/HeaderCache/ResidentFrontend.lean",
    "CnLawTools/HeaderCache/ResidentFrontendCore.lean",
    "CnLawTools/HeaderCache/ResidentNativeEntry.lean",
    "CnLawTools/StaticBatch.lean",
})

ADVISORY_MARKER = "-- @norm-verify-advisory"
VALID_MODULE_PART = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")
IMPORT_STMT_RE = re.compile(
    r"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([A-Za-z_][A-Za-z0-9_.]*)\b",
    re.MULTILINE,
)

# Path spelling comes from the fixed Git tree. Recognise only the two
# documented locations of moved files, never all files below tests/.
DRAFT_REPLAY_LOCATIONS = (
    ("results/draft_labor/Replay.lean", "tests/fixtures/draft-labor/Replay.lean"),
    ("results/draft_schedule/Replay.lean", "tests/fixtures/draft-schedule/Replay.lean"),
)
DRAFT_REPLAY_PATHS = frozenset(path for pair in DRAFT_REPLAY_LOCATIONS for path in pair)
PILOT_PATHS = ("results/norm_pilot/NormPilotCheck.lean", "tests/fixtures/norm-pilot/NormPilotCheck.lean")
CREDITOR_PATHS = ("Tests/Semantics/CreditorRevocationDeadline.lean", "tests/semantics/CreditorRevocationDeadline.lean")
REVIEW_OUTPUT_PATHS = ("Tests/Semantics/ReviewOutputs.lean", "tests/semantics/ReviewOutputs.lean")
MIGRATED_PATHS = (*DRAFT_REPLAY_LOCATIONS, PILOT_PATHS, PROPERTY_REPLAY_PATHS, CREDITOR_PATHS, REVIEW_OUTPUT_PATHS)

# One unittest can compile several independent files. Bind each file to
# its actual runner without counting the shared suite as six test files.
SEMANTIC_RUNNERS = {
    "CnLaw/Semantics/Constitution/Tests/Semantics/ResidentsEvidence.lean": "scripts/tests/test_evidence_boundaries.py",
    **{path: "scripts/tests/test_creditor_revocation_deadline.py" for path in CREDITOR_PATHS},
    **{path: "scripts/tests/test_review_outputs.py" for path in REVIEW_OUTPUT_PATHS},
    **{
        f"tests/semantics/{topic}Evidence.lean": "scripts/tests/test_evidence_boundaries.py"
        for topic in ("Residents", "Fisheries", "Tourism", "FarmerBurden", "Relic", "Donation")
    },
}

# The same fixed-tree regression contract also covers executable fixtures
# whose actual runner supplies CLI arguments and checks native output. They
# are not compile-only fixtures and must not be counted as such.
COMMAND_RUNNERS = {
    path: "scripts/tests/authoring/test_export_selected_review.py"
    for path in (
        "tests/fixtures/authoring/review/CurrentReviewPacketFixture.lean",
        "tests/fixtures/authoring/review/SelectedPilotReviewCommand.lean",
    )
}
REGRESSION_RUNNERS = {**SEMANTIC_RUNNERS, **COMMAND_RUNNERS}

DOCUMENTED_EXEMPTIONS: dict[str, dict[str, str]] = {
    "CnLawNormVerify/AxiomAudit.lean": {
        "scope": "Generated independent-verification-layer axiom audit manifest (#2064)",
        "reason": "Evidence manifest containing #print axioms commands; it is an audit artifact, not a library module.",
        "alternative_check": "scripts/verification/verify_norm_verify_audit.py (verify_all.py --stage norm-verify)",
    },
    **{
        path: {
            "scope": f"{'Executable command' if path in COMMAND_RUNNERS else 'Compile-time semantics'} regression for {Path(path).stem}",
            "reason": ("Standalone command outside lean_lib roots; its regression builds imports, executes the real command with its arguments, and checks selected source output."
                       if path in COMMAND_RUNNERS else
                       "Standalone test outside lean_lib roots; its regression builds imports and compiles this file."),
            "alternative_check": f"{runner} + fixed-blob purity scan",
        }
        for path, runner in REGRESSION_RUNNERS.items()
    },
    "scripts/norm_verify_witnesses.lean": {
        "scope": "NormVerify witness template assembled into CnLaw/Generated/*/NormVerify.lean",
        "reason": "Sections are spliced into generated modules by build_norm_verify.py and are not standalone-compilable.",
        "alternative_check": (
            "scripts/build_norm_verify.py --check + check_semantics_conformance.py "
            "scripts_lean_violations + independent_norm_verify build & axiom audit"
        ),
    },
    "tests/fixtures/review-proof/CnLaw/Fixture.lean": {
        "scope": "Synthetic declaration ownership fixture, not a production Lean module",
        "reason": "The review binding tests copy this source to an isolated checkout.",
        "alternative_check": "test_review_proof_bindings.py and the fixed-blob purity scan",
    },
    "scripts/tests/proof_version_fixtures.py": {
        "scope": "Shared synthetic proof version inputs",
        "reason": "Imported fixture builders, not a unittest suite.",
        "alternative_check": "test_review_proof_version.py and test_review_proof_bindings.py",
    },
    "scripts/tests/review_binding_followup_example.py": {
        "scope": "Synthetic binding composition example",
        "reason": "Prints an example report at module load; it has no test cases.",
        "alternative_check": "test_review_binding_followup.py",
    },
    "scripts/tests/review_pages_dom.py": {
        "scope": "Optional jsdom simulation of the review page probes",
        "reason": "Standalone launcher requiring a checkout argument and jsdom.",
        "alternative_check": "python scripts/tests/review_pages_dom.py . (Node + jsdom)",
    },
    "scripts/tests/review_progress_e2e.py": {
        "scope": "Manual browser and pinned upstream comparison",
        "reason": "Requires Playwright, Chromium and a second clean upstream checkout.",
        "alternative_check": "Set REVIEW_CHROMIUM and REVIEW_UPSTREAM_ROOT, run python scripts/tests/review_progress_e2e.py",
    },
    "scripts/tests/review_proof_e2e.py": {
        "scope": "Manual combined compiler and browser proof-version suite",
        "reason": "The full suite requires Playwright and real Chromium in addition to Lean.",
        "alternative_check": "python scripts/tests/review_proof_e2e.py -v with Lean and Chromium",
    },
    "scripts/tests/review_proof_public_e2e.py": {
        "scope": "Manual replay against freshly compiled public evidence",
        "reason": "Requires a separate public checkout and its matching evidence.",
        "alternative_check": "Set PROOF_PUBLIC_CHECKOUT and PROOF_PUBLIC_EVIDENCE, run python scripts/tests/review_proof_public_e2e.py",
    },
    **{
        path: {
            "scope": "Archived M3.3 pilot output rendered from results/norm_pilot/gemini_flash_pilot.jsonl",
            "reason": "Historical pilot artifact; verify.py compiles norm_batch fixtures, not the archived output.",
            "alternative_check": "scripts/verification/verify.py (norm_batch fixture Lean compile) + purity scan",
        }
        for path in PILOT_PATHS
    },
}

# The replay protocol belongs to the trusted fixed-ref audit policy, not
# the potentially unstaged replay worker. Its own file is also a pinned
# endpoint input. Both replay admission and explicit triggers reuse it.
FOLLOWUP_COLLECTOR_FILES = (
    # build_review.collect() imports the event parser, ledger builder and
    # source lookup lazily. Their local imports also affect question identity
    # or availability. Pin code, not the per-endpoint data it reads.
    "scripts/review_ledger.py", "scripts/build_defect_ledger.py",
    "scripts/numeric_rule_trace.py", "scripts/national_batch_audit.py",
    "scripts/build_national_skeleton.py", "scripts/china_law_mirror.py",
    "scripts/norm_batch.py", "scripts/norm_sources.py", "scripts/build_skeleton.py",
    "scripts/dated_references.py", "scripts/parsers.py", "scripts/citation_index.py",
    "scripts/civil_sources.py", "scripts/civil_structure.py",
    "scripts/corpus_checksums.py", "scripts/corpus_manifest.py", "scripts/court_sources.py",
    "scripts/pension_payment_schedule.py",
)
FOLLOWUP_PROTOCOL_FILES = (
    "scripts/build_review.py", "scripts/review_impact.py",
    "scripts/review_queue.py", "scripts/review_exchange.py",
    "scripts/review_declarations.py", "CnLawNormVerify/ReviewDeclarations.lean",
    "scripts/verify.py", "scripts/verification/verify.py",
    # Pin the synchronizer and its local import closure, including the lazy
    # semantic_coverage import. Check Git blobs before executing either side.
    "scripts/sync_registry.py", "scripts/law_departments.py",
    "scripts/lean_module_path.py",
    "scripts/practice_portal.py",
    "scripts/topic_base.py", "scripts/semantic_coverage.py",
    "scripts/verification/__init__.py",
    "scripts/verification/embedded_article_tests.py",
    "scripts/npc_catalog.py", "scripts/statute_catalog.py",
    "scripts/onboard_national_source.py", "scripts/norm_verify_registrations.py",
    # The synchronizer and exact Norm snapshot renderer now share these
    # existing helpers. Pin their local imports, including lazy branches,
    # before either historical endpoint can execute.
    "scripts/check_term_import_cycles.py", "scripts/corpus_publish.py",
    "scripts/corpus_sources.py", "scripts/draft_replay.py", "scripts/fetch_corpus.py",
    "scripts/income_tax_tables.py", "scripts/legacy_import_baseline.py",
    "scripts/pinned_mirror.py", "scripts/retirement_appendices.py",
    "scripts/semantic_mutation_check.py", "scripts/tax_schedules.py",
    "scripts/term_binding_index.py", "scripts/terminology_json_stream.py",
    "scripts/test_article_order.py", "scripts/verification/article_boundary.py",
    "scripts/verification/check_architecture_imports.py",
    "scripts/verification/check_semantics_conformance.py",
    "scripts/verification/ci_build_resources.py",
    "scripts/verification/constitution_history_audit.py",
    "scripts/verification/lean_consumers.py", "scripts/verification/norm_verify_generation.py",
    "scripts/verification/norm_verify_scope.py", "scripts/verification/normverify_deferrals.py",
    "scripts/verification/run_registered_audits.py",
    "scripts/verification/verify_norm_verify_audit.py",
    "scripts/verification/verify_coverage.py",
    *FOLLOWUP_COLLECTOR_FILES,
)
FOLLOWUP_RUNNER_FILES = (
    "scripts/review_followup.py", "scripts/review_followup_worker.py",
    "scripts/review_inbox.py", ".github/workflows/review-evidence-followup.yml",
)
FOLLOWUP_BUILD_CONFIG = {"lean-toolchain", "lakefile.toml", "lakefile.lean", "lake-manifest.json"}

EXPLICIT_E2E_TESTS: dict[str, dict[str, object]] = {
    "scripts/tests/declaration_impact_e2e.py": {
        "command": ("scripts/tests/declaration_impact_e2e.py",),
        "trigger_globs": (
            "CnLawNormVerify/DeclarationSnapshot.lean",
            "lean-toolchain",
            "lakefile.toml",
            "lake-manifest.json",
            "scripts/declaration_impact.py",
            "scripts/benchmark_declaration_*.py",
            "scripts/evaluate_semantic_agents.py",
            "scripts/leanlawbench_tasks.py",
            "scripts/semantic_agent_runtime.py",
            "scripts/semantic_boundary.py",
            "scripts/verification/verify.py",
            "scripts/tests/declaration_impact_e2e.py",
        ),
        "reason": "Compare proof-edge selection with real Lean compilation in isolated workspaces.",
    },
    "scripts/tests/norm_verify_lookup_e2e.py": {
        "command": ("scripts/tests/norm_verify_lookup_e2e.py",),
        "trigger_globs": (
            "CnLawNormVerify/Adapter.lean",
            "CnLawNormVerify/Pairing.lean",
            "CnLawNormVerify/Comparison.lean",
            "CnLawNormVerify.lean",
            "CnLaw/Generated/CivilCommercial/NormVerify.lean",
            "lean-toolchain",
            "lakefile.toml",
            "scripts/tests/norm_verify_lookup_e2e.py",
        ),
        "reason": "Opt-in Lean lookup E2E that builds CnLawNormVerify.Pairing and national civil-code norm data (#1792).",
    },
    "scripts/tests/review_followup_inputs_e2e.py": {
        "command": ("scripts/tests/review_followup_inputs_e2e.py",),
        # Keep this audit policy independent of the live checkout: importing the
        # replay worker here would let an unstaged edit suppress a fixed-ref run.
        # The coverage tests compare this list with the worker's input closure.
        "trigger_globs": (
            *FOLLOWUP_RUNNER_FILES, *FOLLOWUP_PROTOCOL_FILES,
            *sorted(FOLLOWUP_BUILD_CONFIG),
            "scripts/review_bindings.py",
            "scripts/tests/test_review_followup.py",
            "scripts/tests/review_followup_inputs_e2e.py",
        ),
        "reason": "Real Lean replay of embedded inputs and declaration dependencies (#2043).",
    },
    "scripts/tests/review_declarations_e2e.py": {
        "command": ("scripts/tests/review_declarations_e2e.py",),
        "trigger_globs": (
            "CnLawNormVerify/ReviewDeclarations.lean",
            "CnLaw/Findings/NationalAudit/Social.lean",
            "lean-toolchain",
            "scripts/review_declarations.py",
            "scripts/review_impact.py",
            "scripts/verify.py",
            "scripts/verification/verify.py",
            "scripts/tests/review_declarations_e2e.py",
        ),
        "reason": "Opt-in Lean declaration-tracking E2E that compiles isolated temporary Lean workspaces (#1793).",
    },
}

ZERO_CASE_TEST_EXEMPTIONS: dict[str, str] = {}


@dataclass(frozen=True)
class TreeSnapshot:
    ref: str
    commit_sha: str
    tree_oid: str
    blobs: dict[str, str]  # rel_path -> git blob SHA


@dataclass(frozen=True)
class CoveragePlan:
    snapshot: TreeSnapshot
    core_cnlaw: dict[str, str]
    core_axiom_audit: dict[str, str]
    national_src: dict[str, str]
    national_axiom_audit: dict[str, str]
    independent_norm_verify: dict[str, str]  # module_name -> rel_path
    independent_blobs: dict[str, str]        # module_name -> blob_sha
    independent_layers: dict[str, str]       # module_name -> "core" | "national"
    judgment_replays: dict[str, str]
    draft_replays: dict[str, str]
    exemptions: dict[str, dict[str, str]]    # rel_path -> metadata + blob_sha
    default_unit_tests: dict[str, str]
    explicit_e2e_tests: dict[str, dict[str, object]]
    unclassified_lean: tuple[str, ...]
    unclassified_tests: tuple[str, ...]
    misplaced_advisory: tuple[str, ...] = ()
    zero_case_tests: tuple[str, ...] = ()

    def independent_modules_for_layer(self, layer: str) -> dict[str, str]:
        if layer == "all":
            return dict(self.independent_norm_verify)
        if layer not in {"core", "national"}:
            raise ValueError(f"Unsupported independent layer: {layer!r}")
        return {
            mod: path
            for mod, path in self.independent_norm_verify.items()
            if self.independent_layers[mod] == layer
        }


def module_name_for_path(rel_path: str) -> str:
    if not rel_path.endswith(".lean"):
        raise RuntimeError(f"Expected .lean path, got: {rel_path}")
    parts = Path(rel_path).with_suffix("").parts
    if not parts or any(not VALID_MODULE_PART.fullmatch(part) for part in parts):
        raise RuntimeError(f"Unsupported Lean module path: {rel_path}")
    return ".".join(parts)


def git_tree_snapshot(ref: str = "HEAD", root: Path = ROOT) -> TreeSnapshot:
    commit_sha = subprocess.check_output(
        ["git", "rev-parse", "--verify", "--end-of-options", f"{ref}^{{commit}}"],
        cwd=root,
        text=True,
    ).strip()
    tree_oid = subprocess.check_output(
        ["git", "rev-parse", "--verify", "--end-of-options", f"{ref}^{{tree}}"],
        cwd=root,
        text=True,
    ).strip()
    raw = subprocess.check_output(
        ["git", "ls-tree", "-r", "-z", commit_sha],
        cwd=root,
    )
    blobs: dict[str, str] = {}
    for entry in raw.split(b"\x00"):
        if not entry:
            continue
        meta, sep, path_bytes = entry.partition(b"\t")
        if not sep:
            raise RuntimeError(f"Malformed git ls-tree entry: {entry!r}")
        parts = meta.decode("ascii").split()
        if len(parts) != 3:
            raise RuntimeError(f"Malformed git ls-tree metadata: {meta!r}")
        _, obj_type, blob_sha = parts
        if obj_type != "blob":
            continue
        blobs[path_bytes.decode("utf-8")] = blob_sha
    return TreeSnapshot(ref=ref, commit_sha=commit_sha, tree_oid=tree_oid, blobs=blobs)


def _blob_text(blob_sha: str, root: Path = ROOT) -> str:
    raw = subprocess.check_output(["git", "cat-file", "blob", blob_sha], cwd=root)
    return raw.decode("utf-8", errors="replace")


def _read_blobs_batch(blob_shas: list[str], root: Path = ROOT) -> dict[str, str]:
    """Read multiple Git blobs in a single `git cat-file --batch` invocation."""
    unique = list(dict.fromkeys(blob_shas))
    if not unique:
        return {}
    proc = subprocess.run(
        ["git", "cat-file", "--batch"],
        cwd=root,
        input=("\n".join(unique) + "\n").encode("ascii"),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        check=True,
    )
    buf = proc.stdout
    pos = 0
    out: dict[str, str] = {}
    for expected_sha in unique:
        nl = buf.index(b"\n", pos)
        header = buf[pos:nl].decode("ascii").split()
        pos = nl + 1
        if len(header) != 3 or header[1] != "blob":
            raise RuntimeError(f"Unexpected git cat-file --batch header for {expected_sha}: {header!r}")
        size = int(header[2])
        payload = buf[pos : pos + size]
        pos += size
        if pos < len(buf) and buf[pos : pos + 1] == b"\n":
            pos += 1
        out[expected_sha] = payload.decode("utf-8", errors="replace")
    return out


def _text_starts_with_advisory_marker(text: str) -> bool:
    first_line = text.splitlines()[0].strip() if text else ""
    return first_line == ADVISORY_MARKER


def _independent_layer_for_text(text: str) -> str:
    """Partition independent modules that import the full CnLawNational root into the national layer."""
    cleaned = strip_lean_comments_and_strings(text)
    imports = set(IMPORT_STMT_RE.findall(cleaned))
    if imports & {"CnLawNational", "CnLawNational.N.Index", "CnLawNational.S.Index"}:
        return "national"
    return "core"


def _blob_starts_with_advisory_marker(blob_sha: str, root: Path = ROOT) -> bool:
    return _text_starts_with_advisory_marker(_blob_text(blob_sha, root))


def _independent_layer_for_blob(blob_sha: str, root: Path = ROOT) -> str:
    """Partition independent modules that import the full CnLawNational root into the national layer."""
    return _independent_layer_for_text(_blob_text(blob_sha, root))


def _python_test_blob_has_unittest_cases(source: str, rel_path: str) -> bool:
    """Return True if a Python test blob defines TestCase test*/runTest methods or load_tests."""
    try:
        tree = ast.parse(source, filename=rel_path)
    except SyntaxError:
        return False
    for node in ast.walk(tree):
        if isinstance(node, ast.ClassDef):
            for item in node.body:
                if isinstance(item, (ast.FunctionDef, ast.AsyncFunctionDef)) and (
                    item.name.startswith("test") or item.name == "runTest"
                ):
                    return True
        elif isinstance(node, ast.FunctionDef) and node.name == "load_tests":
            return True
    return False


AUDIT_REGISTRY = "scripts/verification/audit_cases.json"
AUDIT_RUNNER = "scripts/verification/run_registered_audits.py"


def _discoverable_package_path(rel_path: str, blobs: dict[str, str]) -> bool:
    """Every nested directory must be a Python package in the fixed tree."""
    parts = PurePosixPath(rel_path).parts
    directories = parts[2:-1]
    return all(
        component.isidentifier()
        and "/".join((*parts[:2], *directories[:index + 1], "__init__.py")) in blobs
        for index, component in enumerate(directories)
    )


def _registered_standalone_paths(snapshot: TreeSnapshot, blob_texts: dict[str, str]) -> set[str]:
    sha = snapshot.blobs.get(AUDIT_REGISTRY)
    if sha is None:
        return set()
    rows = json.loads(blob_texts[sha]).get("standalone", [])
    if not isinstance(rows, list) or (rows and AUDIT_RUNNER not in snapshot.blobs):
        raise RuntimeError("Fixed-tree standalone audit registry has no runner or invalid rows")
    paths: set[str] = set()
    for row in rows:
        path = row.get("file") if isinstance(row, dict) else None
        tag = row.get("tag") if isinstance(row, dict) else None
        if (not isinstance(path, str) or not path.startswith("tests/")
            or PurePosixPath(path).as_posix() != path or ".." in PurePosixPath(path).parts
            or not path.endswith(".lean") or path not in snapshot.blobs
            or not isinstance(tag, str) or not tag.strip()
            or not isinstance(row.get("replay", False), bool) or path in paths):
            raise RuntimeError(f"Invalid fixed-tree standalone audit entry: {row}")
        paths.add(path)
    return paths


def classify_tree(snapshot: TreeSnapshot, root: Path = ROOT) -> CoveragePlan:
    core_cnlaw: dict[str, str] = {}
    core_axiom_audit: dict[str, str] = {}
    national_src: dict[str, str] = {}
    national_axiom_audit: dict[str, str] = {}
    independent_norm_verify: dict[str, str] = {}
    independent_blobs: dict[str, str] = {}
    independent_layers: dict[str, str] = {}
    judgment_replays: dict[str, str] = {}
    draft_replays: dict[str, str] = {}
    exemptions: dict[str, dict[str, str]] = {}
    default_unit_tests: dict[str, str] = {}
    explicit_e2e_tests: dict[str, dict[str, object]] = {}
    unclassified_lean: list[str] = []
    unclassified_tests: list[str] = []
    misplaced_advisory: list[str] = []
    zero_case_tests: list[str] = []

    needed_shas: list[str] = []
    if AUDIT_REGISTRY in snapshot.blobs:
        needed_shas.append(snapshot.blobs[AUDIT_REGISTRY])
    for rel_path, blob_sha in sorted(snapshot.blobs.items()):
        if rel_path.endswith(".lean"):
            if rel_path == "CnLawNormVerify/AxiomAudit.lean":
                continue
            if (
                rel_path == "CnLawNormVerify.lean"
                or rel_path.startswith("CnLawNormVerify/")
                or rel_path in INDEPENDENT_TOOL_PATHS
                or rel_path in ("CnLaw.lean", "Main.lean")
                or (rel_path.startswith("CnLaw/") and rel_path != "CnLaw/AxiomAudit.lean")
            ):
                needed_shas.append(blob_sha)
        elif rel_path.startswith("scripts/tests/") and rel_path.endswith(".py"):
            name = Path(rel_path).name
            stem = Path(rel_path).stem
            if (
                _discoverable_package_path(rel_path, snapshot.blobs)
                and name != "__init__.py"
                and rel_path not in EXPLICIT_E2E_TESTS
                and rel_path not in DOCUMENTED_EXEMPTIONS
                and name.startswith("test_")
                and stem.isidentifier()
                and rel_path not in ZERO_CASE_TEST_EXEMPTIONS
            ):
                needed_shas.append(blob_sha)
    blob_texts = _read_blobs_batch(needed_shas, root)
    registered_standalone = _registered_standalone_paths(snapshot, blob_texts)

    for rel_path, blob_sha in sorted(snapshot.blobs.items()):
        if rel_path.endswith(".lean"):
            if rel_path == "CnLaw/AxiomAudit.lean":
                core_axiom_audit[rel_path] = blob_sha
            elif rel_path == "CnLawNational/AxiomAudit.lean":
                national_axiom_audit[rel_path] = blob_sha
            elif rel_path == "CnLawNormVerify/AxiomAudit.lean":
                exemptions[rel_path] = {**DOCUMENTED_EXEMPTIONS[rel_path], "blob_sha": blob_sha}
            elif (rel_path == "CnLawNormVerify.lean" or rel_path.startswith("CnLawNormVerify/")
                  or rel_path in INDEPENDENT_TOOL_PATHS):
                mod = module_name_for_path(rel_path)
                independent_norm_verify[mod] = rel_path
                independent_blobs[mod] = blob_sha
                independent_layers[mod] = _independent_layer_for_text(blob_texts[blob_sha])
            elif rel_path in ("CnLaw.lean", "Main.lean") or rel_path.startswith("CnLaw/"):
                text = blob_texts[blob_sha]
                has_marker = _text_starts_with_advisory_marker(text)
                if has_marker:
                    if rel_path.startswith("CnLaw/Generated/") and rel_path.endswith("NormVerify.lean"):
                        mod = module_name_for_path(rel_path)
                        independent_norm_verify[mod] = rel_path
                        independent_blobs[mod] = blob_sha
                        independent_layers[mod] = _independent_layer_for_text(text)
                    else:
                        misplaced_advisory.append(rel_path)
                else:
                    core_cnlaw[rel_path] = blob_sha
            elif rel_path == "CnLawNational.lean" or rel_path.startswith("CnLawNational/"):
                national_src[rel_path] = blob_sha
            elif (
                rel_path in PROPERTY_REPLAY_PATHS
                or (rel_path.startswith("scripts/judgments/") and "/" not in rel_path[len("scripts/judgments/"):])
            ):
                judgment_replays[rel_path] = blob_sha
            elif rel_path in DRAFT_REPLAY_PATHS:
                draft_replays[rel_path] = blob_sha
            elif rel_path in STABLE_DATA_EXPORTS:
                artifact = STABLE_DATA_EXPORTS[rel_path]
                runner = "scripts/verification/verify.py"
                if artifact not in snapshot.blobs or runner not in snapshot.blobs:
                    raise RuntimeError(f"Missing fixed-tree stable data verifier or artifact: {rel_path}")
                exemptions[rel_path] = {
                    "scope": "Registered standalone stable data producer",
                    "reason": f"Deterministic producer of {artifact}; not a legal theorem module.",
                    "alternative_check": f"{runner}: run_stable_data_checks (--check exact artifact bytes) + fixed-blob purity scan",
                    "blob_sha": blob_sha,
                }
            elif rel_path in DOCUMENTED_EXEMPTIONS:
                exemptions[rel_path] = {**DOCUMENTED_EXEMPTIONS[rel_path], "blob_sha": blob_sha}
            elif rel_path in registered_standalone:
                exemptions[rel_path] = {
                    "scope": "Registered standalone Lean regression outside lean_lib roots",
                    "reason": "The fixed-tree audit registry assigns this exact file to the standalone runner.",
                    "alternative_check": f"{AUDIT_RUNNER} ({AUDIT_REGISTRY}) + fixed-blob purity scan",
                    "blob_sha": blob_sha,
                }
            elif rel_path.startswith("docs/research/interpretation-impact/"):
                exemptions[rel_path] = {
                    "scope": "Committed interpretation-impact research replay package outside lean_lib roots",
                    "reason": "Self-contained research artifacts with package-local replay.py/verify.py; not imported by CnLaw or CnLawNational.",
                    "alternative_check": "Package-local replay.py/verify.py (tracked as research-artifact in norm_verify_scope.py)",
                    "blob_sha": blob_sha,
                }
            else:
                unclassified_lean.append(rel_path)
        elif rel_path.startswith("scripts/tests/") and rel_path.endswith(".py"):
            name = Path(rel_path).name
            stem = Path(rel_path).stem
            if not _discoverable_package_path(rel_path, snapshot.blobs):
                unclassified_tests.append(rel_path)
            elif name == "__init__.py":
                default_unit_tests[rel_path] = blob_sha
            elif rel_path in EXPLICIT_E2E_TESTS:
                explicit_e2e_tests[rel_path] = {**EXPLICIT_E2E_TESTS[rel_path], "blob_sha": blob_sha}
            elif rel_path in DOCUMENTED_EXEMPTIONS:
                exemptions[rel_path] = {**DOCUMENTED_EXEMPTIONS[rel_path], "blob_sha": blob_sha}
            elif name.startswith("test_") and stem.isidentifier():
                # An inherited suite can lack local methods. Count its file once
                # and leave the case count for the loader to confirm.
                default_unit_tests[rel_path] = blob_sha
                if (
                    rel_path not in ZERO_CASE_TEST_EXEMPTIONS
                    and not _python_test_blob_has_unittest_cases(blob_texts[blob_sha], rel_path)
                ):
                    zero_case_tests.append(rel_path)
            else:
                unclassified_tests.append(rel_path)

    return CoveragePlan(
        snapshot=snapshot,
        core_cnlaw=core_cnlaw,
        core_axiom_audit=core_axiom_audit,
        national_src=national_src,
        national_axiom_audit=national_axiom_audit,
        independent_norm_verify=independent_norm_verify,
        independent_blobs=independent_blobs,
        independent_layers=independent_layers,
        judgment_replays=judgment_replays,
        draft_replays=draft_replays,
        exemptions=exemptions,
        default_unit_tests=default_unit_tests,
        explicit_e2e_tests=explicit_e2e_tests,
        unclassified_lean=tuple(unclassified_lean),
        unclassified_tests=tuple(unclassified_tests),
        misplaced_advisory=tuple(misplaced_advisory),
        zero_case_tests=tuple(zero_case_tests),
    )


def assert_all_classified(
    plan: CoveragePlan,
    *,
    allow_zero_case_for_live_discovery: bool = False,
) -> None:
    issues: list[str] = []
    if plan.misplaced_advisory:
        issues.append(
            "Unexpected '-- @norm-verify-advisory' marker outside CnLaw/Generated/**/NormVerify.lean "
            "(would bypass verify.py):\n  " + "\n  ".join(plan.misplaced_advisory)
        )
    if plan.unclassified_lean:
        issues.append(
            "Unclassified .lean files:\n  "
            + "\n  ".join(plan.unclassified_lean)
            + "\n  (Assign each file to an explicit verification bucket or add a documented entry "
            "with scope/reason/alternative_check in scripts/verification/verify_coverage.py)"
        )
    if plan.unclassified_tests:
        issues.append("Unclassified scripts/tests/*.py files:\n  " + "\n  ".join(plan.unclassified_tests))
    if plan.zero_case_tests and not allow_zero_case_for_live_discovery:
        issues.append(
            "Static scan found 0 discoverable unittest TestCase methods "
            "(use --check-test-discovery to confirm):\n  " + "\n  ".join(plan.zero_case_tests)
        )
    for old, new in MIGRATED_PATHS:
        if old in plan.snapshot.blobs and new in plan.snapshot.blobs:
            issues.append(f"Duplicate migrated paths for one verification target: {old}, {new}")
    for source, runner in REGRESSION_RUNNERS.items():
        if source in plan.exemptions and runner not in plan.default_unit_tests:
            issues.append(f"{source} requires its regression runner {runner}")
    missing_explicit = sorted(set(EXPLICIT_E2E_TESTS) - set(plan.explicit_e2e_tests))
    if missing_explicit:
        issues.append("Configured explicit E2E tests missing from tree:\n  " + "\n  ".join(missing_explicit))
    if issues:
        raise RuntimeError("\n".join(issues))


def _sanitized_subprocess_env(*, bytecode_dir: str | None = None) -> dict[str, str]:
    """Return an environment stripped of external Python/Lean search path overrides."""
    env = os.environ.copy()
    for var in ("PYTHONPATH", "LEAN_PATH", "LEAN_SRC_PATH"):
        env.pop(var, None)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    # -B prevents writes only. A same-size edit within one second can leave
    # a valid-looking timestamp cache for a different version of the source.
    if bytecode_dir is not None:
        env["PYTHONPYCACHEPREFIX"] = bytecode_dir
    return env


def _ordinary_locked_package_outputs(package: Path, sources: dict[str, str]) -> bool:
    """Admit only normal local Lake products, never ignored executable source.

    Output shape and local traces are not independent provenance. Lake still
    builds and validates the actual target graph; transported package snapshots
    remain governed by the existing (narrower) artifact cache whitelist.
    """
    from verification import package_artifact_cache as pkg

    raw = pkg.git(package, "ls-files", "--others", "--ignored", "--exclude-standard", "-z")
    entries = {os.fsdecode(row) for row in raw.split(b"\0") if row}
    build = package / ".lake/build"
    if not entries:
        return True
    prefix = ".lake/build/"
    if any(not entry.startswith(prefix) for entry in entries):
        return False
    files = {entry[len(prefix):] for entry in entries}
    if any(not pkg.no_links(package, build / rel) or not (build / rel).is_file() for rel in files):
        return False
    module_outputs = {path for module in sources for path in pkg.artifact_names(module)}
    module_outputs.update("ir/" + module + ".setup.json" for module in sources)
    remaining = files - module_outputs
    # Existing same-job native compiler outputs can have Lake custom target
    # paths. Require the exact companion non-synthetic trace and hash; reject
    # a bare executable, shared library or C/header source anywhere else.
    products = set()
    for rel in remaining:
        path = PurePosixPath(rel)
        if rel.endswith((".hash", ".trace", ".rsp")):
            continue
        if rel.endswith((".o", ".o.export")):
            # Generated module C or a tracked C source compiled by a custom
            # extern_lib target in the pinned package; no loose C input.
            module = rel.removeprefix("ir/").split(".c.o", 1)[0]
            tracked_c = (package / path.with_suffix(".c"))
            if rel.startswith("ir/") and module in sources:
                suffix = ".o"
            elif path.suffix == ".o" and tracked_c.is_file() and pkg.no_links(package, tracked_c) and pkg.git(
                    package, "ls-files", "--error-unmatch", "--", tracked_c.relative_to(package).as_posix()):
                suffix = ".o"
            else:
                return False
        elif path.parts[0] == "lib" and path.suffix in {".a", ".so", ".dylib", ".dll"}:
            suffix = path.suffix
        elif path.parts[0] == "bin" and (not path.suffix or path.suffix == ".exe"):
            suffix = path.suffix
        else:
            return False
        if rel + ".hash" not in files or rel + ".trace" not in files:
            return False
        digest = (build / (rel + ".hash")).read_text(encoding="ascii").strip()
        trace = json.loads((build / (rel + ".trace")).read_bytes())
        # Lake custom extern libraries may have an opaque (null) output
        # descriptor; the original target graph and stock rehash below remain
        # authoritative, not the presence of this metadata.
        ordinary_output = (trace.get("outputs") == digest + suffix or
                           (path.parts[0] == "lib" and "outputs" in trace and trace["outputs"] is None))
        if (not re.fullmatch(r"[0-9a-f]{16}", digest) or trace.get("synthetic") is not False or
                not ordinary_output or not trace.get("inputs")):
            return False
        products.update((rel, rel + ".hash", rel + ".trace"))
        if rel + ".rsp" in files:
            products.add(rel + ".rsp")
    return remaining <= products


def _verified_locked_package_directories(root: Path, commit_sha: str, entries: list[str]) -> set[str]:
    """Recognize only exact pinned Lake Git checkouts, never loose ignored sources.

    Git lists a nested package repository as one ignored directory for a
    *.lean/*.py pathspec. Independently inspect its own tracked and ignored
    source inventory before admitting that directory as an ordinary dependency.
    """
    from verification import package_artifact_cache as pkg

    candidates = {}
    for entry in entries:
        path = PurePosixPath(entry)
        if len(path.parts) == 3 and path.parts[:2] == (".lake", "packages") and entry == path.as_posix() + "/":
            candidates[path.name] = entry
    if not candidates:
        return set()
    try:
        lock = root / "lake-manifest.json"
        if not pkg.no_links(root, lock) or not lock.is_file() or lock.read_bytes() != subprocess.check_output(
                ["git", "show", f"{commit_sha}:lake-manifest.json"], cwd=root, stderr=subprocess.DEVNULL):
            return set()
        locked = pkg.locked_packages(root)
    except (OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError):
        return set()
    accepted = set()
    for name, entry in candidates.items():
        if name not in locked:
            continue
        try:
            verified = pkg.verified_package(root, name, locked[name])
            if verified is None:
                continue
            package, sources = verified
            if (not (package / ".git").is_dir() or (package / ".git").is_symlink() or
                    pkg.git(package, "status", "--porcelain", "--untracked-files=all", "--ignore-submodules=none") or
                    not _ordinary_locked_package_outputs(package, sources)):
                continue
            # Gitlink content and symlinked source directories cannot be
            # authenticated merely by the outer package commit. Ordinary
            # tracked document symlinks to in-package files are harmless.
            linked_source = False
            for row in pkg.git(package, "ls-files", "--stage", "-z").split(b"\0"):
                if not row:
                    continue
                meta, path = row.split(b"\t", 1)
                if meta.startswith(b"160000 "):
                    linked_source = True
                    break
                if meta.startswith(b"120000 "):
                    link = package / os.fsdecode(path)
                    dest = link.resolve(strict=True)
                    if (not dest.is_relative_to(package.resolve()) or not dest.is_file() or
                            link.suffix in {".lean", ".py"} or dest.suffix in {".lean", ".py"}):
                        linked_source = True
                        break
            if not linked_source:
                accepted.add(entry)
        except (OSError, ValueError, KeyError, TypeError, RuntimeError, subprocess.CalledProcessError):
            # Unverifiable dependency remains a dirty-tree issue below.
            continue
    return accepted


def _worktree_dirtiness(
    commit_sha: str,
    root: Path = ROOT,
    *,
    ignore_paths: set[Path] | None = None,
    reuse_package_build: bool = False,
) -> list[str]:
    """Return reasons why `root` does not cleanly match `commit_sha` on disk."""
    ignored = {p.resolve() for p in (ignore_paths or set())}
    issues: list[str] = []
    head_proc = subprocess.run(
        ["git", "rev-parse", "--verify", "HEAD"],
        cwd=root,
        capture_output=True,
        text=True,
        check=False,
    )
    if head_proc.returncode != 0:
        issues.append("Unable to resolve repository HEAD")
        return issues
    head_sha = head_proc.stdout.strip()
    if head_sha != commit_sha:
        issues.append(f"HEAD ({head_sha[:10]}) != audited commit ({commit_sha[:10]})")

    raw = subprocess.check_output(
        ["git", "status", "--porcelain=v1", "-z", "--untracked-files=all"],
        cwd=root,
    )
    tokens = raw.split(b"\x00")
    i = 0
    while i < len(tokens):
        tok = tokens[i]
        i += 1
        if not tok:
            continue
        status = tok[:2].decode("ascii", errors="replace")
        rel = tok[3:].decode("utf-8", errors="replace")
        if status[0] in ("R", "C") or status[1] in ("R", "C"):
            if i < len(tokens):
                i += 1
        if status == "??":
            path = root / rel
            if path.suffix == ".json" and not path.is_symlink() and path.resolve() in ignored:
                continue
            issues.append(f"{rel} (untracked file in working tree)")
        else:
            issues.append(f"{rel} (working tree status {status.strip()!r})")

    # `git status` honours index flags (`--assume-unchanged` / `--skip-worktree`),
    # so hidden working-tree edits on tracked dependencies must be detected separately.
    flagged = subprocess.check_output(["git", "ls-files", "-v", "-z"], cwd=root)
    for entry in flagged.split(b"\x00"):
        if not entry or len(entry) < 3:
            continue
        tag = chr(entry[0])
        if tag.islower() or tag == "S":
            rel = entry[2:].decode("utf-8", errors="replace")
            issues.append(f"{rel} (git index flag {tag!r})")

    # Ignored sources can supply imports missing from the audited commit.
    # Neither a Lean nor a Python input may double as an evidence exemption.
    ignored_sources = subprocess.check_output(
        ["git", "ls-files", "--others", "--ignored", "--exclude-standard", "-z",
         "--", "*.lean", "*.py"],
        cwd=root,
    )
    ignored_entries = [os.fsdecode(entry) for entry in ignored_sources.split(b"\x00") if entry]
    verified_packages = (_verified_locked_package_directories(root, commit_sha, ignored_entries)
                         if reuse_package_build else set())
    for rel in ignored_entries:
        if rel in verified_packages:
            continue
        kind = "Lean" if rel.endswith(".lean") else "Python"
        issues.append(f"{rel} (ignored untracked {kind} file in working tree)")
    return issues


def assert_worktree_matches_commit_cleanly(
    commit_sha: str,
    root: Path = ROOT,
    *,
    ignore_paths: set[Path] | None = None,
) -> None:
    """Fail closed if HEAD or any tracked/untracked file in `root` diverges from `commit_sha`."""
    issues = _worktree_dirtiness(commit_sha, root=root, ignore_paths=ignore_paths)
    if issues:
        raise RuntimeError(
            "Working tree diverges from audited Git tree ref:\n  " + "\n  ".join(issues)
        )


@contextmanager
def isolated_commit_workspace(
    snapshot: TreeSnapshot,
    root: Path = ROOT,
    *,
    ignore_paths: set[Path] | None = None,
    reuse_package_build: bool = False,
) -> Iterator[Path]:
    """Yield an execution root guaranteed to match `snapshot.commit_sha` hermetically.

    Reuses `root` only when `HEAD == snapshot.commit_sha` and the working tree has zero
    modifications, index-flagged entries (`--assume-unchanged` / `--skip-worktree`),
    ignored Lean or Python sources, or extraneous untracked files;
    otherwise materializes a fresh checkout of `snapshot.commit_sha` via `git archive`
    with isolated build cache and import paths.
    """
    issues = _worktree_dirtiness(snapshot.commit_sha, root=root, ignore_paths=ignore_paths, reuse_package_build=reuse_package_build)
    if not issues:
        yield root
        return
    with tempfile.TemporaryDirectory(prefix="cnlaw-fixed-tree-") as tmp:
        tmp_path = Path(tmp)
        tar_path = tmp_path / "tree.tar"
        work_dir = tmp_path / "work"
        work_dir.mkdir()
        subprocess.run(
            ["git", "-c", "core.autocrlf=false", "archive", "--format=tar",
             f"--output={tar_path}", snapshot.commit_sha],
            cwd=root,
            check=True,
        )
        with tarfile.open(tar_path, "r:") as tf:
            try:
                tf.extractall(work_dir, filter="data")
            except TypeError:
                tf.extractall(work_dir)
        tar_path.unlink(missing_ok=True)
        print(
            f"[isolated fixed-tree] Materialized checkout of {snapshot.commit_sha[:10]} "
            f"({len(issues)} working-tree difference(s) from audited ref).",
            flush=True,
        )
        yield work_dir


def verify_default_unit_test_discovery(
    plan: CoveragePlan,
    root: Path = ROOT,
    *,
    exec_root: Path | None = None,
    pending_only: bool = False,
) -> dict[str, int]:
    """Compare fixed-tree default unit test files against live unittest discovery (run_regressions.py).

    Live `unittest.TestLoader().discover()` is authoritative for whether a `test_*.py` file
    actually produces test cases (supporting `runTest`, inherited `TestCase` subclasses, and
    `load_tests`), while still failing closed on 0-case files, invalid filenames, and loader errors.
    """
    assert_all_classified(plan, allow_zero_case_for_live_discovery=True)
    if exec_root is None:
        assert_worktree_matches_commit_cleanly(plan.snapshot.commit_sha, root=root)
        run_root = root
    else:
        run_root = exec_root
    # Only the core job installs every test dependency. Other jobs need to
    # resolve statically inconclusive files, without importing unrelated suites.
    files = plan.zero_case_tests if pending_only else plan.default_unit_tests
    patterns = [Path(p).name for p in files] if pending_only else ["test*.py"]
    probe = (
        "import json, sys, unittest\n"
        "from pathlib import Path\n"
        "root = Path(sys.argv[1]).resolve()\n"
        "sys.path.insert(0, str(root))\n"
        "def iter_cases(s):\n"
        "    for item in s:\n"
        "        if isinstance(item, unittest.TestSuite):\n"
        "            yield from iter_cases(item)\n"
        "        else:\n"
        "            yield item\n"
        "class TrackingLoader(unittest.TestLoader):\n"
        "    def __init__(self):\n"
        "        super().__init__()\n"
        "        self.counts = {}\n"
        "    def loadTestsFromModule(self, module, *args, **kwargs):\n"
        "        suite = super().loadTestsFromModule(module, *args, **kwargs)\n"
        "        mod_file = getattr(module, '__file__', None)\n"
        "        if mod_file:\n"
        "            rel = Path(mod_file).resolve().relative_to(root).as_posix()\n"
        "            n = sum(1 for t in iter_cases(suite) if t.__class__.__module__ != 'unittest.loader')\n"
        "            self.counts[rel] = self.counts.get(rel, 0) + n\n"
        "        return suite\n"
        "loader = TrackingLoader()\n"
        "for pattern in sys.argv[2:]:\n"
        "    loader.discover(str(root / 'scripts/tests'), pattern=pattern)\n"
        "print(json.dumps({'errors': list(loader.errors), 'counts': loader.counts}))\n"
    )
    with tempfile.TemporaryDirectory() as tmp:
        proc = subprocess.run(
            [sys.executable, "-B", "-c", probe, str(run_root), *patterns],
            cwd=run_root,
            env=_sanitized_subprocess_env(bytecode_dir=tmp),
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
        )
    if proc.returncode != 0:
        raise RuntimeError(
            f"unittest discovery probe failed ({proc.returncode}):\n{proc.stdout}\n{proc.stderr}"
        )
    payload = json.loads(proc.stdout)
    loader_errors = payload.get("errors", [])
    if loader_errors:
        raise RuntimeError("unittest discovery reported import/load errors:\n  " + "\n  ".join(loader_errors))
    discovered: dict[str, int] = {
        k: int(v) for k, v in payload.get("counts", {}).items() if int(v) > 0
    }
    expected = {
        rel_path
        for rel_path in files
        if Path(rel_path).name != "__init__.py" and rel_path not in ZERO_CASE_TEST_EXEMPTIONS
    }
    discovered_files = set(discovered)
    missing = sorted(expected - discovered_files)
    unexpected = sorted(discovered_files - expected)
    issues: list[str] = []
    if missing:
        issues.append(
            "Fixed-tree test files produced 0 cases under unittest discovery:\n  "
            + "\n  ".join(missing)
        )
    if unexpected:
        issues.append(
            "unittest discovery found test files absent from fixed-tree default_unit_tests:\n  "
            + "\n  ".join(unexpected)
        )
    if issues:
        raise RuntimeError("\n".join(issues))
    total_cases = sum(discovered.values())
    print(
        f"Verified unittest discovery parity: {len(discovered)}/{len(expected)} fixed-tree test files "
        f"({total_cases} discovered test cases, 0 loader errors)."
    )
    return discovered


def _use_native_lake() -> bool:
    return shutil.which("lake") is not None


def _run_lake(
    lake_args: list[str],
    *,
    cwd: Path = ROOT,
    input_text: str | None = None,
    display_output: bool = True,
) -> str:
    if _use_native_lake():
        cmd = ["lake", *lake_args]
    else:
        # The WSL launcher starts in the main checkout. Explicitly enter the
        # audited checkout even when the host subprocess already uses cwd.
        project = shlex.quote(lean_file_path(cwd.resolve()))
        cmd = lean_cmd(f"cd {project} && {shlex.join(['lake', *lake_args])}")
    print(f"+ {' '.join(cmd)}", flush=True)
    proc = subprocess.run(
        cmd,
        cwd=cwd,
        env=_sanitized_subprocess_env(),
        input=input_text,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    if display_output or proc.returncode != 0:
        print(proc.stdout, end="" if proc.stdout.endswith("\n") else "\n")
    if proc.returncode != 0:
        raise RuntimeError(f"Command failed with exit code {proc.returncode}: {' '.join(cmd)}")
    return proc.stdout


def _lean_root_arg(path: Path) -> str:
    if _use_native_lake():
        return path.as_posix()
    return lean_file_path(path)


def check_independent_purity(plan: CoveragePlan, root: Path = ROOT) -> None:
    entries: list[tuple[str, str]] = [
        (rel_path, plan.independent_blobs[mod])
        for mod, rel_path in sorted(plan.independent_norm_verify.items(), key=lambda kv: kv[1])
    ]
    for rel_path in (*PILOT_PATHS, *REGRESSION_RUNNERS, "tests/fixtures/review-proof/CnLaw/Fixture.lean"):
        if rel_path in plan.exemptions:
            entries.append((rel_path, plan.exemptions[rel_path]["blob_sha"]))
    sorry_pat = re.compile(r"\b(sorry|admit|native_decide)\b")
    axiom_pat = re.compile(r"(?:^|\s)(?:(?:private|protected|noncomputable|@\[[^\]]*\])\s+)*axiom\s+")
    bad: list[str] = []
    for rel_path, blob_sha in entries:
        cleaned = strip_lean_comments_and_strings(_blob_text(blob_sha, root))
        if sorry_pat.search(cleaned):
            bad.append(f"{rel_path}: contains sorry/admit/native_decide")
        if axiom_pat.search(cleaned):
            bad.append(f"{rel_path}: contains custom axiom declaration")
    if bad:
        raise RuntimeError("Independent-layer purity check failed:\n  " + "\n  ".join(bad))
    print(
        f"Verified independent-layer purity across {len(entries)} fixed-tree Lean files "
        "(0 sorry/admit/native_decide, 0 custom axiom declarations)."
    )


def assert_worktree_matches_blobs(
    rel_to_blob: dict[str, str],
    root: Path = ROOT,
) -> None:
    """Fail closed if compiled files on disk diverge from the fixed Git tree being audited."""
    mismatched: list[str] = []
    for rel_path, expected_blob in sorted(rel_to_blob.items()):
        disk_path = root / rel_path
        if not disk_path.is_file():
            mismatched.append(f"{rel_path} (missing on disk)")
            continue
        actual_blob = subprocess.check_output(
            ["git", "hash-object", str(disk_path)],
            cwd=root,
            text=True,
        ).strip()
        if actual_blob != expected_blob:
            mismatched.append(f"{rel_path} (disk {actual_blob[:10]} != tree {expected_blob[:10]})")
    if mismatched:
        raise RuntimeError(
            "Working tree diverges from audited Git tree ref:\n  " + "\n  ".join(mismatched)
        )


def build_independent_targets(
    plan: CoveragePlan,
    root: Path = ROOT,
    *,
    layer: str = "all",
    exec_root: Path | None = None,
    local_verified_cache: bool = False,
) -> dict[str, dict[str, str]]:
    selected = plan.independent_modules_for_layer(layer)
    modules = sorted(selected)
    if not modules:
        raise RuntimeError(f"No independent-layer Lean modules discovered for layer {layer!r}.")
    if exec_root is None:
        assert_worktree_matches_commit_cleanly(plan.snapshot.commit_sha, root=root)
        run_root = root
    else:
        run_root = exec_root
    if local_verified_cache:
        _run_lake(["--no-cache", "build", *modules], cwd=run_root)
        _run_lake(["--no-build", "--no-cache", "--rehash", "build", *modules], cwd=run_root)
    else:
        _run_lake(["build", *modules], cwd=run_root)
    return {
        mod: {
            "path": selected[mod],
            "blob_sha": plan.independent_blobs[mod],
            "layer": plan.independent_layers[mod],
            "status": "passed",
        }
        for mod in modules
    }


def _independent_import_batches(modules: list[str], root: Path) -> list[list[str]]:
    # Reuse the ordinary independent audit's source-aware batching, including
    # any registered native compiler executable with a root-level main.
    ordered = sorted(modules)
    sources = {mod: (root / Path(*mod.split(".")).with_suffix(".lean")).read_text(encoding="utf8")
               for mod in ordered}
    return import_batches(ordered, sources)


def collect_independent_theorems(
    modules: list[str],
    root: Path = ROOT,
    *,
    require_nonempty: bool = True,
) -> list[dict[str, str]]:
    _run_lake(["build", "CnLawNormVerify.Inventory"], cwd=root, display_output=False)
    seen: set[str] = set()
    theorems: list[dict[str, str]] = []
    for batch in _independent_import_batches(modules, root):
        for record in _collect_inventory_batch(batch, root):
            name = record["name"]
            if name in seen:
                raise RuntimeError(f"Duplicate theorem record: {name}")
            seen.add(name)
            theorems.append(record)
    if require_nonempty and not theorems:
        raise RuntimeError("Independent-layer inventory found 0 public theorems.")
    return theorems


def _collect_inventory_batch(sorted_mods: list[str], root: Path) -> list[dict[str, str]]:
    imports = "\n".join(f"import {mod}" for mod in sorted_mods)
    if "CnLawNormVerify.Inventory" not in sorted_mods:
        imports += "\nimport CnLawNormVerify.Inventory"
    mod_array = "#[" + ", ".join(f"`{mod}" for mod in sorted_mods) + "]"
    root_literal = json.dumps(_lean_root_arg(root), ensure_ascii=False)
    source = (
        f"{imports}\n\n"
        "open Lean Elab Command\n"
        f"run_cmd CnLawAudit.collectModuleTheorems {root_literal} {mod_array}\n"
    )
    output = _run_lake(["env", "lean", "--stdin"], cwd=root, input_text=source, display_output=False)
    try:
        payload = json.loads(output)
    except json.JSONDecodeError as error:
        raise RuntimeError(f"collectModuleTheorems returned malformed JSON:\n{output[:400]}") from error
    if not isinstance(payload, dict) or not isinstance(payload.get("theorems"), list):
        raise RuntimeError(f"Invalid collectModuleTheorems payload: {payload!r}")
    returned_mods = payload.get("modules")
    if not isinstance(returned_mods, list) or set(returned_mods) != set(sorted_mods):
        raise RuntimeError(
            f"collectModuleTheorems module mismatch: expected {sorted_mods!r}, got {returned_mods!r}"
        )
    theorems: list[dict[str, str]] = []
    for record in payload["theorems"]:
        if (
            not isinstance(record, dict)
            or not isinstance(record.get("name"), str)
            or not record["name"]
            or record.get("module") not in set(sorted_mods)
        ):
            raise RuntimeError(f"Invalid theorem record: {record!r}")
        name = record["name"]
        # Older --ref snapshots expose only the canonical name.
        print_name = record.get("print_name", name)
        if not isinstance(print_name, str) or not print_name:
            raise RuntimeError(f"Invalid theorem print name: {record!r}")
        theorems.append({"name": name, "print_name": print_name, "module": record["module"]})
    kernel_audited = payload.get("kernel_audited_theorem_constants")
    extra_msg = (
        f" (all {kernel_audited} compiled theorem constants kernel-checked via Lean.collectAxioms)"
        if isinstance(kernel_audited, int)
        else ""
    )
    print(
        f"Verified independent-layer native inventory: {len(theorems)} explicit public theorems "
        f"across {len(sorted_mods)} modules{extra_msg}."
    )
    return theorems


def audit_independent_axioms(
    plan: CoveragePlan,
    theorems: list[dict[str, str]],
    root: Path = ROOT,
) -> dict[str, dict[str, str]]:
    if not theorems:
        print("Verified independent-layer kernel axiom allowlist: 0 explicit public theorems in selected layer.")
        return {}
    theorem_mods = {item["module"] for item in theorems}
    for batch in _independent_import_batches(list(theorem_mods), root):
        selected = [item for item in theorems if item["module"] in batch]
        lines = [f"import {mod}" for mod in batch]
        lines.append("")
        for item in sorted(selected, key=lambda rec: rec["name"]):
            lines.append(f"#print axioms {item['print_name']}")
        source = "\n".join(lines) + "\n"
        audit_out = _run_lake(["env", "lean", "--stdin"], cwd=root, input_text=source, display_output=False)
        verify_axiom_output_allowlist(audit_out, {item["name"] for item in selected})
    print(
        f"Verified independent-layer kernel axiom allowlist {{propext, Classical.choice, Quot.sound}} "
        f"for all {len(theorems)} public theorems."
    )
    return {
        item["name"]: {
            "module": item["module"],
            "path": plan.independent_norm_verify[item["module"]],
            "blob_sha": plan.independent_blobs[item["module"]],
            "status": "passed",
        }
        for item in sorted(theorems, key=lambda rec: rec["name"])
    }


def changed_paths_since(base: str, head: str = "HEAD", root: Path = ROOT) -> list[str]:
    raw = subprocess.check_output(
        ["git", "diff", "--name-only", "--no-renames", "-z", "--diff-filter=ACDMRT", base, head],
        cwd=root,
    )
    return sorted({p for p in raw.decode("utf-8").split("\x00") if p})


def select_explicit_e2e_tests(
    plan: CoveragePlan,
    *,
    changed_paths: list[str] | None = None,
    run_all: bool = False,
) -> dict[str, dict[str, object]]:
    selected: dict[str, dict[str, object]] = {}
    for rel_path, spec in sorted(plan.explicit_e2e_tests.items()):
        globs = tuple(spec["trigger_globs"])  # type: ignore[arg-type]
        if run_all:
            selected[rel_path] = {
                "should_run": True,
                "matched_paths": ["*"],
                "reason": "explicit --run-all-explicit",
            }
        elif changed_paths is None:
            selected[rel_path] = {
                "should_run": False,
                "matched_paths": [],
                "reason": "no comparison base supplied (--no-base); trigger evaluation skipped",
            }
        else:
            matched = [
                changed for changed in changed_paths
                if any(fnmatch.fnmatch(changed, pattern) for pattern in globs)
            ]
            selected[rel_path] = {
                "should_run": bool(matched),
                "matched_paths": matched,
                "reason": (
                    f"triggered by {', '.join(matched)}"
                    if matched
                    else "trigger paths untouched"
                ),
            }
    return selected


def _run_structured_unittest_file(test_path: Path, root: Path) -> dict[str, int]:
    """Execute a unittest test file in an isolated subprocess and return exact run/skip/failure counts."""
    runner = (
        "import importlib.util, json, sys, unittest\n"
        "from pathlib import Path\n"
        "test_file = Path(sys.argv[1]).resolve()\n"
        "out_file = Path(sys.argv[2]).resolve()\n"
        "root = Path(sys.argv[3]).resolve()\n"
        "sys.path.insert(0, str(root))\n"
        "sys.path.insert(0, str(test_file.parent))\n"
        "spec = importlib.util.spec_from_file_location('_cnlaw_explicit_e2e', test_file)\n"
        "if spec is None or spec.loader is None:\n"
        "    raise RuntimeError(f'Unable to load test module: {test_file}')\n"
        "mod = importlib.util.module_from_spec(spec)\n"
        "spec.loader.exec_module(mod)\n"
        "suite = unittest.TestLoader().loadTestsFromModule(mod)\n"
        "result = unittest.TextTestRunner(verbosity=2).run(suite)\n"
        "skipped = len(result.skipped)\n"
        "summary = {\n"
        "    'tests_run': result.testsRun,\n"
        "    'executed': max(0, result.testsRun - skipped),\n"
        "    'skipped': skipped,\n"
        "    'failures': len(result.failures),\n"
        "    'errors': len(result.errors),\n"
        "    'unexpected_successes': len(result.unexpectedSuccesses),\n"
        "}\n"
        "out_file.write_text(json.dumps(summary), encoding='utf-8')\n"
        "raise SystemExit(0 if result.wasSuccessful() else 1)\n"
    )
    with tempfile.TemporaryDirectory() as tmp:
        out_path = Path(tmp) / "e2e_result.json"
        cmd = [sys.executable, "-B", "-c", runner, str(test_path), str(out_path), str(root)]
        print(f"+ {sys.executable} {test_path.relative_to(root).as_posix()} (structured unittest)", flush=True)
        proc = subprocess.run(cmd, cwd=root, env=_sanitized_subprocess_env(bytecode_dir=tmp))
        if not out_path.is_file():
            raise RuntimeError(
                f"Explicit E2E test exited ({proc.returncode}) without producing a unittest result summary: {test_path}"
            )
        summary = json.loads(out_path.read_text(encoding="utf-8"))
        summary["returncode"] = proc.returncode
        return {k: int(v) for k, v in summary.items()}


def run_explicit_e2e_tests(
    plan: CoveragePlan,
    selection: dict[str, dict[str, object]],
    root: Path = ROOT,
    *,
    exec_root: Path | None = None,
) -> dict[str, dict[str, object]]:
    results: dict[str, dict[str, object]] = {}
    any_to_run = any(bool(selection[rel_path]["should_run"]) for rel_path in plan.explicit_e2e_tests)
    if any_to_run:
        if exec_root is None:
            assert_worktree_matches_commit_cleanly(plan.snapshot.commit_sha, root=root)
            run_root = root
        else:
            run_root = exec_root
    else:
        run_root = exec_root or root
    for rel_path, spec in sorted(plan.explicit_e2e_tests.items()):
        decision = selection[rel_path]
        entry: dict[str, object] = {
            "commit_sha": plan.snapshot.commit_sha,
            "blob_sha": spec["blob_sha"],
            "trigger_globs": list(spec["trigger_globs"]),  # type: ignore[arg-type]
            "matched_paths": list(decision["matched_paths"]),  # type: ignore[arg-type]
            "reason": decision["reason"],
        }
        if not decision["should_run"]:
            entry["status"] = "not_run"
            print(f"EXPLICIT E2E [not_run] {rel_path}: {decision['reason']}")
        else:
            summary = _run_structured_unittest_file(run_root / rel_path, run_root)
            entry.update({
                "tests_run": summary["tests_run"],
                "executed": summary["executed"],
                "skipped": summary["skipped"],
                "failures": summary["failures"],
                "errors": summary["errors"],
                "unexpected_successes": summary["unexpected_successes"],
            })
            if (
                summary["returncode"] != 0
                or summary["failures"] > 0
                or summary["errors"] > 0
                or summary["unexpected_successes"] > 0
            ):
                entry["status"] = "failed"
                raise RuntimeError(
                    f"Explicit E2E test failed (rc={summary['returncode']}, "
                    f"failures={summary['failures']}, errors={summary['errors']}): {rel_path}"
                )
            if summary["tests_run"] == 0 or summary["executed"] == 0 or summary["skipped"] > 0:
                entry["status"] = "skipped"
                raise RuntimeError(
                    f"Triggered explicit E2E test did not execute all required cases "
                    f"(executed={summary['executed']}, skipped={summary['skipped']}, "
                    f"tests_run={summary['tests_run']}): {rel_path}"
                )
            entry["status"] = "passed"
            print(
                f"EXPLICIT E2E [passed] {rel_path} "
                f"(executed={summary['executed']}, skipped={summary['skipped']}): {decision['reason']}"
            )
        results[rel_path] = entry
    return results


def build_evidence_record(
    plan: CoveragePlan,
    *,
    built_targets: dict[str, dict[str, str]],
    audited_theorems: dict[str, dict[str, str]],
    explicit_tests: dict[str, dict[str, object]],
    layer: str = "all",
) -> dict[str, object]:
    return {
        "schema": "cnlaw.verification_coverage.v1",
        "commit_sha": plan.snapshot.commit_sha,
        "tree_oid": plan.snapshot.tree_oid,
        "layer": layer,
        "counts": {
            "core_cnlaw": len(plan.core_cnlaw),
            "national_src": len(plan.national_src),
            "independent_norm_verify": len(plan.independent_modules_for_layer(layer)),
            "judgment_replays": len(plan.judgment_replays),
            "draft_replays": len(plan.draft_replays),
            "exemptions": len(plan.exemptions),
            "default_unit_tests": len(plan.default_unit_tests),
            "explicit_e2e_tests": len(plan.explicit_e2e_tests),
            "independent_public_theorems": len(audited_theorems),
        },
        "built_targets": built_targets,
        "audited_theorems": audited_theorems,
        "explicit_tests": explicit_tests,
        "exemptions": plan.exemptions,
    }


def verify_evidence_record(
    evidence: dict[str, object],
    plan: CoveragePlan,
    expected_theorems: dict[str, str],
    *,
    required_e2e: set[str] | None = None,
    layer: str = "all",
) -> None:
    """Fail closed if evidence is stale, missing targets/theorems, swapped, or skips triggered E2E."""
    assert_all_classified(plan)
    errors: list[str] = []

    if evidence.get("schema") != "cnlaw.verification_coverage.v1":
        errors.append(f"Unsupported evidence schema: {evidence.get('schema')!r}")

    ev_commit = evidence.get("commit_sha")
    ev_tree = evidence.get("tree_oid")
    if ev_commit != plan.snapshot.commit_sha:
        errors.append(
            f"Stale evidence commit_sha: recorded {ev_commit!r}, expected {plan.snapshot.commit_sha!r}"
        )
    if ev_tree != plan.snapshot.tree_oid:
        errors.append(
            f"Stale evidence tree_oid: recorded {ev_tree!r}, expected {plan.snapshot.tree_oid!r}"
        )
    if "layer" not in evidence or evidence.get("layer") != layer:
        errors.append(
            f"Evidence layer mismatch: recorded {evidence.get('layer')!r}, expected {layer!r}"
        )

    built = evidence.get("built_targets")
    if not isinstance(built, dict):
        errors.append("Evidence missing dict 'built_targets'")
    else:
        expected_mods = set(plan.independent_modules_for_layer(layer))
        actual_mods = set(built)
        missing_mods = sorted(expected_mods - actual_mods)
        extra_mods = sorted(actual_mods - expected_mods)
        if missing_mods:
            errors.append(f"Missing built targets: {missing_mods}")
        if extra_mods:
            errors.append(f"Unexpected built targets: {extra_mods}")
        for mod in sorted(expected_mods & actual_mods):
            rec = built[mod]
            if not isinstance(rec, dict) or rec.get("status") != "passed":
                errors.append(f"Build target not passed: {mod} ({rec!r})")
                continue
            if rec.get("path") != plan.independent_norm_verify[mod]:
                errors.append(
                    f"Build target path mismatch for {mod}: recorded {rec.get('path')!r}, "
                    f"expected {plan.independent_norm_verify[mod]!r}"
                )
            if rec.get("layer") != plan.independent_layers[mod]:
                errors.append(
                    f"Build target layer mismatch for {mod}: recorded {rec.get('layer')!r}, "
                    f"expected {plan.independent_layers[mod]!r}"
                )
            if rec.get("blob_sha") != plan.independent_blobs[mod]:
                errors.append(
                    f"Stale build target blob_sha for {mod}: recorded {rec.get('blob_sha')!r}, "
                    f"expected {plan.independent_blobs[mod]!r}"
                )

    audited = evidence.get("audited_theorems")
    if not isinstance(audited, dict):
        errors.append("Evidence missing dict 'audited_theorems'")
    else:
        expected_names = set(expected_theorems)
        actual_names = set(audited)
        missing_thms = sorted(expected_names - actual_names)
        extra_thms = sorted(actual_names - expected_names)
        if missing_thms:
            errors.append(f"Missing audited theorems: {missing_thms}")
        if extra_thms:
            errors.append(f"Unexpected audited theorems: {extra_thms}")
        for name in sorted(expected_names & actual_names):
            rec = audited[name]
            expected_mod = expected_theorems[name]
            expected_path = plan.independent_norm_verify.get(expected_mod)
            expected_blob = plan.independent_blobs.get(expected_mod)
            if not isinstance(rec, dict) or rec.get("status") != "passed":
                errors.append(f"Audited theorem not passed: {name} ({rec!r})")
                continue
            if rec.get("module") != expected_mod:
                errors.append(
                    f"Audited theorem module mismatch for {name}: recorded {rec.get('module')!r}, "
                    f"expected {expected_mod!r}"
                )
            if expected_path is not None and rec.get("path") != expected_path:
                errors.append(
                    f"Audited theorem path mismatch for {name}: recorded {rec.get('path')!r}, "
                    f"expected {expected_path!r}"
                )
            if expected_blob is not None and rec.get("blob_sha") != expected_blob:
                errors.append(
                    f"Stale audited theorem blob_sha for {name}: recorded {rec.get('blob_sha')!r}, "
                    f"expected {expected_blob!r}"
                )

    explicit = evidence.get("explicit_tests")
    if not isinstance(explicit, dict):
        errors.append("Evidence missing dict 'explicit_tests'")
    else:
        expected_tests = set(plan.explicit_e2e_tests)
        actual_tests = set(explicit)
        if expected_tests != actual_tests:
            missing_t = sorted(expected_tests - actual_tests)
            extra_t = sorted(actual_tests - expected_tests)
            if missing_t:
                errors.append(f"Missing explicit test entries: {missing_t}")
            if extra_t:
                errors.append(f"Unexpected explicit test entries: {extra_t}")
        for rel_path in sorted(expected_tests & actual_tests):
            rec = explicit[rel_path]
            if not isinstance(rec, dict) or rec.get("status") not in {"passed", "not_run", "exempt"}:
                errors.append(f"Invalid explicit test status for {rel_path}: {rec!r}")
                continue
            if rec.get("commit_sha") != plan.snapshot.commit_sha:
                errors.append(
                    f"Stale explicit test commit_sha for {rel_path}: recorded {rec.get('commit_sha')!r}, "
                    f"expected {plan.snapshot.commit_sha!r}"
                )
            if rec.get("blob_sha") != plan.explicit_e2e_tests[rel_path]["blob_sha"]:
                errors.append(
                    f"Stale explicit test blob_sha for {rel_path}: recorded {rec.get('blob_sha')!r}, "
                    f"expected {plan.explicit_e2e_tests[rel_path]['blob_sha']!r}"
                )
            expected_globs = list(plan.explicit_e2e_tests[rel_path]["trigger_globs"])  # type: ignore[arg-type]
            if rec.get("trigger_globs") != expected_globs:
                errors.append(
                    f"Explicit test trigger_globs mismatch for {rel_path}: recorded {rec.get('trigger_globs')!r}, "
                    f"expected {expected_globs!r}"
                )
            if required_e2e and rel_path in required_e2e and rec.get("status") != "passed":
                errors.append(
                    f"Triggered explicit E2E test must have status 'passed': {rel_path} "
                    f"(got {rec.get('status')!r})"
                )
            if rec.get("status") == "passed":
                executed = rec.get("executed")
                tests_run = rec.get("tests_run")
                skipped = rec.get("skipped")
                failures = rec.get("failures")
                err_count = rec.get("errors")
                unexpected_successes = rec.get("unexpected_successes")
                if (
                    type(executed) is not int
                    or type(tests_run) is not int
                    or type(skipped) is not int
                    or type(failures) is not int
                    or type(err_count) is not int
                    or type(unexpected_successes) is not int
                    or executed < 1
                    or skipped != 0
                    or failures != 0
                    or err_count != 0
                    or unexpected_successes != 0
                    or tests_run != executed
                ):
                    errors.append(
                        f"Passed explicit E2E test lacks full unskipped execution counts for {rel_path}: "
                        f"tests_run={tests_run!r}, executed={executed!r}, skipped={skipped!r}, "
                        f"failures={failures!r}, errors={err_count!r}, "
                        f"unexpected_successes={unexpected_successes!r}"
                    )

    expected_counts = {
        "core_cnlaw": len(plan.core_cnlaw),
        "national_src": len(plan.national_src),
        "independent_norm_verify": len(plan.independent_modules_for_layer(layer)),
        "judgment_replays": len(plan.judgment_replays),
        "draft_replays": len(plan.draft_replays),
        "exemptions": len(plan.exemptions),
        "default_unit_tests": len(plan.default_unit_tests),
        "explicit_e2e_tests": len(plan.explicit_e2e_tests),
        "independent_public_theorems": len(expected_theorems),
    }
    ev_counts = evidence.get("counts")
    if (
        not isinstance(ev_counts, dict)
        or not all(type(v) is int for v in ev_counts.values())
        or ev_counts != expected_counts
    ):
        errors.append(
            f"Evidence counts mismatch: recorded {ev_counts!r}, expected {expected_counts!r}"
        )
    if evidence.get("exemptions") != plan.exemptions:
        errors.append("Evidence exemptions differ from fixed-tree documented exemptions")

    if errors:
        raise RuntimeError("Verification coverage evidence check failed:\n  " + "\n  ".join(errors))


def _reviewed_same_run_package_build(snapshot: TreeSnapshot, root: Path) -> bool:
    """Only an official reviewed manual same-job proof lane may opt in.

    The caller runs the original ordinary build first. Local/other invocations
    cannot silently accept a pre-existing package build of unknown provenance.
    """
    import legacy_import_baseline as baseline
    env = os.environ
    if (env.get("GITHUB_ACTIONS") != "true" or env.get("GITHUB_EVENT_NAME") != "workflow_dispatch" or
            env.get("GITHUB_SHA") != snapshot.commit_sha or not baseline.official_ci_root(root, env)):
        return False
    try:
        context = baseline.context_for_run(root, env)
        return bool(context and context.get("candidate") == snapshot.commit_sha and baseline.verify_context(context, env) == context)
    except (OSError, ValueError, TypeError, KeyError, subprocess.CalledProcessError):
        return False


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ref", default="HEAD", help="Git commit/tree ref to classify (default: HEAD)")
    parser.add_argument(
        "--check-classification",
        action="store_true",
        help="Verify fixed-tree classification and zero unclassified Lean/test files without invoking Lean",
    )
    parser.add_argument(
        "--check-test-discovery",
        action="store_true",
        help="Compare fixed-tree default unit test files file-by-file against live unittest discovery",
    )
    parser.add_argument(
        "--audit-independent",
        action="store_true",
        help="Build independent-layer modules (including Pairing) and kernel-audit all public theorems via #print axioms whitelist",
    )
    parser.add_argument(
        "--layer",
        choices=("all", "core", "national"),
        default="all",
        help="Independent-layer partition to build and audit (core excludes full-CnLawNational tools; national checks those tools)",
    )
    parser.add_argument(
        "--run-triggered",
        action="store_true",
        help="Run opt-in explicit E2E tests whose trigger paths changed since --base",
    )
    parser.add_argument(
        "--run-all-explicit",
        action="store_true",
        help="Run all opt-in explicit E2E tests unconditionally",
    )
    baseline = parser.add_mutually_exclusive_group()
    baseline.add_argument("--base", help="Base Git ref for trigger path detection")
    baseline.add_argument("--no-base", action="store_true", help="Mark explicit E2E triggers as unevaluated")
    parser.add_argument("--write-evidence", type=Path, help="Write structured JSON evidence record to this path")
    parser.add_argument(
        "--verify-evidence",
        type=Path,
        help=(
            "Verify a JSON evidence record against --ref: checks commit/tree/blob/path/layer/counts/statuses "
            "and rebuilds targets to recompute the expected theorem inventory; does NOT re-run #print axioms "
            "unless --audit-independent is also passed, nor explicit E2E tests unless "
            "--run-triggered/--run-all-explicit is also passed"
        ),
    )
    parser.add_argument("--reuse-local-package-build", action="store_true",
                        help="reuse only verified same-job package builds after the official reviewed National proof stage")
    args = parser.parse_args(argv)
    if args.write_evidence and not args.audit_independent:
        parser.error("--write-evidence requires --audit-independent")

    snapshot = git_tree_snapshot(args.ref, ROOT)
    plan = classify_tree(snapshot, ROOT)
    needs_execution = bool(
        args.check_test_discovery
        or args.audit_independent
        or args.verify_evidence
        or args.run_triggered
        or args.run_all_explicit
    )
    assert_all_classified(plan, allow_zero_case_for_live_discovery=needs_execution)
    print(
        f"Fixed-tree classification passed ({snapshot.commit_sha[:10]}): "
        f"core={len(plan.core_cnlaw)}, national={len(plan.national_src)}, "
        f"independent={len(plan.independent_norm_verify)}, replays={len(plan.judgment_replays) + len(plan.draft_replays)}, "
        f"exempt={len(plan.exemptions)}, unit_tests={len(plan.default_unit_tests)}, "
        f"explicit_e2e={len(plan.explicit_e2e_tests)}, unclassified=0."
    )

    for path, info in sorted(plan.exemptions.items()):
        print(f"EXEMPT [not_run] {path}: {info['reason']} Alternative: {info['alternative_check']}")

    if not needs_execution:
        return 0

    ignore_paths: set[Path] = set()
    if args.write_evidence:
        ignore_paths.add(args.write_evidence.resolve())
    if args.verify_evidence:
        ignore_paths.add(args.verify_evidence.resolve())

    built_targets: dict[str, dict[str, str]] = {}
    audited_theorems: dict[str, dict[str, str]] = {}
    theorems_list: list[dict[str, str]] = []

    changed: list[str] | None = None
    if args.base:
        changed = changed_paths_since(args.base, args.ref, ROOT)
    selection = select_explicit_e2e_tests(
        plan,
        changed_paths=changed,
        run_all=args.run_all_explicit,
    )

    reuse_package_build = (args.reuse_local_package_build and args.audit_independent and args.layer == "national" and
                           args.no_base and not (args.run_triggered or args.run_all_explicit or args.verify_evidence or
                                                args.write_evidence or args.check_test_discovery) and
                           _reviewed_same_run_package_build(snapshot, ROOT))
    with isolated_commit_workspace(snapshot, ROOT, ignore_paths=ignore_paths, reuse_package_build=reuse_package_build) as exec_root:
        if args.check_test_discovery or plan.zero_case_tests:
            verify_default_unit_test_discovery(
                plan, ROOT, exec_root=exec_root, pending_only=not args.check_test_discovery
            )
            # Evidence validation must use the loader's verdict on this tree.
            plan = replace(plan, zero_case_tests=())

        if args.check_classification and not (
            args.audit_independent or args.run_triggered or args.run_all_explicit or args.verify_evidence
        ):
            return 0

        if args.audit_independent or args.verify_evidence:
            check_independent_purity(plan, ROOT)
            layer_modules = sorted(plan.independent_modules_for_layer(args.layer))
            built_targets = build_independent_targets(
                plan, ROOT, layer=args.layer, exec_root=exec_root,
                local_verified_cache=bool(reuse_package_build and exec_root == ROOT)
            )
            theorems_list = collect_independent_theorems(
                layer_modules,
                exec_root,
                require_nonempty=(args.layer in {"all", "core"}),
            )
            if args.audit_independent:
                audited_theorems = audit_independent_axioms(plan, theorems_list, exec_root)

        if args.run_triggered or args.run_all_explicit:
            explicit_results = run_explicit_e2e_tests(plan, selection, ROOT, exec_root=exec_root)
        else:
            explicit_results = {
                rel_path: {
                    "commit_sha": plan.snapshot.commit_sha,
                    "blob_sha": spec["blob_sha"],
                    "trigger_globs": list(spec["trigger_globs"]),  # type: ignore[arg-type]
                    "matched_paths": list(selection[rel_path]["matched_paths"]),  # type: ignore[arg-type]
                    "reason": selection[rel_path]["reason"],
                    "status": "not_run",
                }
                for rel_path, spec in sorted(plan.explicit_e2e_tests.items())
            }

    expected_theorem_map = {item["name"]: item["module"] for item in theorems_list}
    required_e2e = {
        rel_path for rel_path, decision in selection.items() if decision["should_run"]
    }

    # Verify the input before replacing any output, even if both paths alias.
    if args.verify_evidence:
        loaded = json.loads(args.verify_evidence.read_text(encoding="utf-8"))
        verify_evidence_record(
            loaded, plan, expected_theorem_map, required_e2e=required_e2e, layer=args.layer
        )
        print(f"Verified coverage evidence record against {snapshot.commit_sha[:10]}: {args.verify_evidence}.")

    if args.write_evidence:
        evidence = build_evidence_record(
            plan,
            built_targets=built_targets,
            audited_theorems=audited_theorems,
            explicit_tests=explicit_results,
            layer=args.layer,
        )
        verify_evidence_record(
            evidence, plan, expected_theorem_map, required_e2e=required_e2e, layer=args.layer
        )
        args.write_evidence.parent.mkdir(parents=True, exist_ok=True)
        args.write_evidence.write_text(
            json.dumps(evidence, indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8",
            newline="\n",
        )
        print(f"Wrote verified coverage evidence record to {args.write_evidence}.")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
