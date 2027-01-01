"""Run a required check and two isolated regression shards on one CI runner."""
from concurrent.futures import ThreadPoolExecutor
from collections import Counter
from pathlib import Path
import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
SHARDS = {"core": (0, 2), "national": (1, 3)}
sys.path.insert(0, str(ROOT / "scripts"))
from legacy_import_baseline import set_context
from lean_module_path import source_path_for_module, valid_module_name
from verification.package_artifact_cache import copy_package_artifacts, query_modules


def copy_shallow_pack(root, target, sha):
    # A depth-two Actions checkout usually consists of one pack. Copy just
    # its objects, index and shallow boundary, never config, refs, hooks,
    # alternates or credentials. Git verifies the reachable objects below.
    source = root / ".git"
    packs = source / "objects/pack"
    if (not (source / "shallow").is_file() or
            any(p.is_symlink() for p in (source, source / "objects", packs))):
        return False
    available = list(packs.glob("pack-*.pack"))
    if len(available) != 1:
        return False
    pack, = available
    files = (source / "shallow", pack, pack.with_suffix(".idx"))
    if any(file.is_symlink() or not file.is_file() for file in files):
        return False
    copies = [target / ".git" / f.relative_to(source) for f in files]
    for src, dst in zip(files, copies):
        shutil.copyfile(src, dst)
    # A partial pack or local loose objects require a normal fetch instead.
    if not subprocess.run(["git", "rev-list", "--objects", "--quiet", sha], cwd=target,
                          stderr=subprocess.DEVNULL).returncode:
        return True
    for file in copies:
        file.unlink()
    return False


def checkout(root, target, sha):
    # Independent refs, index and Lake outputs. In particular, never copy the
    # main worker's build directory while its compiler is writing to it.
    subprocess.run(["git", "init", "-q", str(target)], check=True)
    if not copy_shallow_pack(root, target, sha):
        subprocess.run(["git", "fetch", "--quiet", "--no-tags", "--depth=2",
                        str(root), sha], cwd=target, check=True)
    subprocess.run(["git", "-c", "checkout.workers=4", "checkout", "-q", "--detach", sha], cwd=target, check=True)


# These are only build hints. Never copy a root .olean that would enable
# optional tests against a stale library. Tests still run their Lake builds.
SEED_PATTERNS = (
    "CnLawNormVerify/*", "CnLaw/Kernel/*", "CnLaw/Kernel/LegalModel/*", "CnLaw/Generated/*",
    "CnLaw/Semantics/Shared/*", "CnLaw/Semantics/Constitution/*",
    "CnLaw/Generated/Constitutional/LegislationLaw2015", "CnLaw/Generated/Social/LaborContractLaw2007",
    "CnLaw/Semantics/Administrative/CivilAirDefense/Liability",
    # The Article 541 probe builds the shared deadline bridge on the core
    # runner. Seed its non-shared imports too. Lake checks every target again.
    "CnLaw/Semantics/CivilCommercial/GeneralProvisions/CivilTimeLimits",
    "CnLaw/Semantics/CivilCommercial/GeneralProvisions/StatutoryTimePeriod",
    "CnLaw/Semantics/CivilCommercial/GeneralProvisions/PrescriptionSuspensionWindow",
    "CnLaw/Semantics/CivilCommercial/Contracts/CreditorRevocation",
    "CnLaw/Semantics/CivilCommercial/Bills/BillLimitationPeriods",
    "CnLaw/Semantics/Administrative/AdministrativePenalty/Limitation",
    "CnLaw/Semantics/Procedural/CivilProcedure/RetrialApplicationWindow",
    "CnLawNational/N/Helpers", "CnLawNational/S/Helpers",
    "CnLawNational/N/Constitution/S001", "CnLawNational/S/Constitution/S001",
    "CnLawNational/N/Constitution/S001/*", "CnLawNational/S/Constitution/S001/*",
)

# These are the integration fixtures for fast verification on shard 1.
# Ask Lake for their imports as well. The import graph can grow with
# new editions and co-owners, independently of the CI configuration.
FAST_TARGETS = (
    "CnLaw.Semantics.CivilCommercial.Contracts.PropertyBinding",
    "CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.StandingCommitteeTerm",
    "CnLaw.Semantics.Constitutional.GrassrootsAutonomy.Organizations",
    "CnLawNational.N.CivilCommercial.S001",
    "CnLawNational.N.Constitutional.S002",
    "CnLawNational.N.Constitutional.S035",
)


PREPARED_TARGETS = (
    "CnLawNormVerify.Inventory", "CnLawNormVerify.Conformance",
    "CnLawNormVerify.Adapter", "CnLawNormVerify.ArticleLayersStatic",
    "CnLaw.Kernel.DatedReference", "CnLaw.Semantics.Constitution.Editions",
)


def lake_inputs(root, targets):
    """Project import paths used only to choose cached build artifacts."""
    try:
        output = subprocess.check_output(
            ["lake", "--no-build", "-q", "query", *(f"+{m}:transImports" for m in targets)],
            cwd=root, text=True, encoding="utf-8")
    except (OSError, ValueError, subprocess.CalledProcessError):
        return set()
    if not output.strip():
        return set()
    return {source_path_for_module(name).with_suffix("").as_posix()
            for name in (*targets, *output.splitlines())
            if name.startswith(("CnLaw.", "CnLawNational.", "CnLawNormVerify."))
            and valid_module_name(name)}


def _has_link(root, path):
    """Check paths in a stationary checkout, including links whose targets exist."""
    current = root
    if current.is_symlink():
        return True
    for part in path.relative_to(root).parts:
        current = current / part
        if current.is_symlink():
            return True
    return False


def semantics_test_imports(seed):
    """Project imports of standalone Lean tests under tests/semantics."""
    folder = seed / "tests/semantics"
    if _has_link(seed, folder) or not folder.is_dir():
        return ()
    targets = set()
    for path in sorted(folder.glob("*.lean")):
        if _has_link(seed, path) or not path.is_file():
            continue
        try:
            lines = path.read_text(encoding="utf-8").splitlines()
        except (OSError, UnicodeDecodeError):
            continue
        for line in lines:
            if line.startswith("import "):
                module = line.removeprefix("import ").strip()
                if (module.startswith(("CnLaw.", "CnLawNational."))
                        and valid_module_name(module)):
                    targets.add(module)
    return tuple(sorted(targets))


def matching_prepared_sources(root, seed, modules):
    """Copy hints only for exact stationary source bytes in the prepared kernel closure."""
    sources = set()
    for module in modules:
        parts = module.split("/")
        if not all(part.isidentifier() for part in parts):
            continue
        if not (module.startswith("CnLaw/Kernel/") or
                module.startswith("CnLawNormVerify/")):
            continue
        relative = Path(module + ".lean")
        original, source = root / relative, seed / relative
        if (_has_link(root, original) or _has_link(seed, source)
                or not original.is_file() or not source.is_file()):
            continue
        if original.read_bytes() == source.read_bytes():
            sources.add(source)
    return sources


def fixture_warm_targets(root):
    """Actual declared fixture imports, only shared infrastructure. No law list.

    This is a cache/build scheduling plan, never a test selection plan. The
    pinned Lean header reader parses all current tracked fixture sources and
    independently extracted embedded suites; uncertain planning falls back to
    the existing mandatory target plan, not a skipped verification.
    """
    from check_term_import_cycles import HeaderCache
    from verification.embedded_article_tests import discover_embedded_articles, read_embedded_article_tests
    listed = subprocess.check_output(
        ["git", "ls-files", "-z", "--", "tests", "CnLaw/Semantics"], cwd=root)
    tracked = {root / os.fsdecode(item) for item in listed.split(b"\0") if item}
    fixture_paths = {path for path in tracked if path.suffix == ".lean" and
                     path.relative_to(root).parts[0] == "tests" and
                     not _has_link(root, path) and path.is_file()}
    buffers = {str(path): read_embedded_article_tests(path)
               for path in discover_embedded_articles(root)
               if path in tracked and not _has_link(root, path)}
    paths = sorted({str(path) for path in fixture_paths} | buffers.keys())
    if not paths:
        return PREPARED_TARGETS
    headers = HeaderCache(prefer_native=True).read(root, paths, buffers)
    direct = select_shared_targets(root, headers)
    try:
        # Header sets identify direct dependencies, but an expensive common
        # kernel can be required only through legacy independent fixtures.
        closures = query_fixture_import_closures(root, headers, direct)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        print(f"Transitive shared warm planning unavailable: {error}; retain direct plan", flush=True)
        return direct
    return select_shared_targets(root, headers, closures)


def decode_import_closures(targets, output):
    """Actual Lake `query --json :transImports` emits one array per target."""
    rows = [json.loads(line) for line in output.splitlines() if line.strip()]
    if len(rows) != len(targets) or any(not isinstance(row, list) or
        any(not isinstance(module, str) or not module for module in row) for row in rows):
        raise ValueError("Invalid Lake import-closure response")
    return {target: set(row) for target, row in zip(targets, rows, strict=True)}


MAX_EXTRA_WARM_TARGETS = 24
MAX_EXTRA_WARM_MODULES = 192


def query_module_import_closures(root, targets):
    result = {}
    for start in range(0, len(targets), 64):
        batch = targets[start:start+64]
        output = subprocess.check_output(
            ["lake", "--no-build", "-q", "query", "--json",
             *(f"+{name}:transImports" for name in batch)],
            cwd=root, text=True, encoding="utf-8")
        result.update(decode_import_closures(batch, output))
    return result


def tracked_warm_targets(root, names, tracked):
    targets = []
    for name in sorted(set(names)):
        # Root aggregate libraries are intentionally not warm selections.
        if not valid_module_name(name) or not name.startswith((
                "CnLaw.", "CnLawNational.", "CnLawNormVerify.", "CnLawTools.")):
            continue
        source = root / source_path_for_module(name)
        if source in tracked and source.is_file() and not _has_link(root, source):
            targets.append(name)
    return targets


def query_fixture_import_closures(root, headers, direct):
    """No guessed transitive edges; one bounded stock query per target batch."""
    listed = subprocess.check_output(["git", "ls-files", "-z", "--", "*.lean"], cwd=root)
    tracked = {root / os.fsdecode(item) for item in listed.split(b"\0") if item}
    names = {name for imports in headers for name in imports} | set(direct)
    targets = tracked_warm_targets(root, names, tracked)
    closures = query_module_import_closures(root, targets)
    candidates = transitive_warm_candidates(root, headers, direct, closures)
    # An extra target is admitted only with its own exact stock dependency
    # closure. Cap both target count and newly warmed module count below.
    extra = tracked_warm_targets(root, (m for m in candidates if m not in closures), tracked)
    closures.update(query_module_import_closures(root, extra))
    return closures


def warm_support(headers, closures):
    def expanded(imports):
        # Count each dependency at most once per independent fixture.
        result = set(imports)
        for module in imports:
            result.update(closures.get(module, ()))
        return result
    return Counter(module for imports in headers for module in expanded(imports))


def warm_covered(direct, closures):
    return set(direct) | {module for target in direct for module in closures.get(target, ())}


def transitive_warm_candidates(root, headers, direct, closures):
    covered = warm_covered(direct, closures)
    ranked = []
    for module, count in warm_support(headers, closures).items():
        if count < 2 or module in covered or not valid_module_name(module) or not module.startswith((
                "CnLaw.Kernel.", "CnLawNormVerify.")):
            continue
        source = root / source_path_for_module(module)
        if source.is_file() and not _has_link(root, source):
            ranked.append((module, count))
    return [m for m, _ in sorted(ranked, key=lambda x: (-x[1], x[0]))[:MAX_EXTRA_WARM_TARGETS]]


def select_shared_targets(root, headers, closures=None):
    """Pure scheduling over actual parser imports and stock Lake closures."""
    counts = Counter(module for imports in headers for module in set(imports))
    selected = set(PREPARED_TARGETS)
    for module, count in counts.items():
        if not valid_module_name(module):
            continue
        if not (module.startswith("CnLawNormVerify.") or
                module.startswith("CnLaw.Kernel.") and count >= 2):
            continue
        source = root / source_path_for_module(module)
        if source.is_file() and not _has_link(root, source):
            selected.add(module)
    if closures is not None:
        covered = warm_covered(selected, closures)
        candidates = transitive_warm_candidates(root, headers, selected, closures)
        budget = MAX_EXTRA_WARM_MODULES
        for name in candidates:
            if name not in closures or name in covered:
                continue
            added = ({name} | closures[name]) - covered
            if len(added) > budget:
                continue
            budget -= len(added)
            covered.update(added)
            selected.add(name)
    return tuple(sorted(selected))


def planned_warm_targets(root):
    try:
        return fixture_warm_targets(root)
    except (OSError, ValueError, RuntimeError, subprocess.CalledProcessError) as error:
        print(f"Automatic shared warm planning unavailable: {error}; ordinary existing plan", flush=True)
        return PREPARED_TARGETS


def same_tracked_project_sources(root, seed):
    # transImports supplies copy candidates, not a complete trust boundary.
    # Check every actual tracked project Lean source, independent of namespace,
    # including numbered modules, tools and nonstandard root module names.
    try:
        def tracked(tree):
            if subprocess.check_output(
                    ["git", "ls-files", "--others", "--exclude-standard", "-z", "--", "*.lean"], cwd=tree):
                raise ValueError("untracked Lean sources")
            raw = subprocess.check_output(
                ["git", "ls-files", "-z", "--", "*.lean"], cwd=tree)
            return {Path(os.fsdecode(name)) for name in raw.split(b"\0") if name}
        left_names, right_names = tracked(root), tracked(seed)
        if left_names != right_names or not left_names:
            return False
        for relative in left_names:
            if relative.is_absolute() or ".." in relative.parts:
                return False
            left, right = root / relative, seed / relative
            if (_has_link(root, left) or _has_link(seed, right) or
                    not left.is_file() or not right.is_file() or left.read_bytes() != right.read_bytes()):
                return False
        return True
    except (OSError, ValueError, subprocess.CalledProcessError):
        return False


def exact_warm_closure(root, seed, modules):
    """No expanded hint copying unless the entire project closure is stationary.

    Package hints are independently checked by the existing locked-package
    cache. Lake still validates every target against its own setup/trace in
    each private checkout. No aggregate root artifacts are admitted here.
    """
    if (not modules or not all((root / name).is_file() for name in ("lean-toolchain", "lake-manifest.json"))
            or not any((root / name).is_file() for name in ("lakefile.toml", "lakefile.lean"))):
        return set()
    for config in ("lean-toolchain", "lake-manifest.json", "lakefile.toml", "lakefile.lean"):
        left, right = root / config, seed / config
        if left.exists() != right.exists() or _has_link(root, left) or _has_link(seed, right):
            return set()
        if left.exists() and (not left.is_file() or not right.is_file() or left.read_bytes() != right.read_bytes()):
            return set()
    for module in modules:
        relative = Path(module + ".lean")
        if relative.is_absolute() or ".." in relative.parts:
            return set()
        left, right = root / relative, seed / relative
        if (_has_link(root, left) or _has_link(seed, right) or
                not left.is_file() or not right.is_file() or left.read_bytes() != right.read_bytes()):
            return set()
    if not same_tracked_project_sources(root, seed):
        return set()
    return matching_prepared_sources(root, seed, modules)


def phase(label, started):
    """Report actual process wall seconds and available runner memory/cgroup state."""
    info = {}
    try:
        for line in Path("/proc/meminfo").read_text().splitlines():
            if line.startswith(("MemAvailable:", "SwapFree:")):
                name, value = line.split(":", 1)
                info[name] = value.strip()
        for name in ("memory.current", "memory.peak", "memory.events"):
            p = Path("/sys/fs/cgroup") / name
            if p.is_file():
                info[name] = " ".join(p.read_text().split())
    except OSError:
        pass
    print(f"CI phase {label}: {time.monotonic()-started:.3f}s; resource snapshot {info}", flush=True)


def seed_lake(root, seed, lane="core", *, prepared_targets=PREPARED_TARGETS):
    # Match individual source files first. This excludes deleted modules,
    # unrelated generated subtrees and stale cache entries without sources.
    if _has_link(seed, seed / ".lake") or _has_link(root, root / ".lake"):
        return
    sources = {source for pattern in SEED_PATTERNS
               if not _has_link(seed, (seed / pattern).parent)
               for source in seed.glob(pattern + ".lean")}
    extra_targets = FAST_TARGETS if lane == "national" else semantics_test_imports(seed)
    if extra_targets:
        sources.update(seed / (module + ".lean") for module in lake_inputs(seed, extra_targets))
    # The ArticleLayers parser and its same-commit kernel prerequisites are
    # needed on multiple shards. Do not infer nested modules from globs, nor
    # enable optional root tests with aggregate artifacts; Lake still validates
    # every copied hint in the isolated seed and again in each worker.
    parser_source = seed / "CnLawNormVerify/ArticleLayersStatic.lean"
    if parser_source.is_file() and not _has_link(seed, parser_source):
        sources.update(matching_prepared_sources(
            root, seed, lake_inputs(seed, PREPARED_TARGETS)))
        if prepared_targets != PREPARED_TARGETS:
            modules = lake_inputs(seed, prepared_targets)
            sources.update(exact_warm_closure(root, seed, modules))
    # Seed private package outputs only after Lake has materialized the
    # exact locked package sources. The primary worker has not started yet.
    if (root / ".lake/packages").is_dir() and parser_source.is_file():
        try:
            modules = query_modules(seed, (*prepared_targets, *extra_targets))
            copied = copy_package_artifacts(root, seed, modules)
            print(f"Seeded {copied} verified package artifacts", flush=True)
        except (OSError, ValueError, subprocess.CalledProcessError) as error:
            print(f"Package cache hint unavailable: {error}", flush=True)
    for source in sources:
        if _has_link(seed, source) or not source.is_file():
            continue
        module = source.relative_to(seed).with_suffix("")
        for tree in ("lib/lean", "ir"):
            directory = Path(".lake/build") / tree / module.parent
            if _has_link(root, root / directory) or _has_link(seed, seed / directory):
                continue
            for artifact in (root / directory).glob(module.name + ".*"):
                if artifact.is_symlink() or not artifact.is_file():
                    continue
                destination = seed / directory / artifact.name
                if destination.is_symlink() or (destination.exists() and not destination.is_file()):
                    continue
                destination.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(artifact, destination)


def worker_groups(cpus, free, *, offline=False):
    if offline:
        return (("corpus",),)
    if cpus >= 8 and free >= 8 * 1024**3:
        return (("probes",), ("replays",), ("other",))
    return (("probes", "replays"), ("other",))


def seed_copy_command(source, destination, *, platform=None):
    plat = sys.platform if platform is None else platform
    if plat == "darwin":
        return ["cp", "-c", "-R", str(source) + "/.", str(destination)]
    return ["cp", "-a", "--reflink=auto", str(source) + "/.", str(destination)]


def copy_seed_tree(source, destination):
    subprocess.run(seed_copy_command(source, destination), check=True)


def regress(index, groups, seed):
    group = "+".join(groups)
    options = [arg for name in groups for arg in ("--group", name)]
    with tempfile.TemporaryDirectory(prefix=f"regression-{index}-{group}-") as folder:
        started = time.monotonic()
        # The seed has a fresh Git directory, no remote, and no credentials.
        # Copy on write where available. Never hardlink writable build files.
        copy_seed_tree(seed, folder)
        phase(f"shard-{index}-{group}-checkout-copy", started)
        env = dict(os.environ, CNLAW_TEST_LEAN_HEADER="1")
        # The seed deliberately has no remote; resolve the protected baseline
        # from the original audited repository before entering an isolated worker.
        set_context(env, ROOT)
        # Each Lean-capable regression worker runs next to several independent
        # compilers and primary checks. Avoid per-fixture thread pools on
        # four-core runners.
        if any(name in groups for name in ("probes", "replays", "other")):
            env["LEAN_NUM_THREADS"] = "1"
        subprocess.run([sys.executable, "scripts/verification/run_regressions.py",
                        "--index", str(index), "--count", "4", *options],
                       cwd=folder, check=True, env=env)
        print(f"Shard {index} ({group}) passed in {time.monotonic() - started:.1f}s", flush=True)


def prepare_regressions(seed, targets=PREPARED_TARGETS):
    # A missing or outdated cache should compile the common dependencies once,
    # not once per private checkout. Each suite still checks its own targets.
    started = time.monotonic()
    subprocess.run(["lake", "build", *targets], cwd=seed, check=True,
                   env=dict(os.environ, LEAN_NUM_THREADS="2"))
    phase(f"shared-warm-{len(targets)}", started)


def run_regressions(lane, seed, *, offline=False, prepared_targets=PREPARED_TARGETS):
    if not offline:
        prepare_regressions(seed, prepared_targets)
    cpus = len(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else os.cpu_count() or 1
    groups = worker_groups(cpus, shutil.disk_usage(seed).free, offline=offline)
    with ThreadPoolExecutor(max_workers=len(groups) * len(SHARDS[lane])) as pool:
        workers = [pool.submit(regress, i, group, seed)
                   for i in SHARDS[lane] for group in groups]
        for worker in workers:
            worker.result()


def parallel_gates(lane):
    # With a cold cache or stale common dependencies, let the primary
    # proofs populate the shared checkout before starting the gates.
    if (lane != "core" or os.environ.get("GITHUB_EVENT_NAME") != "pull_request"
            or not (ROOT / ".lake/build/lib/lean/CnLaw.olean").is_file()
            or not shutil.which("flock")):
        return False
    ready = subprocess.run(["lake", "--no-build", "build", "CnLaw.Kernel.LegalModel.Attributes",
                            "CnLaw.Semantics.Shared.ActionVocabulary", "CnLaw.Generated.ValidityEvents"],
                           cwd=ROOT, stdout=subprocess.DEVNULL)
    return ready.returncode == 0


def primary_env(folder, parallel):
    # Only the main PR commands use this launcher. Never put it on the
    # workflow PATH or pass it to the private regression checkouts.
    env = set_context(dict(os.environ, CNLAW_CI_LAKE="", CNLAW_NATIVE_INVENTORY="1"), ROOT)
    if parallel:
        lake = shutil.which("lake")
        if not lake:
            raise RuntimeError("Lake is required for the PR checks")
        launcher = Path(folder) / "lake"
        shutil.copyfile(Path(__file__).with_name("ci_lake.sh"), launcher)
        launcher.chmod(0o700)
        # Keep the name of the elan proxy instead of resolving its symlink.
        env["CNLAW_CI_LAKE"] = os.path.abspath(lake)
        env["PATH"] = str(folder) + os.pathsep + os.environ["PATH"]
    return env


def verified_core_matrix(lane, sha, env):
    """Consume only the required official aggregate of this exact run attempt."""
    approved = env.get("APPROVED_CORE_MATRIX_SHA", "")
    if not approved:
        if env.get("CORE_MATRIX_IDENTITY"):
            raise ValueError("unexpected Core regression receipt")
        return False
    run_id, attempt = env.get("GITHUB_RUN_ID", ""), env.get("GITHUB_RUN_ATTEMPT", "")
    if (lane != "core" or env.get("GITHUB_EVENT_NAME") != "workflow_dispatch"
            or env.get("GITHUB_REPOSITORY") != "lean-cn-law/lean-cn-law"
            or not re.fullmatch(r"[0-9a-f]{40}", sha)
            or env.get("GITHUB_SHA") != sha or approved != sha
            or not run_id.isdigit() or not attempt.isdigit()
            or env.get("CORE_MATRIX_RESULT") != "success"
            or env.get("CORE_MATRIX_IDENTITY") != f"{run_id}:{attempt}:{sha}"
            or env.get("CNLAW_CORE_RESIDENT_REQUEST") == "true"):
        raise ValueError("missing or foreign exact Core regression fulfillment")
    return True


def run(lane, script, sha, *, offline=False):
    if (not script.strip() and not offline) or not sha:
        raise ValueError("A primary verification command and a commit are required")
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    if sha != head:
        raise ValueError("The checkout must match the workflow commit")
    if offline:
        with tempfile.TemporaryDirectory(prefix="corpus-seed-") as folder:
            checkout(ROOT, Path(folder), sha)
            run_regressions(lane, Path(folder), offline=True)
        return
    started = time.monotonic()
    # On a cold package cache, the old schedule built the common dependency
    # closure independently in the private seed and in the primary checkout.
    # Validate it once in the stationary primary tree before taking a copy.
    # Gate readiness is evaluated on the original cache as before and cannot
    # overlap this writer. A failed preparation is a real test failure.
    matrix_verified = verified_core_matrix(lane, sha, os.environ)
    gate_ready = parallel_gates(lane)
    if matrix_verified:
        with tempfile.TemporaryDirectory(prefix="pr-gates-") as gates:
            subprocess.run(["bash", "-eo", "pipefail", "-c", script], cwd=ROOT,
                           check=True, env=primary_env(gates, gate_ready))
        phase("primary-core", started)
        print("core and independently verified shards (0, 2) passed", flush=True)
        return
    core_resident = None
    if lane == "core" and os.environ.get("CNLAW_CORE_RESIDENT_REQUEST") == "true":
        # No concurrent private regression workers or other primary compiler
        # are active yet. The original required Core below remains unchanged.
        from verification.core_resident_precompile import qualify_prepass
        from verification.verify import project_lean_modules
        core_resident = qualify_prepass(ROOT, project_lean_modules(), query_module_import_closures)
        phase("reviewed-core-resident-prepass",started)
    planning = time.monotonic()
    prepared = planned_warm_targets(ROOT)
    phase(f"shared-warm-plan-{len(prepared)}", planning)
    prepare_regressions(ROOT, prepared)
    with (
        tempfile.TemporaryDirectory(prefix="regression-seed-") as folder,
        tempfile.TemporaryDirectory(prefix="pr-gates-") as gates,
        ThreadPoolExecutor(max_workers=2) as pool,
    ):
        seed = Path(folder)
        copying = time.monotonic()
        checkout(ROOT, seed, sha)
        # The regression checkouts and build outputs remain private. Finish
        # reading the original cache before either primary check opens it.
        seed_lake(ROOT, seed, lane, prepared_targets=prepared)
        phase("private-seed-checkout-and-copy", copying)
        regressions = pool.submit(run_regressions, lane, seed, prepared_targets=prepared)
        env = primary_env(gates, gate_ready)
        # Keep primary checks in the original checkout, including its Lake cache.
        # Pass the script as an argument so child commands cannot consume it.
        primary = time.monotonic()
        subprocess.run(["bash", "-eo", "pipefail", "-c", script], cwd=ROOT, check=True, env=env)
        phase(f"primary-{lane}", primary)
        regressions.result()
    if core_resident is not None:
        from verification.core_resident_precompile import finish_prepass
        finish_prepass(ROOT,core_resident)
    print(f"{lane} and shards {SHARDS[lane]} passed in {time.monotonic() - started:.1f}s")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lane", choices=SHARDS)
    parser.add_argument("--offline", action="store_true", help="Run the corpus and offline Git tests")
    args = parser.parse_args()
    run(args.lane, "" if args.offline else sys.stdin.read(), os.environ["GITHUB_SHA"], offline=args.offline)
