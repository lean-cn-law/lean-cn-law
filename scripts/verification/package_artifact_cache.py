"""Verified, private Lake package artifact hints. Lake still validates all targets."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import tempfile
from collections import defaultdict

ROOT = Path(__file__).resolve().parents[2]
SNAPSHOT = Path(".lake/package-artifact-cache")
DEFAULT_TARGETS = ("CnLaw", "CnLawNational", "CnLawNormVerify",
                   "CnLawNormVerify.ArticleLayers", "CnLawNormVerify.Conformance",
                   "CnLawNormVerify.Discovery", "CnLawNormVerify.Inventory")
# Only module compilation pieces, not binaries, arbitrary files, package config,
# Git directories or native executable/library artifacts.
SUFFIXES = {
    "lib/lean": (".olean", ".olean.private", ".olean.server", ".ilean",
                 ".ir", ".ir.sig", ".trace"),
    "ir": (".c",),
}
SUFFIXES = {tree: suffixes + tuple(s + ".hash" for s in suffixes if s != ".trace")
            for tree, suffixes in SUFFIXES.items()}
NAME = re.compile(r"[A-Za-z0-9_][A-Za-z0-9_-]*\Z")
REV = re.compile(r"[0-9a-f]{40}\Z")
HEX = re.compile(r"[0-9a-f]{64}\Z")


def no_links(root, path):
    current = root
    if current.is_symlink():
        return False
    for part in path.relative_to(root).parts:
        current = current / part
        if current.is_symlink():
            return False
    return True


def digest(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def identity(root):
    paths = [root / n for n in ("lean-toolchain", "lake-manifest.json")]
    if any(not no_links(root, p) or not p.is_file() for p in paths):
        raise ValueError("Missing ordinary package lock/toolchain file")
    return hashlib.sha256(b"\0".join([platform.system().encode(), platform.machine().encode(),
                                       *(p.read_bytes() for p in paths)])).hexdigest()


def locked_packages(root):
    lock = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))
    if lock["packagesDir"] != ".lake/packages":
        raise ValueError("Unexpected Lake package directory")
    packages = {}
    for entry in lock["packages"]:
        name = entry["name"]
        if name.startswith("«") and name.endswith("»"):
            name = name[1:-1]
        rev = entry.get("rev", "")
        # Unknown package layouts simply cannot contribute cache hints.
        if entry["type"] != "git" or entry.get("subDir") is not None:
            continue
        if not NAME.fullmatch(name) or not REV.fullmatch(rev) or name in packages:
            raise ValueError("Unsafe package lock entry")
        packages[name] = rev
    return packages


def git(repo, *args):
    # Unrelated hook/worktree environment must not select the parent repository.
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    return subprocess.check_output(["git", "-C", str(repo), *args], env=env,
                                   stderr=subprocess.DEVNULL)


def verified_package(root, name, rev):
    if not NAME.fullmatch(name) or not REV.fullmatch(rev):
        return None
    package = root / ".lake/packages" / name
    if not no_links(root, package) or not package.is_dir():
        return None
    try:
        actual = Path(git(package, "rev-parse", "--show-toplevel").decode().strip())
        if (actual.resolve() != package.resolve()
                or git(package, "rev-parse", "HEAD").decode().strip() != rev
                or git(package, "status", "--porcelain", "--untracked-files=normal")
                or any(row[:1] != b"H" for row in git(package, "ls-files", "-v", "-z").split(b"\0") if row)):
            return None
        rows = git(package, "ls-tree", "-rz", "HEAD").split(b"\0")
    except (OSError, ValueError, subprocess.CalledProcessError):
        return None
    # This direct-source layout is used by the locked importable libraries;
    # unsupported srcDir layouts fall back to a normal Lake rebuild.
    sources = {}
    for row in filter(None, rows):
        meta, path = row.split(b"\t", 1)
        name = path.decode("utf-8")
        if meta.startswith((b"100644 blob ", b"100755 blob ")) and name.endswith(".lean"):
            module = name[:-5]
            if all(part.isidentifier() for part in module.split("/")):
                sources[module] = meta.split()[2].decode("ascii")
    return package, sources


def matches_blob(source, expected):
    # The locked package revisions are SHA-1 Git objects, not arbitrary bytes.
    if not source.is_file():
        return False
    content = source.read_bytes()
    return hashlib.sha1(b"blob " + str(len(content)).encode() + b"\0" + content).hexdigest() == expected


def query_modules(root, targets):
    if not targets:
        return set()
    output = subprocess.check_output(
        ["lake", "--no-build", "-q", "query", *(f"+{name}:transImports" for name in targets)],
        cwd=root, text=True, encoding="utf-8")
    return {name.replace(".", "/") for name in output.splitlines()
            if all(part.isidentifier() for part in name.split("."))}


def artifact_names(module):
    if all(part.isidentifier() for part in module.split("/")):
        for tree, suffixes in SUFFIXES.items():
            for suffix in suffixes:
                yield f"{tree}/{module}{suffix}"


def candidates(root, modules):
    for package, rev in locked_packages(root).items():
        verified = verified_package(root, package, rev)
        if verified is None:
            continue
        directory, sources = verified
        for module in sorted(sources.keys() & modules):
            source = directory / (module + ".lean")
            if not no_links(directory, source) or not matches_blob(source, sources[module]):
                continue
            for relative in artifact_names(module):
                artifact = directory / ".lake/build" / relative
                if no_links(directory, artifact) and artifact.is_file():
                    yield package, module, relative, artifact


def module_bundle_complete(module, files):
    required = {f"lib/lean/{module}{suffix}" for suffix in (".olean", ".olean.hash", ".trace")}
    return required <= files.keys()


def bundles(root, modules):
    groups = defaultdict(dict)
    for name, module, relative, artifact in candidates(root, modules):
        groups[name, module][relative] = artifact
    return [(name, module, files) for (name, module), files in groups.items()
            if module_bundle_complete(module, files)]


def destination_empty(package, module):
    for relative in artifact_names(module):
        path = package / ".lake/build" / relative
        if not no_links(package, path) or path.exists():
            return False
    return True


def safe_copy(source, destination_root, destination):
    if (not no_links(destination_root, destination) or destination.exists()):
        return False
    destination.parent.mkdir(parents=True, exist_ok=True)
    if not no_links(destination_root, destination):
        return False
    shutil.copy2(source, destination)
    return True


def copy_package_artifacts(source_root, workspace, modules):
    """Seed an independent workspace only after Lake resolves its package sources."""
    if identity(source_root) != identity(workspace):
        return 0
    destination = {}
    for name, rev in locked_packages(source_root).items():
        verified = verified_package(workspace, name, rev)
        if verified is not None:
            destination[name] = verified
    copied = 0
    for name, module, files in bundles(source_root, modules):
        entry = destination.get(name)
        if entry is None or module not in entry[1]:
            continue
        package = entry[0]
        source = package / (module + ".lean")
        if (not no_links(package, source) or not matches_blob(source, entry[1][module])
                or not destination_empty(package, module)):
            continue
        for relative, artifact in files.items():
            copied += safe_copy(artifact, package, package / ".lake/build" / relative)
    return copied


def save_snapshot(root, snapshot, modules):
    if not no_links(root, snapshot) or snapshot.exists():
        return 0
    snapshot.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=snapshot.parent, prefix="package-cache-") as folder:
        staging = Path(folder) / "snapshot"
        staging.mkdir()
        rows = []
        for name, module, files in bundles(root, modules):
            for relative, artifact in files.items():
                copied = staging / "objects" / name / relative
                if safe_copy(artifact, staging, copied):
                    rows.append({"package": name, "module": module, "artifact": relative,
                                 "sha256": digest(copied)})
        if not rows:
            return 0
        (staging / "receipt.json").write_text(
            json.dumps({"identity": identity(root), "files": rows}, separators=(",", ":")),
            encoding="utf-8")
        staging.rename(snapshot)
    return len(rows)


def restore_snapshot(root, snapshot):
    receipt = snapshot / "receipt.json"
    if not no_links(root, receipt) or not receipt.is_file():
        return 0
    data = json.loads(receipt.read_text(encoding="utf-8"))
    if data.get("identity") != identity(root):
        return 0
    packages = {name: verified_package(root, name, rev)
                for name, rev in locked_packages(root).items()}
    grouped = defaultdict(dict)
    invalid = set()
    for row in data["files"]:
        name, module, relative, checksum = (row[k] for k in ("package", "module", "artifact", "sha256"))
        key = name, module
        if (not NAME.fullmatch(name) or not HEX.fullmatch(checksum)
                or relative not in set(artifact_names(module)) or relative in grouped[key]):
            invalid.add(key)
            continue
        grouped[key][relative] = checksum
    copied = 0
    for (name, module), files in grouped.items():
        if (name, module) in invalid or not module_bundle_complete(module, files):
            continue
        entry = packages.get(name)
        if entry is None or module not in entry[1]:
            continue
        package = entry[0]
        source = package / (module + ".lean")
        if (not no_links(package, source) or not matches_blob(source, entry[1][module])
                or not destination_empty(package, module)):
            continue
        paths = {relative: snapshot / "objects" / name / relative for relative in files}
        if any(not no_links(snapshot, p) or not p.is_file() or digest(p) != files[relative]
               for relative, p in paths.items()):
            continue  # Never mix a valid trace with invalid or existing module output.
        for relative, artifact in paths.items():
            copied += safe_copy(artifact, package, package / ".lake/build" / relative)
    return copied


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("save", "restore"))
    parser.add_argument("--target", action="append", default=[])
    args = parser.parse_args()
    snapshot = ROOT / SNAPSHOT
    if args.action == "restore":
        # Never pre-create package checkout directories: Lake materializes its
        # pinned sources first, then the cache is merely an artifact hint.
        if no_links(ROOT, snapshot / "receipt.json") and (snapshot / "receipt.json").is_file():
            query_modules(ROOT, ("CnLawNormVerify.ArticleLayers",))
            print(f"Package cache restored {restore_snapshot(ROOT, snapshot)} files")
    else:
        modules = query_modules(ROOT, args.target or DEFAULT_TARGETS)
        print(f"Package cache saved {save_snapshot(ROOT, snapshot, modules)} files")


if __name__ == "__main__":
    main()
