"""Check proposed use_term dependencies before Lean starts compiling modules."""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from collections import deque
from contextlib import nullcontext
import json
import hashlib
import sqlite3
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import tempfile

from lean_module_path import module_name_for_path, source_path_for_module, valid_module_name
from semantic_mutation_check import mask_lean_source
from sync_registry import is_semantics_test
from term_binding_index import BindingReader, binding_reader, pinned_owners

_TERM_REF = re.compile(r"(?<![\w.])use_term(?=[\s(])\s*(?:\(\s*)*([\w'.]+)")


def term_references(source: str) -> set[str]:
    return {m[1] for m in _TERM_REF.finditer(mask_lean_source(source))}


def proposed_imports(source: str, owners: dict[str, str] | BindingReader) -> set[str]:
    result = set()
    for key in sorted(term_references(source)):
        if isinstance(owners, BindingReader):
            result.add(owners.resolve(key))
            continue
        rooted = key.startswith("_root_.")
        key = key.removeprefix("_root_.")
        if key in owners:
            result.add(owners[key])
            continue
        candidates = [] if rooted else sorted(name for name in owners if name.endswith("." + key))
        if len(candidates) != 1:
            listed = ", ".join(candidates) or "no reusable indexed declaration"
            raise ValueError(f"use_term {key}: {listed}; qualify the reference or refresh the index")
        result.add(owners[candidates[0]])
    return result


def path_between(graph: dict[str, set[str]], start: str, goal: str) -> list[str] | None:
    queue = deque([[start]])
    seen = {start}
    while queue:
        path = queue.popleft()
        if path[-1] == goal:
            return path
        for child in sorted(graph.get(path[-1], ())):
            if child not in seen:
                seen.add(child)
                queue.append(path + [child])
    return None


def check_edges(existing: dict[str, set[str]], proposed: dict[str, set[str]]) -> dict[str, list[str]]:
    """Check all requests together; checking each against the old graph misses mutual uses."""
    graph = {name: set(deps) for name, deps in existing.items()}
    added: dict[str, list[str]] = {}
    for consumer, owners in sorted(proposed.items()):
        if consumer not in graph:
            raise ValueError(f"Source module is missing: {consumer}")
        for owner in sorted(owners - {consumer}):
            if owner not in graph:
                raise ValueError(f"Indexed module no longer exists in checkout: {owner}")
            if not path_between(existing, consumer, owner):
                added.setdefault(consumer, []).append(owner)
            graph[consumer].add(owner)
    for consumer, owners in sorted(proposed.items()):
        for owner in sorted(owners - {consumer}):
            back = path_between(graph, owner, consumer)
            if back:
                raise ValueError("Term import cycle: " + " → ".join([consumer] + back))
    return added


def check_worktree(root: Path, files: set[str], index_path: Path, revision: str, *,
                   buffers: dict[str, str] | None = None,
                   header_cache: HeaderCache | None = None) -> dict[str, list[str]]:
    buffers = buffers or {}
    tracked = subprocess.check_output(
        ["git", "ls-files", "-z", "-co", "--exclude-standard", "--", "CnLaw", "CnLaw.lean"],
        cwd=root, text=True, encoding="utf-8",
    )
    paths = sorted({p for p in tracked.split("\0") if p.endswith(".lean") and (root / p).is_file()})
    mods = {p: module_name_for_path(PurePosixPath(p)) for p in paths}
    if buffers.keys() - mods.keys():
        raise ValueError("Lean preview requires an existing source file inside this workspace")
    def source(p: str) -> str:
        return buffers[p] if p in buffers else (root / p).read_text(encoding="utf-8")
    source_paths = [p for p in sorted(files | buffers.keys()) if p in mods]
    with binding_reader(index_path, revision) as owners:
        proposed = {mods[p]: proposed_imports(source(p), owners) for p in source_paths}
    external = {owner for module, deps in proposed.items() for owner in deps if owner != module}
    if not external:
        return {}

    # Parse the authors' current headers, not merely their last saved files.
    deps = (header_cache.read(root, paths, buffers) if header_cache is not None
            else _read_snapshot_headers(root, paths, buffers))
    graph = {mods[p]: imports for p, imports in zip(paths, deps, strict=True)}
    result = check_edges(graph, proposed)

    # The base cannot certify a changed or moved owner in the checkout or editor.
    for owner in sorted(external):
        rel = source_path_for_module(owner).as_posix()
        previous = subprocess.run(["git", "show", f"{revision}:{rel}"], cwd=root, capture_output=True)
        saved = (root / rel).read_bytes().replace(b"\r\n", b"\n")
        edited = buffers[rel].encode("utf-8").replace(b"\r\n", b"\n") if rel in buffers else saved
        if previous.returncode or previous.stdout.replace(b"\r\n", b"\n") != saved or edited != saved:
            raise ValueError(f"Indexed term source changed: {rel}; refresh the locked index")
    return result



def _read_snapshot_headers(root: Path, paths: list[str], buffers: dict[str, str],
                           *, native: bool = False) -> list[set[str]]:
    with tempfile.TemporaryDirectory(prefix="cnlaw-preview-headers-") if buffers else nullcontext() as temp:
        headers = []
        for i, path in enumerate(paths):
            if path in buffers:
                candidate = Path(temp) / f"Buffer{i}.lean"
                candidate.write_bytes(buffers[path].encode("utf-8"))
                headers.append(str(candidate))
            else:
                headers.append(path)
        return header_imports(root, headers, native=True) if native else header_imports(root, headers)


def _fingerprint(path: Path):
    try:
        stat = path.stat()
    except FileNotFoundError:
        return None
    return stat.st_dev, stat.st_ino, stat.st_size, stat.st_mtime_ns, stat.st_ctime_ns


class HeaderCache:
    """A session-local graph cache; Lean still parses all changed headers exactly."""

    def __init__(self, *, prefer_native: bool = False):
        self.prefer_native = prefer_native
        self.native = False
        self.environment = None
        self.saved = {}
        self.live = {}

    def read(self, root: Path, paths: list[str], buffers: dict[str, str]) -> list[set[str]]:
        def environment():
            return (root, *(_fingerprint(root / name) for name in
                            ("lean-toolchain", "lakefile.toml", "lakefile.lean", "lake-manifest.json")))

        settings = environment()
        if self.environment != settings:
            self.environment = settings
            self.saved.clear()
            self.live.clear()
            self.native = False
            if self.prefer_native:
                # --deps-json only parses headers. Skip Lake startup once we have
                # confirmed the directly invoked parser is the one Lake uses.
                try:
                    direct = subprocess.check_output(["lean", "--version"], cwd=root)
                    lake = subprocess.check_output(["lake", "env", "lean", "--version"], cwd=root)
                    self.native = direct == lake
                except (OSError, subprocess.SubprocessError):
                    pass

        stamps = {path: _fingerprint(root / path) for path in paths if path not in buffers}
        all_paths = set(paths)
        self.saved = {path: row for path, row in self.saved.items() if path in all_paths}
        self.live = {path: row for path, row in self.live.items()
                     if path in all_paths and path in buffers}
        current = {}
        changed = []
        for path in paths:
            if path in buffers:
                value, cache = buffers[path], self.live
            else:
                value, cache = stamps[path], self.saved
            old = cache.get(path)
            if old is not None and old[0] == value:
                current[path] = old[1]
            else:
                changed.append(path)
        if changed:
            parsed = _read_snapshot_headers(root, changed, {key: buffers[key]
                                            for key in changed if key in buffers}, native=self.native)
            current.update(zip(changed, parsed, strict=True))
        if environment() != settings or any(_fingerprint(root / path) != old
                                              for path, old in stamps.items()):
            self.environment = None
            raise ValueError("Lean source or toolchain changed while reading imports; retry")
        for path in changed:
            if path in buffers:
                self.live[path] = (buffers[path], current[path])
            else:
                self.saved[path] = (stamps[path], current[path])
        return [current[path] for path in paths]

class PersistentHeaderCache(HeaderCache):
    """Content-addressed header cache for an affected validation plan.

    This extends the same exact Lean parser used by the editor. A cached
    header is never evidence that Lean compiled a module or passed a test.
    Entries are keyed by toolchain, dependency-lock and input bytes.
    """

    def __init__(self, database: sqlite3.Connection):
        super().__init__(prefer_native=True)
        self.database = database
        database.execute("""CREATE TABLE IF NOT EXISTS affected_headers (
            key TEXT PRIMARY KEY, payload TEXT NOT NULL, receipt TEXT NOT NULL)""")

    @staticmethod
    def digest(data: bytes) -> str:
        return hashlib.sha256(data).hexdigest()

    @classmethod
    def environment_key(cls, root: Path) -> str:
        version = subprocess.check_output(["lean", "--version"], cwd=root)
        toolchain = (root / "lean-toolchain").read_text(encoding="utf-8").strip()
        # Do not use a different direct parser after a toolchain switch.
        if ":v" not in toolchain or not version.startswith(
                ("Lean (version " + toolchain.rsplit(":v", 1)[1] + ",").encode()):
            raise ValueError("direct Lean parser does not match pinned toolchain")
        settings = [version, Path(__file__).read_bytes()]
        for name in ("lean-toolchain", "lakefile.toml", "lakefile.lean", "lake-manifest.json"):
            path = root / name
            settings.extend((name.encode(), path.read_bytes() if path.is_file() else b""))
        return cls.digest(b"\0".join(settings))

    def read_content(self, root: Path, paths: list[str], buffers: dict[str, str],
                     environment: str, *, verify_environment: bool = True) -> tuple[list[set[str]], list[str], int]:
        # Multi-chunk transactional callers verify the same environment
        # once after the full scan, instead of invoking lean --version in
        # every chunk. Source fingerprints are still checked per call.
        keys, contents, current, missing = [], [], {}, []
        hits = 0
        stamps = {p: _fingerprint(root / p) for p in paths if p not in buffers}
        for i, path in enumerate(paths):
            data = buffers[path].encode("utf-8") if path in buffers else (root / path).read_bytes()
            content = self.digest(data)
            key = self.digest((environment + ":" + content).encode())
            contents.append(content)
            keys.append(key)
            row = self.database.execute(
                "SELECT payload,receipt FROM affected_headers WHERE key=?", (key,)).fetchone()
            if row is None:
                missing.append(i)
                continue
            payload, receipt = row
            if self.digest((key + ":" + payload).encode()) != receipt:
                raise ValueError("corrupt cached Lean header")
            value = json.loads(payload)
            if not isinstance(value, list) or any(not isinstance(x, str) for x in value):
                raise ValueError("invalid cached Lean header")
            current[i] = set(value)
            hits += 1
        # Only actual unsaved/embedded buffers are copied. Ordinary files
        # use the already validated native parser and are rehashed afterwards.
        for start in range(0, len(missing), 512):
            batch = missing[start:start + 512]
            names = [paths[i] for i in batch]
            parsed = _read_snapshot_headers(root, names,
                {name: buffers[name] for name in names if name in buffers}, native=True)
            for i, imports in zip(batch, parsed, strict=True):
                if paths[i] not in buffers and self.digest((root / paths[i]).read_bytes()) != contents[i]:
                    raise ValueError("Lean source changed during dependency scan")
                current[i] = imports
                payload = json.dumps(sorted(imports), ensure_ascii=False, separators=(",", ":"))
                key = keys[i]
                self.database.execute("INSERT OR REPLACE INTO affected_headers VALUES (?,?,?)",
                    (key, payload, self.digest((key + ":" + payload).encode())))
        if (verify_environment and self.environment_key(root) != environment) or any(
                _fingerprint(root / path) != stamp for path, stamp in stamps.items()):
            raise ValueError("Lean source or toolchain changed during dependency scan")
        return [current[i] for i in range(len(paths))], contents, hits


def header_imports(root: Path, paths: list[str], *, native: bool = False) -> list[set[str]]:
    """Read real Lean module headers without compiling a module."""
    cmd = ["lean"] if native else ["lake", "env", "lean"]
    data = json.loads(subprocess.check_output(
        [*cmd, "--deps-json", "--stdin"], cwd=root,
        input="\n".join(paths) + "\n", text=True, encoding="utf-8",
    ))["imports"]
    if len(paths) != len(data):
        raise ValueError("Incomplete Lean dependency scan")
    out = []
    for path, entry in zip(paths, data, strict=True):
        if entry["errors"]:
            raise ValueError(f"Cannot parse imports in {path}: {entry['errors']}")
        out.append({item["module"] for item in entry["result"]["imports"]})
    return out


def import_insertion(source: str, modules: list[str]) -> tuple[int, str]:
    """Insert before imports or the first command after module/prelude."""
    if not modules:
        return 0, ""
    if not all(valid_module_name(module) for module in modules):
        raise ValueError("Invalid generated module name")
    masked = mask_lean_source(source)
    first = re.search(r"(?m)^[ \t]*(?:(?:public|private|meta)[ \t]+)*import[ \t]+", masked)
    newline = "\r\n" if "\r\n" in source else "\n"
    imports = "".join(f"import {module}{newline}" for module in sorted(set(modules)))
    if first is not None:
        at = first.start()
    else:
        at = 0
        for line in masked.splitlines(keepends=True):
            command = line.strip()
            if not command or command in {"module", "prelude"}:
                at += len(line)
            else:
                break
        if at and source[at - 1] not in "\r\n":
            imports = newline + imports
    return at, imports



def insert_imports(source: str, modules: list[str]) -> str:
    at, added = import_insertion(source, modules)
    return source[:at] + added + source[at:]


@dataclass(frozen=True)
class PreviewBuffer:
    text: str
    insertion_line: int
    inserted_lines: int
    # Optional editor-only test helper, measured after generated imports.
    helper_line: int = 0
    helper_lines: int = 0

    @property
    def generated_lines(self) -> int:
        return self.inserted_lines + self.helper_lines

    def source_line(self, lean_line: int) -> int | None:
        """Translate a zero-based protocol line; generated imports have no source line."""
        if self.helper_lines and lean_line >= self.helper_line:
            if lean_line < self.helper_line + self.helper_lines:
                return None
            lean_line -= self.helper_lines
        if lean_line < self.insertion_line:
            return lean_line
        if lean_line < self.insertion_line + self.inserted_lines:
            return None
        return lean_line - self.inserted_lines

    def lean_line(self, line: int) -> int:
        mapped = line + (self.inserted_lines if line >= self.insertion_line else 0)
        return mapped + (self.helper_lines if mapped >= self.helper_line else 0)


def preview_buffers(root: Path, buffers: dict[str, str], index_path: Path,
                    revision: str, *, header_cache: HeaderCache | None = None) -> dict[str, PreviewBuffer]:
    """Prepare all editor buffers together without writing their source files."""
    additions = check_worktree(root, set(buffers), index_path, revision, buffers=buffers,
                               header_cache=header_cache)
    output = {}
    for relative, source in buffers.items():
        imports = additions.get(module_name_for_path(PurePosixPath(relative)), [])
        at, injected = import_insertion(source, imports)
        if injected and at and source[at - 1] != "\n":
            raise ValueError("Cannot map a generated import within a source line")
        output[relative] = PreviewBuffer(source[:at] + injected + source[at:],
                                         source[:at].count("\n"), injected.count("\n"))
    return output


def apply_term_imports(root: Path, missing: dict[str, list[str]]) -> None:
    """Validate every proposed header before touching any original file."""
    if not missing:
        return
    rows: list[tuple[Path, bytes, bytes, set[str]]] = []
    for module, owners in sorted(missing.items()):
        path = root / source_path_for_module(module)
        if path.resolve() != root.resolve() / source_path_for_module(module):
            raise ValueError(f"Refusing to edit a symlinked source path: {path}")
        old = path.read_bytes()
        updated = insert_imports(old.decode("utf-8"), owners).encode("utf-8")
        rows.append((path, old, updated, set(owners)))
    with tempfile.TemporaryDirectory(prefix="cnlaw-term-headers-") as temp:
        paths = [str(path) for path, _, _, _ in rows]
        candidates = []
        for i, (_, _, updated, _) in enumerate(rows):
            candidate = Path(temp) / f"Module{i}.lean"
            candidate.write_bytes(updated)
            candidates.append(str(candidate))
        before = header_imports(root, paths)
        after = header_imports(root, candidates)
        for (path, old, _, additions), previous, revised in zip(rows, before, after, strict=True):
            if revised != previous | additions or path.read_bytes() != old:
                raise ValueError(f"Header validation failed; no term imports were written: {path}")
    for path, _, updated, _ in rows:
        path.write_bytes(updated)



def production_term_sources(root: Path) -> set[str]:
    tracked = subprocess.check_output(
        ["git", "ls-files", "-z", "--", "CnLaw/Semantics"],
        cwd=root, text=True, encoding="utf-8",
    )
    return {p for p in tracked.split("\0") if p.endswith(".lean")
            and (root / p).is_file() and not is_semantics_test(root / p, root)}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--index", required=True, type=Path)
    parser.add_argument("--commit", required=True)
    args = parser.parse_args(argv)
    root = Path(__file__).resolve().parents[1]
    try:
        sources = production_term_sources(root)
        if not sources:
            raise ValueError("No semantics modules were found for term dependency verification.")
        missing = check_worktree(root, sources, args.index, args.commit)
        if missing:
            details = "; ".join(f"{source}: {', '.join(owners)}"
                                for source, owners in sorted(missing.items()))
            raise ValueError("Missing term imports: " + details)
        print(f"Term references and import dependencies passed for {len(sources)} semantics modules.")
        return 0
    except (OSError, KeyError, TypeError, ValueError, subprocess.CalledProcessError) as error:
        print(f"Term references and import dependencies failed: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
