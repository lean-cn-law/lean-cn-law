"""Plan and verify directory-level Lean import aggregation.

The flat registry remains authoritative until the sync, preview and evidence
pipelines can all materialize the same generated files.
"""

from __future__ import annotations

from pathlib import Path
import re
from typing import Callable

MARKER = "-- @generated-cnlaw-import-aggregate"
AGGREGATE_NAME = "All"
EXPORT_NAME = "Exports"
EXPORT_MARKER = "-- @cnlaw-directory-exports"
_IMPORT = re.compile(r"(?:(?:public|meta|private)[ \t]+)*import[ \t]+(.+)")


def module_path(root: Path, module: str) -> Path:
    return root.joinpath(*module.split(".")).with_suffix(".lean")


def is_owned(path: Path) -> bool:
    return path.stem == AGGREGATE_NAME and has_marker(path)


def has_marker(path: Path) -> bool:
    if not path.is_file():
        return False
    with path.open(encoding="utf-8") as handle:
        return handle.readline().strip() == MARKER


def is_directory_exports(path: Path) -> bool:
    if path.name != f"{EXPORT_NAME}.lean" or not path.is_file():
        return False
    with path.open(encoding="utf-8") as handle:
        return handle.readline().strip() == EXPORT_MARKER


def directory_export_graph(
    root: Path, leaves: list[str], strip_comments: Callable[[str], str]
) -> dict[str, tuple[str, ...]]:
    """Validate opt-in, native Lean facade modules without rewriting legacy entry points."""
    specs = {
        ".".join(path.relative_to(root).with_suffix("").parts): path
        for path in sorted((root / "CnLaw").rglob(f"{EXPORT_NAME}.lean"))
        if is_directory_exports(path)
    }
    available = set(leaves)
    graph: dict[str, tuple[str, ...]] = {}
    for module, path in specs.items():
        prefix = module.rsplit(".", 1)[0] + "."
        imports: dict[str, None] = {}
        lines = [
            line.strip()
            for line in strip_comments(path.read_text(encoding="utf-8")).splitlines()
            if line.strip()
        ]
        use_module = bool(lines and lines[0] == "module")
        if use_module:
            lines.pop(0)
        import_keyword = "public import" if use_module else "import"
        for line in lines:
            match = re.fullmatch(import_keyword + r"[ \t]+([A-Za-z_][A-Za-z_0-9.]*)", line)
            if not match or not match[1].startswith(prefix):
                raise ValueError(f"{path}: expected '{import_keyword}' of a direct child, got {line!r}")
            dependency = match[1]
            child = dependency[len(prefix):]
            if "." not in child and dependency in available:
                pass
            elif not (
                child.count(".") == 1
                and child.endswith(f".{EXPORT_NAME}")
                and dependency in specs
            ):
                raise ValueError(f"{path}: {dependency} is not a direct module or a child directory's export entry")
            if dependency in imports:
                raise ValueError(f"{path}: duplicate directory export {dependency}")
            imports[dependency] = None
        graph[module] = tuple(imports)

    return graph


def direct_imports(clean_header: str) -> tuple[str, ...]:
    """Read Lean dependencies from a header with comments and strings removed."""
    found: list[str] = []
    for line in clean_header.splitlines():
        line = line.strip()
        if not line or line in {"module", "prelude"}:
            continue
        match = _IMPORT.fullmatch(line)
        if not match:
            break
        found.extend(match[1].split())
    return tuple(found)


def plan_imports(
    root: Path,
    leaves: list[str],
    group_directory: Callable[[tuple[str, ...]], bool] | None = None,
) -> dict[str, tuple[str, ...]]:
    """Plan one umbrella per active directory, preserving the order within each."""
    if len(leaves) != len(set(leaves)):
        raise ValueError("Duplicate CnLaw source module")
    cnlaw = root / "CnLaw"
    owned: dict[str, Path] = {}
    paths: dict[str, Path] = {}
    for path in cnlaw.rglob("*.lean"):
        key = path.relative_to(root).as_posix().casefold()
        paths[key] = path
        if is_owned(path):
            owned[key] = path

    groups: dict[str, dict[str, None]] = {"CnLaw": {}}
    planned_paths: dict[str, str] = {}
    for leaf in leaves:
        parts = leaf.split(".")
        if len(parts) < 2 or parts[0] != "CnLaw":
            raise ValueError(f"Not a CnLaw source module: {leaf}")
        key = module_path(root, leaf).relative_to(root).as_posix().casefold()
        if key in owned:
            continue
        parent = "CnLaw"
        for depth in range(2, len(parts)):
            directory = tuple(parts[:depth])
            if group_directory is not None and not group_directory(directory):
                continue
            aggregate = ".".join((*directory, AGGREGATE_NAME))
            key = module_path(root, aggregate).relative_to(root).as_posix().casefold()
            if key in paths and (key not in owned or paths[key] != module_path(root, aggregate)):
                raise ValueError(f"Reserved aggregate path already occupied: {paths[key]}")
            previous = planned_paths.setdefault(key, aggregate)
            if previous != aggregate:
                raise ValueError(f"Case-insensitive aggregate collision: {previous} vs {aggregate}")
            groups[parent][aggregate] = None
            groups.setdefault(aggregate, {})
            parent = aggregate
        groups[parent][leaf] = None
    return {group: tuple(imports) for group, imports in groups.items()}


def render_imports(dependencies: tuple[str, ...]) -> str:
    """The marker is required before existing umbrella files can be overwritten."""
    return MARKER + "\n" + "".join(f"import {module}\n" for module in dependencies)


def validate_imports(
    root: Path,
    leaves: list[str],
    graph: dict[str, tuple[str, ...]],
    strip_comments: Callable[[str], str],
    *,
    exports: dict[str, tuple[str, ...]] | None = None,
) -> None:
    """Require the exact legacy leaf coverage and reject all reachable import cycles."""
    exports = exports or {}
    visited: set[str] = set()
    active: list[str] = []
    active_set: set[str] = set()
    explicit: set[str] = set()

    def walk(module: str) -> None:
        if module in active_set:
            cycle = active[active.index(module):] + [module]
            raise ValueError(f"Lean import cycle: {' -> '.join(cycle)}")
        if module in visited:
            return

        path = module_path(root, module)
        if module in graph:
            edges = graph[module]
            explicit.update(dep for dep in edges if dep not in graph)
        elif module in exports:
            edges = exports[module]
        elif path.is_file():
            edges = direct_imports(strip_comments(path.read_text(encoding="utf-8")))
        elif module.startswith("CnLaw."):
            raise ValueError(f"Missing CnLaw import: {module}")
        else:
            return

        active.append(module)
        active_set.add(module)
        for dep in edges:
            walk(dep)
        active_set.remove(module)
        active.pop()
        visited.add(module)

    walk("CnLaw")
    expected = set(leaves) - set(graph)
    if explicit != expected or not set(graph) <= visited:
        missing = sorted(expected - explicit)
        extra = sorted(explicit - expected)
        unreachable = sorted(set(graph) - visited)
        raise ValueError(
            f"Changed CnLaw registry coverage: missing={missing}, extra={extra}, "
            f"unreachable aggregates={unreachable}"
        )

    for module in exports:
        walk(module)
