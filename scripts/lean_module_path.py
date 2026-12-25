"""Encode and validate ordinary and numbered Lean module components."""
from pathlib import Path, PurePosixPath
import re

_PLAIN = r"[A-Za-z_][A-Za-z_0-9]*"
_NUMBERED = r"[0-9]{1,3}-[A-Za-z][A-Za-z_0-9]*"
_COMPONENT = rf"(?:{_PLAIN}|«{_NUMBERED}»)"
_MODULE = re.compile(rf"{_COMPONENT}(?:\.{_COMPONENT})*")


CNLAW_IMPORT = re.compile(
    rf"^\s*(?:(?:public|meta)\s+)*import\s+(?:all\s+)?(CnLaw(?:\.{_COMPONENT})+)(?=\s|$)",
    re.MULTILINE,
)


def valid_module_name(name: str) -> bool:
    return _MODULE.fullmatch(name) is not None


def module_name_for_path(path: PurePosixPath) -> str:
    if path.suffix != ".lean" or path.is_absolute():
        raise ValueError(f"Unsupported Lean module path: {path}")
    parts = []
    for part in path.with_suffix("").parts:
        if re.fullmatch(_PLAIN, part):
            parts.append(part)
        elif re.fullmatch(_NUMBERED, part):
            parts.append(f"«{part}»")
        else:
            raise ValueError(f"Unsupported Lean module path: {path}")
    if not parts:
        raise ValueError(f"Unsupported Lean module path: {path}")
    return ".".join(parts)


def source_path_for_module(name: str) -> PurePosixPath:
    """Invert the canonical module spelling; delimiters are not path characters."""
    if not valid_module_name(name):
        raise ValueError(f"Unsupported Lean module name: {name}")
    parts = [part[1:-1] if part.startswith("«") else part for part in name.split(".")]
    return PurePosixPath(*parts).with_suffix(".lean")


def project_modules_from_sources(root: Path, source_paths: str, *,
                                 lean_root: PurePosixPath | None = None) -> list[str]:
    """Convert Lean's actual --src-deps output into local Lake targets.

    External dependency paths are not separate local project targets.
    lean_root is the repository mount as seen by a WSL Lean invocation.
    """
    root = root.resolve()
    modules = []
    for name in source_paths.splitlines():
        if not name.strip():
            continue
        if lean_root is not None:
            path = PurePosixPath(name.strip())
            if not path.is_relative_to(lean_root):
                continue
            relative = path.relative_to(lean_root)
        else:
            path = (root / name.strip()).resolve()
            if not path.is_relative_to(root):
                continue
            relative = PurePosixPath(path.relative_to(root).as_posix())
        if relative.suffix == ".lean" and relative.parts and relative.parts[0] in {
            "CnLaw", "CnLawNormVerify", "CnLawNational", "CnLawNorm"
        }:
            modules.append(module_name_for_path(relative))
    return list(dict.fromkeys(modules))
