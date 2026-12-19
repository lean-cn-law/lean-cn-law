"""Elaborate registered EOF tests in the editor's unsaved Lean document."""

from pathlib import Path, PurePosixPath

from check_term_import_cycles import PreviewBuffer, import_insertion
from lean_module_path import module_name_for_path, source_path_for_module, valid_module_name
from verification.embedded_article_inventory import ARTICLE_TESTS
from verification.embedded_article_tests import START, END, extract_embedded_tests

ROOT = "CnLaw/Semantics/Constitution/"
REGISTERED = {ROOT + name for name in ARTICLE_TESTS}


def _imports(lines: list[str]) -> list[str]:
    """Remove only a leading run of single-module imports, keeping line numbers."""
    names = []
    for index, line in enumerate(lines):
        text = line.strip()
        if not text:
            continue
        if not text.startswith("import "):
            break
        name = text[7:].strip()
        if not valid_module_name(name):
            raise ValueError(f"unsupported embedded import: {text}")
        names.append(name)
        lines[index] = line[len(line.rstrip("\r\n")):]
    return names


def with_tests(root: Path, relative: str, buffer: PreviewBuffer) -> PreviewBuffer:
    if relative not in REGISTERED:
        return buffer
    extract_embedded_tests(buffer.text)
    lines = buffer.text.splitlines(keepends=True)
    start = next(i for i, line in enumerate(lines) if line.rstrip("\r\n") == START)
    stop = next(i for i, line in enumerate(lines) if line.rstrip("\r\n") == END)
    header, body = lines[:start], lines[start+1:stop]
    owner = module_name_for_path(PurePosixPath(relative))
    modules = _imports(body)
    if modules.count(owner) != 1:
        raise ValueError(f"expected one test import of {owner}")
    modules.remove(owner)
    imports, extras = [], []
    # Some downstream modules import this very article. Their commands must
    # see the live declarations, never the last saved copy of the article.
    for name in modules:
        path = root / source_path_for_module(name)
        if name.startswith(("CnLaw.", "CnLawNormVerify.")) and path.is_file():
            helper = path.read_text(encoding="utf-8").splitlines(keepends=True)
            deps = _imports(helper)
            if owner in deps:
                imports.extend(dep for dep in deps if dep != owner)
                extras.extend(("".join(helper) + "\n").splitlines(keepends=True))
                continue
        imports.append(name)
    prefix = "".join(header)
    at, added = import_insertion(prefix, imports)
    line = prefix[:at].count("\n") if added else buffer.insertion_line
    if added and buffer.inserted_lines and line != buffer.insertion_line:
        raise ValueError("incompatible editor import positions")
    hidden = added.count("\n") + buffer.inserted_lines
    text = prefix[:at] + added + prefix[at:] + "".join(extras) + "\n" + "".join(body) + "\n"
    return PreviewBuffer(text, line, hidden, start + added.count("\n"), len(extras))
