"""Check named theorems, logical axioms and selected paths through proof values."""

from collections import defaultdict, deque
import csv
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def parse(log):
    axioms, edges = {}, {}
    owners = defaultdict(set)
    observed = {}
    seen = set()
    for line in log.splitlines():
        kind, owner, name, record = line.split("|", 3)
        assert kind in ("AX", "EDGE") and (kind, owner, name) not in seen, line
        seen.add((kind, owner, name))
        key = kind, name
        if key in observed:
            # Generated equations can occur in two imports of the same kernel.
            assert re.search(r"\.eq_\d+$", name) and record == observed[key], key
        observed[key] = record
        if kind == "AX":
            names = set(filter(None, record.split(",")))
            assert names <= STANDARD, (name, names)
            axioms[name] = ",".join(sorted(names)) or "-"
        else:
            theorem, body, _type = record.split("|")
            assert theorem in ("true", "false")
            owners[name].add(owner)
            edges[name] = theorem == "true", set(filter(None, body.split(",")))
    assert {name for name, (is_theorem, _) in edges.items() if is_theorem} == axioms.keys()
    return axioms, edges, owners


def declarations(src):
    stack = []
    for line, text in enumerate(src.read_text("utf-8").splitlines(), 1):
        if text.startswith("namespace "):
            stack.append(text[10:].strip())
        elif text.startswith("end "):
            assert stack.pop() == text[4:].strip(), (src, line)
        match = re.match(r"^(private )?theorem\s+([^\s(:\[]+)", text)
        if match:
            name = ".".join(stack + [match[2]])
            yield line, bool(match[1]), name
    assert not stack


def reachable(edges, start):
    pending, visited = deque([start]), {start}
    while pending:
        for dep in edges[pending.popleft()][1]:
            if dep in edges and dep not in visited:
                pending.append(dep)
                visited.add(dep)
    return visited


def verify(logs):
    normal, alias = parse(logs["Inspect"]), parse(logs["InspectAlias"])
    found, names = [], set()
    for src in sorted((ROOT / "lean").glob("*.lean"), key=lambda p: p.stem):
        module = src.stem
        ax, _, owners = alias if module == "AliasMatch" else normal
        for line, private, short in declarations(src):
            matches = [
                n for n in ax if owners[n] == {module}
                and (n.startswith("_private.") and n.endswith("." + short) if private else n == short)
            ]
            assert len(matches) == 1, (module, short, matches)
            n = matches[0]
            assert n not in names
            names.add(n)
            found.append([module, str(line), "private" if private else "public", n, ax[n]])

    with (ROOT / "proofs.tsv").open(encoding="utf-8", newline="") as stream:
        header, *expected = csv.reader(stream, delimiter="\t")
        assert header == ["module", "line", "visibility", "declaration", "axioms"]
        assert found == expected and len(found) == 130
    with (ROOT / "inputs/paths.tsv").open(encoding="utf-8", newline="") as stream:
        header, *pairs = csv.reader(stream, delimiter="\t")
        assert header == ["source", "target"] and len(set(map(tuple, pairs))) == len(pairs) == 46
    for start, target in pairs:
        assert start in names and start != target
        assert target in reachable(normal[1], start), (start, target)
    private = sum(row[2] == "private" for row in found)
    pure = sum(row[4] == "-" for row in found)
    print(f"Named: {len(found)}, private: {private}, axiom-free: {pure}, body paths: {len(pairs)}")
