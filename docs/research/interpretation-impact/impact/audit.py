"""Verify every public theorem in the listed modules, kernel dependency paths and typed names."""

import collections
import hashlib
import json
import os
import re
import subprocess as sp
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions required")
root = Path(__file__).resolve().parent
mods = json.loads((root / "modules.json").read_bytes())


def sha(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()


def at(mod):
    return Path(mod.replace(".", "/") + ".lean")


def output(p, s):
    if (root / p).exists():
        assert (root / p).read_bytes() == s.encode(), p
    else:
        (root / p).write_bytes(s.encode())


def lean(*args):
    p = sp.run(
        ["lean", *args],
        cwd=root,
        env=dict(os.environ, LEAN_PATH=str(root)),
        stdout=sp.PIPE,
        stderr=sp.STDOUT,
        timeout=140,
    )
    s = p.stdout.decode()
    if p.returncode != 0 or "warning:" in s or "error:" in s:
        raise RuntimeError(s[:1800])
    return s


def collect():
    entries = {}
    private = []
    for ix, mod in enumerate(mods):
        names = []
        code = (root / at(mod)).read_text("utf8")
        assert not re.search(r"\b(sorry|axiom|admit|native_decide|maxRecDepth)\b", code), mod
        for line_no, line in enumerate(code.splitlines(), 1):
            if line.startswith("namespace "):
                names.append(line.split()[1])
            if line.startswith("end "):
                assert names.pop() == line.split()[1]
            m = re.match(r"^(private )?theorem ([\w'.]+)", line)
            if not m:
                continue
            name = ".".join(names + [m[2]])
            if m[1]:
                private.append(name)
                continue
            assert name not in entries
            entries[name] = (
                mod,
                line_no,
                ("upstream" if ix < 2 else "retained" if ix < 4 else "new"),
            )
        assert not names
    return entries, private


def graph(entries):
    raw = lean("Inspect.lean")
    output("body.log", raw)
    decl = {}
    types = {}
    owner = {}
    for line in raw.splitlines():
        p, m, n, t, r, tt = line.split("|")
        assert p == "EDGE" and n not in decl
        decl[n] = set(filter(None, r.split(",")))
        types[n] = set(filter(None, tt.split(",")))
        owner[n] = (m, t)
    for n, (m, _, _) in entries.items():
        assert owner[n] == (m, "true"), (n, owner.get(n))

    def reachable(src, stop):
        seen = {src}
        leaves = set()
        queue = list(decl[src])
        while queue:
            k = queue.pop()
            if k in seen:
                continue
            seen.add(k)
            if k in entries:
                leaves.add(k)
                if stop:
                    continue
            queue.extend(decl.get(k, ()))
        return sorted(leaves)

    immediate = {k: reachable(k, True) for k in entries}
    graph = {k: reachable(k, False) for k in entries}
    required = {
        "Screen.verifiedPolicy": [
            "ImpactDispatch.endToEnd",
            "Registered.output",
            "Registered.minimal",
            "Routing.route_iff",
            "Safe46.correct_iff",
            "Signed.entails_iff",
            "Signed.ambiguous",
            "ImpactDispatch.correct",
            "ImpactAge.mask19",
            "ImpactAge.mask38",
            "ImpactAge.band",
            "CnLaw.Semantics.CriminalApplicability.age_bands",
        ],
        "Routing.unlinked": ["Recheck.mixed_of_diff", "Signed.ambiguous"],
        "Routing.retract": ["Safe46.subset_clear"],
        "PartialGate.ageAlternatives": [
            "PartialGate.possible",
            "PartialGate.possibleNot",
            "AgeCert.full",
        ],
        "AgeCert.tight": ["GateCert.fixes_iff", "AgeCert.full", "AgeCert.bitMeaning"],
        "ShortOrder.agePolicy": [
            "ShortOrder.dominance",
            "ShortOrder.cheaper",
            "ShortOrder.complete",
            "AgeCert.full",
            "AgeCert.bitMeaning",
        ],
        "Joint.different_iff": ["Joint.coarsen", "Joint.separate"],
        "Joint.undecided": ["Joint.coarsen", "Joint.finest"],
        "Hearing.provenance": ["Recheck.impossible"],
        "ImpactAge.incompleteCannotCollapse": [
            "CnLaw.Semantics.CriminalApplicability.lower_band_requires_approval"
        ],
    }
    for k, needed in required.items():
        assert set(needed) <= set(graph[k]), (k, sorted(set(needed) - set(graph[k])))
    output(
        "dependencies.tsv",
        "consumer\tupstream\n"
        + "".join(a + "\t" + b + "\n" for a in immediate for b in immediate[a]),
    )
    output(
        "roots.json",
        json.dumps(
            {"required": required, "closures": {k: graph[k] for k in required}},
            sort_keys=True,
            indent=2,
        )
        + "\n",
    )
    return len(decl), sum(map(len, immediate.values())), sum(map(len, required.values()))


def main():
    entries, priv = collect()
    script = "import Screen\n" + "".join("#print axioms " + n + "\n" for n in entries)
    output("Audit.lean", script)
    raw = lean("Audit.lean")
    found = re.findall(
        r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", raw
    )
    assert [n for n, _ in found] == list(entries), (len(entries), len(found), raw[:450])
    output("axioms.log", raw)
    tallies = collections.Counter()
    table = "group\tpath\tline\ttheorem\taxioms\tsha256\n"
    digests = {mod: sha(root / at(mod)) for mod in mods}
    for n, ax in found:
        values = [x.strip() for x in ax.split(",")] if ax else []
        assert set(values) <= {"propext", "Quot.sound", "Classical.choice"}, (n, ax)
        ax = ", ".join(values)
        m, line, g = entries[n]
        tallies[g] += 1
        if not ax:
            tallies[g + "_none"] += 1
        table += f"{g}\t{at(m).as_posix()}\t{line}\t{n}\t{ax or 'none'}\t{digests[m]}\n"
    output("proofs.tsv", table)
    objects, edges, checks = graph(entries)
    meta = dict(
        modules=len(mods),
        theorems=len(found),
        groups=tallies,
        not_individually_audited=priv,
        declarations_with_body=objects,
        first_theorem_edges=edges,
        required_links=checks,
    )
    output("audit.json", json.dumps(meta, sort_keys=True, indent=2) + "\n")
    print("audit PASS", meta)


if __name__ == "__main__":
    main()
