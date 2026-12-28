"""Body audit adapted from the earlier study in impact/audit.py and lean/Inspect.lean.
The original repo commit and inputs are pinned in inputs/pins.json.
"""

import collections
import json
import re
import subprocess as sp
import sys
from pathlib import Path

from build import ENV, PINS, ROOT, SOURCES, SRC, sha

if not __debug__:
    raise RuntimeError("Assertions required")
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}
UTILITY = {"TrialCmd", "MaskTrial", "ReverseGrid", "CaseCmd", "RegionCmd"}
RECYCLED = {x["module"]: "upstream" if x["upstream"] != "-" else "research" for x in PINS}


def collect():
    entries = {}
    private = []
    for mod, src in SOURCES.items():
        names = []
        code = src.read_text("utf8")
        assert ("def main " in code) == (mod in UTILITY), mod
        assert "lemma " not in code
        for line_no, line in enumerate(code.splitlines(), 1):
            if line.startswith("namespace "):
                names.append(line.split()[1])
            if line.startswith("end "):
                assert names.pop() == line.split()[1]
            m = re.match(r"^(private )?theorem ([\w'.]+)", line)
            if not m:
                continue
            assert mod not in UTILITY
            name = ".".join(names + [m[2]])
            if m[1]:
                private.append(name)
                continue
            assert name not in entries
            entries[name] = (mod, line_no, RECYCLED.get(mod, "new"))
        assert not names, mod
    return entries, private


def run(script):
    p = sp.run(
        ["lean", "-j2", "--stdin"],
        input=script.encode(),
        env=ENV,
        cwd=SRC,
        stdout=sp.PIPE,
        stderr=sp.STDOUT,
        timeout=140,
    )
    result = p.stdout.decode("utf8")
    if p.returncode or "warning:" in result or "error:" in result:
        e = "\n".join(
            line for line in result.splitlines() if not line.startswith(("AX|", "EDGE|", "'"))
        )
        raise RuntimeError(e[:1400] or result[:550])
    return result


def chart(out, entries, ax, private):
    template = (ROOT / "inputs/Inspect.template").read_text("utf8")
    roots = sorted(set(SOURCES) - UTILITY)
    script = template.replace("@ROOTS@", ",".join("" + chr(96) + m for m in roots))
    (out / "Inspect.lean").write_text(script)
    raw = run(script)
    (out / "body.log").write_text(raw)
    decl = {}
    owner = {}
    extra = {}
    kernel = {}
    for line in raw.splitlines():
        p, m, n, *s = line.split("|")
        if p == "AX":
            assert len(s) == 1 and n not in kernel
            k = set(filter(None, s[0].split(",")))
            assert k <= ALLOWED, (n, k)
            kernel[n] = k
            if n not in entries:
                extra[n] = sorted(k)
        else:
            assert p == "EDGE" and len(s) == 3 and n not in decl
            t, r, typ = s
            owner[n] = (m, t)
            decl[n] = set(filter(None, r.split(",")))
    for n, (m, _, _) in entries.items():
        assert owner[n] == (m, "true") and ax[n] == kernel[n], n
    named_private = {}
    for n in private:
        hits = [x for x in kernel if x.endswith("." + n) or n == x]
        assert len(hits) == 1, (n, hits)
        named_private[n] = hits[0]

    def reach(src, stop):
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

    immediate = {k: reach(k, True) for k in entries}
    graph = {k: reach(k, False) for k in entries}
    required = {
        "Precheck.age_gate": [
            "Precheck.window_iff",
            "ImpactAge.band",
            "ImpactAge.direction",
            "ImpactAge.endpoints",
            "CnLaw.Semantics.CriminalApplicability.age_bands",
        ],
        "CaseBridge.grouping": [
            "CaseBridge.conditional_amount",
            "Precheck.base_value",
            "CnLaw.Semantics.FoodSafetyTenfold.art148_tenfold_at_least_100_yuan_no_floor_topup",
            "CnLaw.Semantics.FoodSafetyTenfold.art148_tenfold_below_100_yuan_hits_floor",
        ],
        "CaseBridge.bill_is_not_receipt": [
            "CnLaw.Semantics.ThirdPartyWorkInjury.medical_exception_exact"
        ],
        "ManyValues.medical_injective": [
            "CnLaw.Semantics.ThirdPartyWorkInjury.medical_exception_exact"
        ],
        "Preimage.penalty_exact": [
            "CnLaw.Semantics.AdministrativePenaltyCapacity." + n + "_iff"
            for n in ["noPenalty", "mustLessen", "mayLessen", "mustPenalize", "noRule"]
        ],
        "Preimage.end_to_end": [
            "Preimage.link",
            "Preimage.paid_exact",
            "TargetIndex.least",
            "TargetIndex.release",
            "Safe46.correct_iff",
            "TargetIndex.accurate",
            "Frontier.complete",
        ],
        "Selector.replay": [
            "TargetIndex.sound",
            "Selector.reflect",
            "Selector.trim_ok",
            "Frontier.finite_cover",
        ],
        "Selector.optimum": [
            "Selector.guarded",
            "TargetIndex.accurate",
            "Safe46.correct_iff",
            "Selector.trimmed",
        ],
        "Frontier.same_min": ["Frontier.forced", "Frontier.complete"],
        "Bounds.least": ["Bounds.every", "Safe46.robust_iff", "Safe46.bounds"],
        "Bounds.fronts": ["Bounds.every", "TargetIndex.member"],
        "Bounds.more": ["Resolution.more_iff"],
        "Updates.deletion_impossible": ["Updates.deletion_pair"],
        "RoleResidual.minimal": [
            "Resolution.more_iff",
            "RoleResidual.classify",
            "RoleResidual.changes",
        ],
        "Resolution.colours": ["TargetIndex.all_colours", "Frontier.complete"],
        "Resolution.cannot_decode": ["Resolution.same_invalidations", "Resolution.single_iff"],
        "Suite.upper": ["Suite.exact_suite", "Suite.coverage"],
        "Suite.lower": ["Suite.exact_suite", "Suite.safety"],
        "Suite.exact_suite": ["Suite.safety", "Suite.coverage", "Frontier.anti"],
        "Suite.bridge": ["Region.decode", "Region.included", "Region.nonzero"],
        "Region.policy": ["Region.exactBit", "Region.conservative", "Safe46.least"],
        "Region.key_obligation": ["Preimage.at_iff"],
        "Region.joint_reuse": ["Region.exactBit", "Region.joint", "Region.included"],
        "Region.singletons": ["Region.singleton", "Region.decode"],
        "Revocation.exact_reopen": [
            "Revocation.cut_iff",
            "Revocation.exposes",
            "Updates.withdraw_query",
            "TargetIndex.accurate",
        ],
        "Revocation.necessary_signal": ["Revocation.exposes", "TargetIndex.sound"],
        "Revocation.budget": ["Revocation.cut_iff", "Revocation.exposes"],
        "Revocation.finite_proofs": ["Frontier.finite_cover"],
        "Revocation.typed": ["Frontier.complete"],
        "Anchors.one_edit": ["Anchors.anchor_two"],
        "Anchors.act_matters": [
            "CnLaw.Semantics.ThirdPartyWorkInjury.recognition_compensation_ground"
        ],
    }
    missing = {
        k: sorted(set(v) - set(graph[k]))
        for k, v in required.items()
        if not set(v) <= set(graph[k])
    }
    (out / "roots.json").write_text(
        json.dumps(
            dict(required=required, closures={k: graph[k] for k in required}, missing=missing),
            indent=2,
            sort_keys=True,
        )
        + "\n"
    )
    assert not missing, missing
    (out / "dependencies.tsv").write_text(
        "consumer\tupstream\n"
        + "".join(a + "\t" + b + "\n" for a in immediate for b in immediate[a])
    )
    (out / "kernel-extra.json").write_text(
        json.dumps(dict(private=named_private, internal=extra), indent=2, sort_keys=True) + "\n"
    )
    return dict(
        bodies=len(decl),
        kernelTheorems=len(kernel),
        extra=len(extra),
        private=len(named_private),
        publicBodyEdges=sum(map(len, immediate.values())),
        requiredLinks=sum(map(len, required.values())),
    )


def verify(out):
    entries, priv = collect()
    script = "import Suite\nimport Trial\n" + "".join(
        "#print axioms " + n + "\n" for n in entries
    )
    (out / "Audit.lean").write_text(script)
    raw = run(script)
    (out / "axioms.log").write_text(raw)
    got = re.findall(
        r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", raw
    )
    assert [n for n, _ in got] == list(entries), (len(got), len(entries))
    table = "group\tmodule\tfile\tline\ttheorem\taxioms\tsha256\n"
    groups = collections.Counter()
    ax = {}
    dig = {m: sha(p) for m, p in SOURCES.items()}
    for n, v in got:
        args = [q.strip() for q in v.split(",")] if v else []
        ax[n] = set(args)
        assert ax[n] <= ALLOWED, (n, v)
        mod, line, g = entries[n]
        groups[g] += 1
        if not args:
            groups[g + "_none"] += 1
        table += (
            "\t".join(
                [
                    g,
                    mod,
                    SOURCES[mod].relative_to(ROOT).as_posix(),
                    str(line),
                    n,
                    ",".join(sorted(args)) or "none",
                    dig[mod],
                ]
            )
            + "\n"
        )
    (out / "proofs.tsv").write_text(table)
    meta = dict(
        modules=len(SOURCES),
        utility=sorted(UTILITY),
        proofModules=len(SOURCES) - len(UTILITY),
        public=len(got),
        groups=groups,
        **chart(out, entries, ax, priv),
    )
    (out / "audit.json").write_text(json.dumps(meta, sort_keys=True, indent=2) + "\n")
    print("Audit PASS", meta)


if __name__ == "__main__":
    verify(Path(sys.argv[1]).resolve())
