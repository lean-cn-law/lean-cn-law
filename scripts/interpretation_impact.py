"""Check interpretation consequences in a trusted checkout, without importing review decisions.

    python3 scripts/interpretation_impact.py
    python3 scripts/interpretation_impact.py --key legacy.waive.16.pair retained

Always run both modules and check the whole set before selecting a claim.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
DRIVER = Path("CnLawNormVerify/InterpretationImpact.lean")
PROPERTY = "CnLaw.Semantics.CivilCommercial.Contracts.PropertyOvercharge"
LEGACY = "CnLaw.Semantics.CivilCommercial.Succession.LegacyAcceptance"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def expectations():
    """Independent business expectations. Neither proof order nor output order is a key."""
    yes_no = ("yes", "no")
    missing = ("unavailable", "unavailable")
    rows = {}

    def add(start, case, **claims):
        scope = 'Fee' if case.startswith('property.') else 'Legacy'
        for index, (claim, pair) in enumerate(claims.items(), start):
            rows[case, claim] = (f'Impact.{scope}.row{index}', list(pair))

    add(1, "property.paid.pair", classification=yes_no, refund=yes_no,
        amount=(100, "unavailable"), available=(True, False))
    add(5, "property.paid.addition", refund=yes_no)
    add(6, "property.paid.same_id", refund=yes_no)
    add(7, "property.paid.equivalent", amount=(100, 100))
    add(8, "property.paid.domain", amount=(100, 100))
    add(9, "property.unpaid.pair", classification=yes_no, defense=yes_no, refund=("no", "no"))
    add(12, "property.unpaid.equivalent", refund=("no", "no"))
    add(13, "property.unpaid.domain", amount=("unavailable", "outside"))
    add(14, "property.unknown.pair", classification=("unknown", "no"),
        refund=("unknown", "no"), amount=missing)
    add(17, "property.outside.pair", classification=("outside", "outside"))
    for start, sample in [(18, "absent"), (21, "zero"), (24, "cent")]:
        add(start, f"property.{sample}.pair", classification=yes_no, refund=yes_no,
            amount=(1, "unavailable") if sample == "cent" else missing)

    join = ("exclude", "joinAsCoPlaintiff")
    add(27, "legacy.accept.75.pair", statementWindow=("late", "within"), step=join,
        retained=(False, True), join=(False, True))
    add(31, "legacy.accept.75.addition", step=join)
    add(32, "legacy.accept.75.same_id", step=join)
    add(33, "legacy.accept.75.equivalent", step=("exclude", "exclude"))
    for start, day, window in [(34, 75, "within"), (38, 15, "late"),
                               (42, 16, "unestablished"), (46, 17, "within")]:
        add(start, f"legacy.waive.{day}.pair", statementWindow=("late", window),
            step=("exclude", "needsEvidence" if day == 16 else "exclude"),
            retained=(False, "unknown" if day == 16 else False), join=(False, False))
    return rows


def direction(case):
    if case.startswith("legacy."):
        return ["caseDeath", "Review.alt" if case.endswith(".equivalent") else "draftNotice"]
    return ["strict", {"equivalent": "Fee.alt", "domain": "strict restricted"}.get(
        case.rsplit(".", 1)[1], "existingTerm")]


def effect(case, claim, values):
    if "outside" in values:
        return "outside"
    if "unavailable" in values:
        return "unavailable" if values[0] == values[1] else "availability_changed"
    if any(v in ("unknown", "unestablished", "needsEvidence") for v in values):
        return "unresolved"
    if values[0] != values[1]:
        return "changed"
    if (case == "property.unpaid.pair" and claim == "refund" or
            case in ("legacy.waive.75.pair", "legacy.waive.17.pair") and claim != "statementWindow"):
        return "absorbed"
    return "same_on_input"

def evidence(case, claim):
    topic, *facts, mode = case.split(".")
    if mode in ("domain", "equivalent"):
        layer = "research_only"
    else:
        layer = "fee_pending" if topic == "property" else "legacy_reading"
    info = {"layer": layer, "scenario": mode}
    if topic == "legacy":
        action, day = facts
        info["inputs"] = {"death": 0, "deathNotice": int(day), "knownBeforeDeath": True, "action": action,
                          "statement": 76, "inquiry": 140, "afterClosing": None,
                          "extension": False, "willing": False}
        info["dependsOn"] = "assessAt" if claim == "statementWindow" else "proceduralStep"
        if claim == "retained":
            info["conversion"] = "research: retained from procedural step"
    else:
        (sample,) = facts
        info["inputs"] = {
            "charge": "scopeExpansion" if sample == "outside" else "rateIncrease",
            "collectiveDecision": {"unknown": "unknown", "outside": "yes"}.get(sample, "no"),
            "contractBreach": sample == "outside",
            "lawBreach": False, "regulationBreach": False, "departmentalRuleBreach": False,
            "otherAdjustmentRequirements": True, "existingTermImplementation": sample != "outside",
            "unpaidDemand": sample == "unpaid", "illegalChargeDefenseRaised": True,
            "collected": sample != "unpaid", "refundRequested": True,
            "fen": {"absent": None, "zero": 0, "cent": 1, "unpaid": None}.get(sample, 100),
        }
        info["dependsOn"] = {
            "classification": "illegalChargeBinding", "defense": "defenseBinding",
            "refund": "refundBinding", "amount": "refundFenBinding",
            "available": "refundFenBinding.isSome",
        }[claim]
    if mode == "domain":
        info["reuse"] = "collected = yes" if sample == "paid" else "blocked: not collected"
    if mode == "equivalent":
        info["reuse"] = ("strict rewrite on rate increases" if topic == "property"
                         else "accept at 76, notice 75, inquiry 140 only")
    return info


def matches_target(row):
    """Lean checks the theorem expression. Also bind its rendering to the emitted case and answers."""
    topic, fact, *days, mode = row["id"].split(".")
    mode = "sameId" if mode == "same_id" else mode
    claim = row["claim"]
    if topic == "property":
        head = f"Fee.Checked Fee.Mode.{mode} Fee.Scenario.{fact} Fee.Claim.{claim}"

        def render(v):
            if v == "outside":
                return "none"
            if claim == "amount":
                return "(some none)" if v == "unavailable" else f"(some (some {v}))"
            if claim == "available":
                return f"(some {str(v).lower()})"
            return f"(some CnLaw.Semantics.PropertyOvercharge.Evidence.{v})"
    else:
        head = f"Legacy.Checked Legacy.Mode.{mode} Legacy.Kind.{fact} {days[0]} Legacy.Claim.{claim}"

        def render(v):
            if claim == "retained":
                return "none" if v == "unknown" else f"(some {str(v).lower()})"
            if claim == "join":
                return str(v).lower()
            result = "Window" if claim == "statementWindow" else "PartyStep"
            return f"CnLaw.Semantics.LegacyAcceptance.{result}.{v}"

    target = row["target"]
    return isinstance(target, str) and " ".join(target.split()) == " ".join(
        [head, *map(render, row["values"])]
    )


def unique_fields(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate JSON field: {key}")
        result[key] = value
    return result


def verify(lines):
    expected = expectations()
    accepted = {}
    for line in lines:
        if not line.startswith("IMPACT "):
            continue
        row = json.loads(line[7:], object_pairs_hook=unique_fields)
        if not isinstance(row, dict) or set(row) != {
            "id", "claim", "direction", "values", "target", "proof", "axioms"
        }:
            raise ValueError("unexpected evidence fields")
        case, claim = key = row["id"], row["claim"]
        if not isinstance(case, str) or not isinstance(claim, str) or key not in expected:
            raise ValueError(f"unknown claim: {key}")
        if key in accepted:
            raise ValueError(f"duplicate claim: {key}")
        proof, values = expected[key]
        if row["direction"] != direction(case):
            raise ValueError(f"wrong direction: {key}")
        # A cent must never compare equal to True, or an unknown value to zero.
        if json.dumps(row["values"]) != json.dumps(values):
            raise ValueError(f"wrong values: {key}")
        if row["proof"] != proof or not matches_target(row):
            raise ValueError(f"wrong proof or target: {key}")
        axioms = row["axioms"]
        if not isinstance(axioms, list) or not all(isinstance(a, str) and a in STANDARD for a in axioms):
            raise ValueError(f"invalid axiom dependencies: {key}")
        accepted[key] = dict(row, **evidence(case, claim), effect=effect(case, claim, values))
    missing = expected.keys() - accepted.keys()
    if missing:
        raise ValueError(f"missing claims: {sorted(missing)}")
    return [accepted[key] for key in expected]


def run(*cmd):
    return subprocess.run(cmd, check=True, cwd=ROOT, stdin=subprocess.DEVNULL,
                          stdout=subprocess.PIPE, encoding="utf-8").stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--key", nargs=2, metavar=("ID", "CLAIM"))
    args = parser.parse_args()
    if args.key and tuple(args.key) not in expectations():
        parser.error("unknown ID and claim")
    try:
        run("lake", "build", PROPERTY, LEGACY)
        rows = verify(run("lake", "env", "lean", str(DRIVER)).splitlines())
        if args.key:
            rows = [r for r in rows if [r["id"], r["claim"]] == args.key]
        files = [Path(m.replace(".", "/") + ".lean") for m in (PROPERTY, LEGACY)]
        files += [DRIVER, Path("scripts/interpretation_impact.py")]
        result = {
            "checkoutHead": run("git", "rev-parse", "HEAD").strip(),
            "localChanges": bool(run("git", "status", "--porcelain")),
            "lean": run("lean", "--version").strip(),
            "sha256": {p.as_posix(): hashlib.sha256((ROOT / p).read_bytes()).hexdigest() for p in files},
            "scope": "Fixed examples only. No official review, syntax binding or cross-commit event.",
            "limits": {
                "property": "Both sources pending. Only disputed surcharge in fen. No decision and unknown decision differ.",
                "legacy": "Extrapolation vs draft. needsEvidence is a conservative model step, not a legal requirement.",
            },
            "rows": rows,
        }
        print(json.dumps(result, ensure_ascii=False))
    except subprocess.CalledProcessError as error:
        print(error.stdout or "", file=sys.stderr)
        raise SystemExit(str(error)) from error
    except (OSError, ValueError) as error:
        raise SystemExit(str(error)) from error


if __name__ == "__main__":
    main()
