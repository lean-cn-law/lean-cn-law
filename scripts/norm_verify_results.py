"""Run the Constitution 96(2) pilot. Only the receiver can produce a verdict.

Use python3 scripts/norm_verify_results.py for a local self-check (both packets exported here), or create a Batch,
export its request and call batch.receive(submitted, exported) in the same process.
The two packets carry obligations, never reviewer opinions or execution results.
"""
import argparse
from collections import Counter
from contextlib import redirect_stdout
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import uuid

from generation import build_norm_verify as gen
from build_review import active_blocks

MODEL = "CnLaw.Semantics.Constitution.LocalOrgans.standingCommitteeScope"
MODULE = "CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Establishment"
OWNER = "CnLaw.Generated.Constitution.NormVerify"
SOURCE = "NormSemanticsPilot.constitution"
OBJECT = dict(law="cn_01_001", edition="2018-03-11", article=96, suffix=0,
              paragraph="2", kind="scope", declaration=MODEL, module=MODULE)
REVIEW = MODEL + "Review"
# The existing Lean witness returns a positional vector. A changed definition
# requires a new audit of the position-to-name mapping, even at the same arity.
BODY_SHA = "63d202cdd1ae84965e4319a5e16d285772a52d4c0c46f364520427d1ce441f56"
POSITIONS = (
    "original", "identity", "higher-level", "all-levels", "unknown-level",
    "unknown-exception", "unknown-scope", "empty-items", "unread-position",
    "missing-edition", "reading", "missing-methods", "missing-quotation",
    "missing-conclusion",
)
INVENTORY = Path(__file__).with_name("norm_verify_scope_inventory.json")
IMPORTS = (MODULE, "CnLawNormVerify.Adapter", "CnLawNational.N.Constitution.S001",
           "CnLawNational.S.Constitution.S001")
_CALL = f"{REVIEW} {MODEL} {SOURCE}"


def _execute(source):
    """Keep the all-true guard in the full build, outside this diagnostic run."""
    subprocess.run(["lake", "build", *IMPORTS], cwd=gen.ROOT, check=True, stdout=sys.stderr)
    with tempfile.TemporaryDirectory() as tmp:
        output = Path(tmp) / "results.json"
        driver = Path(tmp) / "Review.lean"
        driver.write_text(
            source + f"#eval IO.FS.writeFile {json.dumps(str(output), ensure_ascii=False)} "
            f"(Lean.toJson ({_CALL})).compress\n", encoding="utf-8")
        subprocess.run(["lake", "env", "lean", str(driver)], cwd=gen.ROOT, check=True, stdout=sys.stderr)
        return json.loads(output.read_text(encoding="utf-8"))


def _resolve(registrations):
    rows = gen.scan_compiled_bindings((MODULE,), build_stdout=sys.stderr)
    matches = [b for b in map(json.loads, rows.splitlines())
               if b.get("declaration") == MODEL and b.get("kind") == "scope"]
    if len(matches) != 1 or not _same_object({k: matches[0].get(k) for k in OBJECT}):
        return "object", None
    sources = gen.registered_sources(registrations)
    pending = []
    calls = gen.resolve_discovered(matches, sources, registrations,
                                   on_pending=lambda _, reason: pending.append(reason))
    if pending:
        return pending[0], None
    expected = {"function": REVIEW, "arguments": [
        {"declaration": MODEL}, {"declaration": SOURCE}]}
    if calls != {OWNER: [expected]}:
        return "assembly", None
    leaf = gen.ROOT.joinpath(*OWNER.split(".")).with_suffix(".lean").read_text(encoding="utf-8")
    snapshot = "\n".join(gen.render_snapshot(sources[SOURCE])[1:])
    imports = [f"import {name}" for name in IMPORTS]
    if not active_blocks(leaf, [*imports, snapshot]):
        return "source/version", None
    # Compile exactly the audited section and the current snapshot (including
    # its identity guards). Never run arbitrary text supplied by either packet.
    section = gen.reviewed_sections()[MODEL.rsplit(".", 1)[0]]
    start = section.index("def standingCommitteeScopeReview ")
    body = section[start:section.index("\n\n", start)]
    guard = ("#guard (fun results : List Bool => !results.isEmpty && results.all id)\n"
             f"  ({REVIEW}\n    {MODEL}\n    {SOURCE})")
    if hashlib.sha256(body.encode()).hexdigest() != BODY_SHA or not active_blocks(leaf, [section, guard]):
        return "review definition", None
    return None, "\n".join([*imports, "", snapshot, "", section, ""])


def _same_object(value):
    return (isinstance(value, dict) and value.keys() == OBJECT.keys()
            and all(type(value[k]) is type(v) and value[k] == v for k, v in OBJECT.items()))


class Batch:
    """One local run. A new receiver always creates its own batch identity."""

    def __init__(self):
        self._id = uuid.uuid4().hex

    def export(self):
        return {"batch": self._id, "object": dict(OBJECT), "conditions": list(POSITIONS)}

    def receive(self, submitted, exported, *, assemble_only=False):
        result = {"batch": self._id, "object": dict(OBJECT), "checks": []}
        # A missing checklist can permit preparation, an ambiguous source cannot.
        try:
            national = [s for s in gen.load_national_index() if s["law_id"] == OBJECT["law"]]
            if len(national) != 1:
                return dict(result, status="PENDING", reason="source/version")
            registrations = gen.load_registrations()
            candidates = [s for s in registrations["sources"] if s["declaration"] == SOURCE or
                          gen.source_matches(s, OBJECT["law"], OBJECT["edition"])]
            if (len(candidates) != 1 or candidates[0]["declaration"] != SOURCE
                    or not gen.source_matches(candidates[0], OBJECT["law"], OBJECT["edition"])):
                return dict(result, status="PENDING", reason="source/version")
        except (OSError, ValueError, KeyError, TypeError, AttributeError):
            return dict(result, status="ERROR", reason="registry")
        try:
            inventory = json.loads(INVENTORY.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            return dict(result, status="PENDING", reason="inventory")
        if (not isinstance(inventory, dict) or not isinstance(inventory.get("required"), list)
                or not all(isinstance(n, str) for n in inventory["required"])
                or not _same_object(inventory.get("object")) or inventory.get("review") != REVIEW
                or inventory.get("snapshot") != SOURCE
                or not inventory["required"] or len(set(inventory["required"])) != len(inventory["required"])):
            return dict(result, status="PENDING", reason="inventory mismatch")
        expected = Counter(inventory["required"])
        if Counter(POSITIONS) != expected:
            return dict(result, status="PENDING", reason="inventory mismatch")
        issues = {}
        for side, packet in (("submitted", submitted), ("exported", exported)):
            if (not isinstance(packet, dict) or packet.keys() != self.export().keys()
                    or packet["batch"] != self._id or not _same_object(packet["object"])):
                return dict(result, status="REJECTED", reason=side + " identity or fields")
            names = packet["conditions"]
            if not isinstance(names, list) or not all(isinstance(n, str) for n in names):
                return dict(result, status="REJECTED", reason=side + " conditions")
            actual = Counter(names)
            if actual != expected:
                issues[side] = {"missing": sorted((expected - actual).elements()),
                                "extra": sorted((actual - expected).elements())}
        if issues:
            return dict(result, status="REJECTED", reason="conditions", issues=issues)
        try:
            with redirect_stdout(sys.stderr):
                reason, source = _resolve(registrations)
            if reason:
                return dict(result, status="PENDING", reason=reason)
            result.update(review=REVIEW, snapshot=SOURCE)
            if assemble_only:
                return dict(result, status="ASSEMBLED")
            values = _execute(source)
        except gen.MissingNationalSource as exc:
            reason = "Norm unavailable" if exc.snapshot == SOURCE else "registry"
            return dict(result, status="ERROR", reason=reason)
        except (KeyError, TypeError):
            return dict(result, status="ERROR", reason="registry")
        except (OSError, ValueError, subprocess.CalledProcessError) as exc:
            return dict(result, status="ERROR", reason=str(exc))
        if (not isinstance(values, list) or len(values) != len(POSITIONS)
                or any(type(v) is not bool for v in values)):
            return dict(result, status="ERROR", reason="invalid Lean vector")
        result["checks"] = [{"name": n, "passed": v} for n, v in zip(POSITIONS, values)]
        return dict(result, status="PASS" if all(values) else "FAIL")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--assemble-only", action="store_true")
    args = parser.parse_args()
    batch = Batch()
    result = batch.receive(batch.export(), batch.export(), assemble_only=args.assemble_only)
    print(json.dumps(dict(result, mode="self-check"), ensure_ascii=False))
    return 0 if result["status"] == ("ASSEMBLED" if args.assemble_only else "PASS") else 1


if __name__ == "__main__":
    sys.exit(main())
