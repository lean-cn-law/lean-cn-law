"""Run the trusted driver once, then perturb its public output in memory."""
import copy
import json
import unittest

from scripts import interpretation_impact as impact


class ImpactTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        impact.run("lake", "build", impact.PROPERTY, impact.LEGACY)
        output = impact.run("lake", "env", "lean", str(impact.DRIVER))
        cls.lines = output.splitlines()
        cls.observed = {(r["id"], r["claim"]): r for r in (
            json.loads(line[7:]) for line in cls.lines if line.startswith("IMPACT ")
        )}

    def test_complete_and_reordered(self):
        rows = impact.verify(self.lines)
        self.assertEqual(rows, impact.verify(reversed(self.lines)))
        self.assertEqual(len(rows), 49)
        self.assertEqual(sum(r["layer"] == "research_only" for r in rows), 5)
        index = {(r["id"], r["claim"]): r for r in rows}
        case = "legacy.waive.16.pair"
        self.assertEqual(index[case, "step"]["effect"], "unresolved")
        self.assertEqual(index[case, "retained"]["values"], [False, "unknown"])
        self.assertEqual(index[case, "join"]["values"], [False, False])
        self.assertEqual(index["property.unpaid.pair", "refund"]["effect"], "absorbed")
        self.assertEqual(index["property.unpaid.domain", "amount"]["effect"], "outside")
        self.assertEqual(index["property.paid.domain", "amount"]["reuse"], "collected = yes")

    def test_exact_coverage(self):
        lines = [line for line in self.lines if line.startswith("IMPACT ")]
        with self.assertRaisesRegex(ValueError, "missing claims"):
            impact.verify(lines[1:])
        with self.assertRaisesRegex(ValueError, "duplicate claim"):
            impact.verify(lines[1:] + lines[1:2])

    def test_misplaced_evidence(self):
        paid = "property.paid.pair"
        day = "legacy.waive.16.pair"
        classification = self.observed[paid, "classification"]
        for key, field, wrong, reason in [
            ((paid, "refund"), "proof", classification["proof"], "proof"),
            ((paid, "refund"), "target", classification["target"], "target"),
            ((day, "join"), "target", self.observed["legacy.waive.17.pair", "join"]["target"], "target"),
            ((day, "retained"), "values", [False, False], "values"),
            ((day, "step"), "direction", ["draftNotice", "caseDeath"], "direction"),
            (("property.cent.pair", "amount"), "values", [True, "unavailable"], "values"),
            (("property.zero.pair", "amount"), "values", [0, "unavailable"], "values"),
            (("property.unpaid.domain", "amount"), "values", ["unavailable"] * 2, "values"),
            ((paid, "refund"), "registered", True, "fields"),
            ((paid, "refund"), "axioms", ["unsupported"], "axiom"),
        ]:
            with self.subTest(key=key, field=field):
                data = copy.deepcopy(self.observed)
                data[key][field] = wrong
                with self.assertRaisesRegex(ValueError, reason):
                    impact.verify("IMPACT " + json.dumps(r) for r in data.values())
