from contextlib import redirect_stdout
import copy
from io import StringIO
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import element_pairing as pairing


def rule(kind="duty", who="甲", *conditions):
    return ["CnLaw.NKind." + kind, who, list(conditions), [], "", "", "引文"]


class PairingTests(unittest.TestCase):
    def test_swaps_and_order_controls(self):
        data = {
            ("cn_01_001", "2", 2): [rule("duty", "甲", "A"), rule("duty", "乙", "B")],
            ("cn_01_001", "1-1", 1): [rule("duty", "甲", "A", "B"), rule("right", "甲", "B")],
        }
        before = copy.deepcopy(data)
        report = pairing.audit(data, details=True)
        self.assertEqual(data, before)
        self.assertEqual(report["tested"], 2)
        self.assertEqual(report["tests"]["swap_conditions"], {"fields_changed": 0, "bindings_changed": 2})
        self.assertEqual(report["tests"]["reverse_rules"], {"fields_changed": 0, "bindings_changed": 0})
        self.assertEqual([r["group"] for r in report["cases"]],
                         ["different_kind", "same_kind_different_actor"])
        self.assertEqual(report["cases"][0]["original"][0]["cond"], ["A", "B"])
        self.assertNotIn("cases", pairing.audit(data))

    def test_disjoint_exclusions(self):
        a = rule("duty", "甲方", "A", "B")
        pairs = [[a], [a, a, a], [a, rule("right", "乙", " \u200b")],
                 [a, rule("right", "乙", " B", "A", "A")], [a, rule("duty", "甲 方", "C")]]
        report = pairing.audit({("cn_01_001", str(i), 1): rows for i, rows in enumerate(pairs, 1)})
        self.assertEqual(report["paragraphs"], 5)
        self.assertEqual(report["selection"], {"two_rules": 3, "empty_condition": 1,
                         "same_conditions": 1, "same_kind_and_actor": 1,
                         "different_kind": 0, "same_kind_different_actor": 0})
        self.assertEqual(report["tested"], 0)

    def test_binding_normalizes_but_preserves_rule_multiplicity(self):
        a = rule("duty", "甲方", "A", "B")
        b = rule("duty", "甲 方", "B ", "A", "B")
        self.assertEqual(pairing.bindings([a]), pairing.bindings([b]))
        self.assertNotEqual(pairing.bindings([a]), pairing.bindings([a, b]))
        self.assertEqual(pairing.changes([a], [rule("duty", "甲方", "B")]),
                         {"fields_changed": True, "bindings_changed": True})

    def test_quote_alignment_is_independent_of_mutation_counts(self):
        data = {}
        for i, quotes in enumerate([("条件A且B", "5万元"), ("5万元", "条件 A且B"),
                                    ("A且B及5万元", "A且B及5万元"), ("A", "5万元"),
                                    ("A且B", "15万元")], 1):
            a, b = rule("duty", "甲", "A", "B"), rule("right", "乙", "5万元")
            a[-1], b[-1] = quotes
            data[("cn_01_001", "1", i)] = [a, b]
        report = pairing.audit(data, details=True)
        self.assertEqual(report["tested"], 5)
        self.assertEqual(report["quote_alignment"],
                         {"original_only": 1, "swapped_only": 1, "both": 1, "neither": 2})
        self.assertEqual(report["cases"][1]["quote_alignment"], "swapped_only")

    def test_cli_checks_compiled_ledger_before_reporting(self):
        law = "cn_01_001"
        index = {"statutes": [{"law_id": law}], "pinned_mirror_commit": pairing.elements.PINNED_COMMIT}
        coverage = {"pinned_mirror_commit": pairing.elements.PINNED_COMMIT,
                    "by_kind": {"right": 1, "duty": 1},
                    "totals": {"norms_compiled": 2, "paragraphs_covered": 1}}
        rules = [rule("right", "甲", "A"), rule("duty", "乙", "B")]
        dump = json.dumps([law, 1, 2, "3", rules]).encode()
        output = StringIO()
        with (patch.object(sys, "argv", ["element_pairing.py", "--details"]),
              patch.object(pairing.elements, "export", return_value=dump),
              patch.object(Path, "read_bytes", side_effect=[json.dumps(index).encode(),
                                                            json.dumps(coverage).encode()] * 2),
              redirect_stdout(output)):
            pairing.main()
            result = json.loads(output.getvalue())
            self.assertEqual(result["cases"][0]["article"], "1-2")
            self.assertEqual(result["cases"][0]["para"], 3)
            self.assertIsNone(result["quotes_checked"])
            with patch.object(pairing.elements, "export", return_value=b""):
                with self.assertRaisesRegex(ValueError, "coverage ledger"):
                    pairing.main()
