"""Independent composition tests; synthetic graphs are NOT Lean execution."""
from copy import deepcopy
from contextlib import redirect_stdout
import io
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import build_review as review
import review_exchange as exchange
import review_impact as impact
import review_queue as queue
import review_binding_followup as followup


def fixture():
    row = dict(id="primary", edition="fixture", dep="example", title="same title",
               headline="same question", summary="same material", aliases=[], other=[],
               theorems=["Example.proof"], evidence=dict(files=["Example.lean"],
                   sources=[["fixture", "primary"]], theorems=["Example.proof"]))
    row["key"] = review.question_key(row)
    data = dict(edition="fixture", groups=[[row], [], [], []])
    graph = {name: dict(type="a" * 64, value="b" * 64, deps=deps) for name, deps in (
        ("Example.proof", ["Example.binding"]), ("Example.binding", []))}
    pair = []
    for head in ("1" * 40, "2" * 40):
        snap = impact.snapshot(data, head)
        snap["declarations"] = deepcopy(graph)
        pair.append(impact.decode(impact.encode(snap)))
    binding = dict(module="Example", declaration="Example.binding", kind="scope",
                   registration="pending", law="fixture", title="fixture only", edition="v1",
                   article=1, suffix=0, paragraph="", quotation="synthetic", reading="declared",
                   models=[], modelTypes=[], supporting=[], readingDetail=dict(
                       methods=["literal"], conclusion="fixture", scopeNote="old scope",
                       assumptions=[], externalFacts=[], supports=[]))
    rows = [[binding], [deepcopy(binding)]]
    rows[1][0]["readingDetail"]["scopeNote"] = "new scope"
    return pair, rows, list(exchange.packets(data))


def simulated_report(pair):
    """Hand-written expected association; no replacement binding algorithm."""
    match = dict(binding="Example.binding", anchor="Example.binding",
                 relation="binding_dependency", path=["Example.proof", "Example.binding"],
                 reasons=["reading_detail_changed"], definitions=[], via_definitions=[])
    return dict(before={key: pair[0][key] for key in ("head", "edition")},
                after={key: pair[1][key] for key in ("head", "edition")},
                affected=[dict(question="primary", before=[deepcopy(match)], after=[deepcopy(match)])],
                changes=[dict(binding="Example.binding", reasons=["reading_detail_changed"])],
                unmatched_changes=[], assessment="review_required", coverage_complete=True,
                definition_comparison="available", uncompiled_sides=[], limits={},
                coverage={side: dict(question_count=1, unresolved={}) for side in ("before", "after")})


class CompositionTests(unittest.TestCase):
    def setUp(self):
        self.pair, self.rows, self.packets = fixture()
        self.report = simulated_report(self.pair)
        self.base = impact.compare(*self.pair)

    def bundle(self, packets=None):
        with patch.object(followup, "compare_bindings", return_value=self.report):
            return queue.build_bundle(*self.pair, None, self.packets if packets is None else packets,
                                      binding_pair=tuple(zip(self.pair, self.rows)))

    def test_minimal_scope_only_change_adds_one_question_with_both_paths(self):
        self.assertEqual(self.base["affected"], {})
        old, _ = queue.build_bundle(*self.pair, None, self.packets)
        new, packets = self.bundle()
        self.assertEqual(old["queue"], [])
        self.assertEqual([row["id"] for row in new["queue"]], ["primary"])
        self.assertEqual(packets, self.packets)
        self.assertEqual(new["queue"][0]["key"], self.packets[0]["key"])
        self.assertEqual(new["queue"][0]["material"], [])
        for side in ("before", "after"):
            self.assertEqual(new["queue"][0]["bindings"][side][0]["path"],
                             ["Example.proof", "Example.binding"])

    def test_material_and_multiple_binding_reasons_are_one_primary(self):
        self.pair[1]["questions"]["primary"]["primary"]["headline"] = "changed"
        self.base = impact.compare(*self.pair)
        second = deepcopy(self.report["affected"][0]["after"][0])
        second.update(binding="Example.other", relation="model_candidate", anchor="Example.model",
                      path=["Example.proof", "Example.model"], reasons=["source_edition_changed"])
        self.report["affected"][0]["after"].append(second)
        result = followup.combine(self.base, self.report)
        self.assertEqual(list(result["affected"]), ["primary"])
        row = result["affected"]["primary"]
        self.assertEqual(row["material"], ["primary.headline"])
        self.assertEqual([r["relation"] for r in row["bindings"]["after"]],
                         ["binding_dependency", "model_candidate"])
        self.assertEqual(row["bindings"]["before"][0]["path"], ["Example.proof", "Example.binding"])

    def test_original_report_validation_is_not_bypassed(self):
        bad = deepcopy(self.base)
        bad["affected"] = {"invented": dict(material=[], paths=[])}
        with self.assertRaisesRegex(ValueError, "report does not match"), \
                patch.object(followup, "compare_bindings") as comparison:
            queue.build_bundle(*self.pair, bad, self.packets, binding_pair=(1, 2))
        comparison.assert_not_called()

    def test_binding_only_uses_existing_packet_exclusions(self):
        for field, value, reason in (("reviewer", "private", "personal_record"),
                                    ("key", "old", "stale_key"),
                                    ("status", "confirmed", "unavailable"),
                                    ("claimed", True, "unavailable")):
            with self.subTest(field=field):
                packet = dict(self.packets[0], **{field: value})
                manifest, packets = self.bundle([packet])
                self.assertEqual(packets, [])
                self.assertEqual(manifest["excluded"], [dict(id="primary", reason=reason)])
        for packets, reason in (([], "missing_or_unavailable"),
                                (self.packets * 2, "duplicate_packet")):
            manifest, accepted = self.bundle(packets)
            self.assertEqual(accepted, [])
            self.assertEqual(manifest["excluded"][0]["reason"], reason)
        manifest, accepted = self.bundle([dict(self.packets[0], status="reopened", claimed=True)])
        self.assertEqual(len(accepted), 1)

    def test_unmatched_and_unresolved_are_retained_without_inventing_question(self):
        self.report["affected"] = []
        self.report["unmatched_changes"] = ["Pending.binding"]
        self.report["coverage_complete"] = False
        self.report["assessment"] = "incomplete"
        self.report["coverage"]["after"]["unresolved"] = {"primary": ["Missing.root"]}
        manifest, packets = self.bundle()
        self.assertEqual(packets, [])
        self.assertEqual(manifest["coverage"]["bindings"]["unmatched_changes"], ["Pending.binding"])
        combined = followup.combine(self.base, self.report)
        self.assertEqual(followup.unresolved_questions(combined), {"primary"})

    def test_unchanged_evidence_has_no_synthetic_reason(self):
        self.report.update(affected=[], changes=[], assessment="no_observed_change")
        result, packets = self.bundle()
        self.assertEqual(result["queue"], [])
        self.assertEqual(packets, [])
        self.assertEqual(result["coverage"]["bindings"]["assessment"], "no_observed_change")

    def test_wrong_interval_coverage_duplicates_and_relation_fail(self):
        mutations = [lambda r: r["before"].update(head="wrong"),
                     lambda r: r["coverage"]["before"].update(question_count=2),
                     lambda r: r["affected"].append(deepcopy(r["affected"][0])),
                     lambda r: r["affected"][0]["after"][0].update(relation="proved")]
        for mutate in mutations:
            report = deepcopy(self.report)
            mutate(report)
            with self.assertRaises(ValueError):
                followup.combine(self.base, report)

    def test_cache_identity_includes_duplicate_evidence_coverage_and_context(self):
        inputs = list(zip(self.pair, self.rows))
        result = followup.combine(self.base, self.report)
        original = followup.cache_identity(inputs, result, {"packets": self.packets})
        altered = deepcopy(inputs)
        altered[1][1][0]["readingDetail"]["methods"].append("literal")
        self.assertNotEqual(original, followup.cache_identity(altered, result, {"packets": self.packets}))
        result["binding_comparison"]["coverage_complete"] = False
        self.assertNotEqual(original, followup.cache_identity(inputs, result, {"packets": self.packets}))
        self.assertNotEqual(original, followup.cache_identity(inputs, result, {"packets": []}))

    def test_inputs_and_side_paths_are_not_mutated(self):
        originals = deepcopy((self.base, self.report, self.pair, self.rows, self.packets))
        manifest, _ = self.bundle()
        manifest["queue"][0]["bindings"]["after"][0]["path"].append("edit")
        self.assertEqual(originals, (self.base, self.report, self.pair, self.rows, self.packets))

    def test_absent_predecessor_is_incomplete_not_zero(self):
        with patch.object(followup.importlib, "import_module", side_effect=ModuleNotFoundError), \
                redirect_stdout(io.StringIO()) as out:
            self.assertEqual(followup.main(), 2)
        self.assertEqual(json.loads(out.getvalue()), dict(status="incomplete",
            reason="binding_prerequisites_missing", binding_comparison=None))


if __name__ == "__main__":
    unittest.main()
