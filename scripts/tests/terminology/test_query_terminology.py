"""AI: The author lookup reads only the exported index."""
import importlib.util
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch
import subprocess
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).parents[2]))

SPEC = importlib.util.spec_from_file_location(
    "query_terminology", Path(__file__).parents[2] / "query_terminology.py"
)
assert SPEC and SPEC.loader
MODULE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(MODULE)


class TerminologyRefresh(unittest.TestCase):
    def fake_export(self, argv, **kwargs):
        self.assertEqual(["lake", "env", "lean"], argv[:3])
        self.assertIs(sys.stderr, kwargs["stdout"])
        kwargs["stdout"].write("warning: deprecated compatibility declaration\n")
        Path(kwargs["env"]["CNLAW_TERMINOLOGY_EXPORT_FILE"]).write_text(
            "".join(json.dumps({"section": section}) + "\n" for section in (
                "entries", "lexicalDefinitions", "fieldReferences", "nodeCompetitionProofs")),
            encoding="utf-8")

    def test_diagnostics_do_not_corrupt_export(self):
        with TemporaryDirectory() as directory:
            path = Path(directory) / "index.json"
            with patch.object(MODULE, "git", side_effect=["revision", "", "revision"]), \
                    patch.object(MODULE.subprocess, "run", side_effect=self.fake_export):
                MODULE.refresh(path, ["CnLaw"], from_compiled=True)
            self.assertEqual("revision", json.loads(path.read_text(encoding="utf-8"))["commit"])

    def test_failed_or_missing_export_does_not_replace_index(self):
        def failed_export(argv, **kwargs):
            self.fake_export(argv, **kwargs)
            raise subprocess.CalledProcessError(1, argv)

        with TemporaryDirectory() as directory:
            path = Path(directory) / "index.json"
            path.write_text("previous index", encoding="utf-8")
            for exporter, error in ((failed_export, subprocess.CalledProcessError),
                                    (lambda *args, **kwargs: None, ValueError)):
                with self.subTest(error=error), \
                        patch.object(MODULE, "git", side_effect=["revision", ""]), \
                        patch.object(MODULE.subprocess, "run", side_effect=exporter):
                    with self.assertRaises(error):
                        MODULE.refresh(path, ["CnLaw"], from_compiled=True)
                self.assertEqual("previous index", path.read_text(encoding="utf-8"))


    def test_reject_truncated_stream_instead_of_replacing_last_export(self):
        def truncated(argv, **kwargs):
            Path(kwargs["env"]["CNLAW_TERMINOLOGY_EXPORT_FILE"]).write_text(
                '{"section":"entries"}\n', encoding="utf-8")

        with TemporaryDirectory() as directory:
            path = Path(directory) / "index.json"
            path.write_text("previous index", encoding="utf-8")
            with patch.object(MODULE, "git", side_effect=["revision", ""]), \
                    patch.object(MODULE.subprocess, "run", side_effect=truncated):
                with self.assertRaisesRegex(ValueError, "incomplete"):
                    MODULE.refresh(path, ["CnLaw"], from_compiled=True)
            self.assertEqual(path.read_text(encoding="utf-8"), "previous index")


class TerminologyLookup(unittest.TestCase):
    def setUp(self):
        self.index = {"commit": "fixed-revision", "dirty": False, "modules": ["CnLaw"], "entries": [
            {"id": "first.term", "term": "同名", "models": [{"model": "A"}, {"model": "B"}]},
            {"id": "second.term", "term": "同名", "models": []},
        ]}

    def test_dictionary_entry_does_not_establish_a_scoped_definition(self):
        self.index["lexicalDefinitions"] = [{"chinese": "同名"}]
        self.index["entries"][0].update(source="law:v1:1:2", printedSources=["law:v1:1:2"],
                                        recordedWindows=[{"edition":"v1"}])
        row = MODULE.lookup(self.index, "同名", law="law", article="999", edition="v1")
        self.assertFalse(row["found"])
        self.assertEqual(row["matches"], [])
        self.assertEqual(row["lexicalDefinitions"], self.index["lexicalDefinitions"])
        self.assertTrue(MODULE.lookup(self.index, "同名", law="law", article="1", edition="v1")["found"])
        self.index["entries"] = []
        self.assertTrue(MODULE.lookup(self.index, "同名")["found"])

    def test_retained_candidates_and_uses_require_their_own_printed_location(self):
        entry = self.index["entries"][0]
        windows = [{"edition": "v1"}, {"edition": "v2"}]
        entry.update(source="law:v1:1:1", printedSources=["law:v1:1:1","law:v2:1:1"],
                     recordedWindows=windows)
        candidate = dict(source="law:v1:1:2", printedSources=["law:v1:1:2","law:v2:1:2"],
                         recordedWindows=windows)
        wrong = dict(candidate, printedSources=["law:v2:3:2"])
        absent = dict(candidate, printedSources=[])
        duplicate = dict(candidate, printedSources=["law:v2:1:2"] * 2)
        entry["models"] = entry["occurrences"] = [candidate, wrong, absent, duplicate]
        selected = MODULE.lookup(self.index, "同名", article="1", edition="v2")["matches"][0]
        self.assertEqual(selected["models"], [candidate])
        self.assertEqual(selected["occurrences"], [candidate])
        self.assertEqual(selected["models"][0]["source"], "law:v1:1:2")

    def test_dated_phrase_locator_preserves_candidates_and_tracks_the_selected_tree(self):
        row = self.index["entries"][0]
        row.update(source="law:v1:5:1", printedDefinitions=[
            {"source": "law:v1:5:1", "quotation": "AB.", "firstToken": 0, "tokenCount": 2},
            {"source": "law:v2:5:1", "quotation": "XAB.", "firstToken": 1, "tokenCount": 2}],
            recordedWindows=[{"edition": "v1", "window": {"from": 20000101, "until": 20100101}},
                             {"edition": "v2", "window": {"from": 20100101, "until": None}}])
        def locate(day):
            result, = MODULE.lookup(self.index, row["id"], day)["matches"]
            self.assertEqual([m["model"] for m in result["models"]], ["A", "B"])
            return result

        self.assertNotIn("selectedDefinition", locate("1999-12-31"))
        for day, first, quotation in [("2009-12-31", 0, "AB."), ("2010-01-01", 1, "XAB.")]:
            selected = locate(day)["selectedDefinition"]
            self.assertEqual((selected["firstToken"], selected["tokenCount"], selected["quotation"]),
                             (first, 2, quotation))
        row["recordedWindows"][0]["window"]["until"] = 20100102
        overlap = locate("2010-01-01")
        self.assertEqual(overlap["selectionStatus"], "ambiguous")
        self.assertNotIn("selectedDefinition", overlap)

    def test_same_declaration_moves_without_selecting_a_homonym_or_a_use(self):
        row = self.index["entries"][0]
        row.update(source="law:v1:5:2", printedSources=["law:v1:5:2", "law:v2:6:3"],
                   occurrences=[{"source": "law:v2:7:1"}],
                   recordedWindows=[{"edition": "v1", "window": {"from": 20000101, "until": 20100101}},
                                    {"edition": "v2", "window": {"from": 20100101, "until": None}}])
        def select(day=None, edition=None):
            return MODULE.lookup(self.index, "同名", day, edition=edition)["matches"][0]
        self.assertEqual(select()["selectionStatus"], "not-requested")
        self.assertEqual(select("2009-12-31")["selectedDefinition"]["source"], "law:v1:5:2")
        self.assertEqual(select("2010-01-01")["selectedDefinition"]["source"], "law:v2:6:3")
        self.assertEqual(select(edition="v1")["selectedDefinition"]["source"], "law:v1:5:2")
        row["occurrences"] += [{"source":"law:v1:5:2"}, {"source":"law:v2:6:3"}]
        for options in ({"edition":"v2"}, {"effective_on":"2010-01-01"}):
            for old_or_reference in ("5", "7"):
                self.assertFalse(MODULE.lookup(self.index, "同名", article=old_or_reference, **options)["found"])
            moved = MODULE.lookup(self.index, "同名", article="6", **options)["matches"][0]
            self.assertEqual(moved["selectedDefinition"]["source"], "law:v2:6:3")
            self.assertEqual([item["source"] for item in moved["occurrences"]], ["law:v2:6:3"])
        self.assertTrue(MODULE.lookup(self.index,"同名",article="7")["found"])
        self.assertEqual(select(edition="absent")["selectionStatus"], "unavailable")
        with self.assertRaises(ValueError):
            select("2010-01-01", "v1")
        row["recordedWindows"][0]["window"]["until"] = None
        self.assertEqual(select("2010-01-01")["selectionStatus"], "ambiguous")
        row["recordedWindows"][0]["window"] = None
        self.assertEqual(select("2010-01-01")["selectionStatus"], "unknown")
        row["printedSources"].append("law:v2:6:3")
        self.assertEqual(select(edition="v2")["selectionStatus"], "ambiguous")
        self.assertFalse(MODULE.lookup(self.index, "同名", article="6", edition="v2")["found"])
        row["printedSources"].pop()
        row["printedSources"].pop()
        self.assertEqual(select(edition="v2")["selectionStatus"], "unavailable")
        del row["printedSources"]
        self.assertEqual(select(edition="v2")["selectedDefinition"]["locationStatus"], "unrecorded")
        self.assertNotIn("source", select(edition="v2")["selectedDefinition"])

    def test_homonyms_and_competing_models_are_not_merged(self):
        result = MODULE.lookup(self.index, "同名")
        self.assertEqual([2, 0], [term["candidateCount"] for term in result["matches"]])
        self.assertEqual([{"model": "A"}, {"model": "B"}], result["matches"][0]["models"])

    def test_missing_term_is_not_a_registered_term_with_no_model(self):
        self.assertFalse(MODULE.lookup(self.index, "未登记")["found"])
        self.assertTrue(MODULE.lookup(self.index, "second.term")["found"])

    def test_lookup_exposes_index_origin(self):
        result = MODULE.lookup(self.index, "first.term")
        self.assertEqual("fixed-revision", result["commit"])
        self.assertEqual(["CnLaw"], result["modules"])
        self.assertFalse(result["dirty"])

    def test_lookup_shows_copyable_reference_only_for_exported_ids(self):
        entries = MODULE.attach_term_references(self.index["entries"],
                                              {"first.term": "CnLaw.OtherModule"})
        result = MODULE.lookup({**self.index, "entries": entries}, "同名")
        first, second = result["matches"]
        self.assertEqual({"import": "import CnLaw.OtherModule", "use_term": "use_term first.term"},
                         first["reuse"])
        self.assertNotIn("reuse", second)
        self.assertNotIn("reuse", self.index["entries"][0])
        self.assertEqual([{"model": "A"}, {"model": "B"}], first["models"])

    def test_segmented_export_has_reference_only_if_it_owns_a_compiled_id(self):
        items = [{"id": "declared", "derived": True}, {"id": "unowned", "derived": True}]
        result = MODULE.attach_term_references(items, {"declared": "CnLaw.Example"})
        self.assertEqual(result[0]["reuse"]["use_term"], "use_term declared")
        self.assertNotIn("reuse", result[1])

    def test_new_same_spelling_needs_an_explicit_pair_even_if_old_id_is_removed(self):
        new = {"id": "new.term", "term": "同名", "models": [], "reuse": {"use_term": "use_term new.term"}}
        proposed = {**self.index, "entries": [new]}
        errors = MODULE.check_new_term_names(self.index, proposed, [])
        self.assertEqual(2, len(errors))
        notes = [{"ids": ["new.term", known], "reason": "different objects"}
                 for known in ("first.term", "second.term")]
        self.assertEqual([], MODULE.check_new_term_names(self.index, proposed, notes))
        self.assertEqual(1, len(MODULE.check_new_term_names(self.index, proposed, notes[:1])))

    def test_two_new_homonyms_require_one_pair_and_old_pairs_are_not_reopened(self):
        baseline = {**self.index, "entries": []}
        entries = [{**entry, "reuse": {"use_term": entry["id"]}} for entry in self.index["entries"]]
        proposed = {**self.index, "entries": entries}
        self.assertEqual(1, len(MODULE.check_new_term_names(baseline, proposed, [])))
        self.assertEqual([], MODULE.check_new_term_names(proposed, proposed, []))
        self.assertEqual([], MODULE.check_new_term_names(baseline, proposed, [
            {"ids": ["second.term", "first.term"], "reason": "different statutory objects"}]))

    def test_existing_id_cannot_be_renamed_to_another_terms_name_silently(self):
        existing = {**self.index["entries"][0], "term": "甲"}
        renamed = {**self.index["entries"][1], "term": "乙", "reuse": {"use_term": "use_term second.term"}}
        base = {**self.index, "entries": [existing, renamed]}
        proposed = {**base, "entries": [existing, {**renamed, "term": "甲"}]}
        errors = MODULE.check_new_term_names(base, proposed, [])
        self.assertEqual(1, len(errors))
        self.assertIn("first.term and second.term", errors[0])

    def test_homonym_exception_cannot_be_blank_or_self_referential(self):
        for note in ({"ids": ["first.term", "second.term"], "reason": " "},
                     {"ids": ["first.term", "first.term"], "reason": "different"}):
            with self.assertRaisesRegex(ValueError, "different term IDs and a nonempty reason"):
                MODULE.check_new_term_names(self.index, self.index, [note])

    def test_one_case_can_support_separate_pairwise_proofs_without_manual_names(self):
        row = self.index["entries"][0]
        model = {"model": "C", "distinction": "Different evidence requirement", "differenceProofs": [
            {"baseline": baseline, "proposed": "C", "term": "first.term"} for baseline in ("A", "B")
        ]}
        proposed = {**self.index, "entries": [{**row, "models": [*row["models"], model]}]}
        self.assertEqual([], MODULE.check_new_models(self.index, proposed))
        model["distinction"] = " "
        self.assertEqual(["C: explain why the existing models do not suffice"],
                         MODULE.check_new_models(self.index, proposed))

    def test_competing_model_needs_a_proof_against_each_prior_candidate(self):
        row = self.index["entries"][0]
        model = {"model": "C", "distinction": "Different threshold", "differenceProofs": [
            {"baseline": "A", "proposed": "C", "term": "first.term"}]}
        proposed = {**self.index, "entries": [{**row, "models": [*row["models"], model]}]}
        self.assertEqual(["C: missing typed counterexamples against: B"],
                         MODULE.check_new_models(self.index, proposed))
        model["differenceProofs"].append({"baseline": "B", "proposed": "C", "term": "wrong.term"})
        self.assertEqual(["C: counterexample must name this term, this model and a real candidate",
                          "C: missing typed counterexamples against: B"],
                         MODULE.check_new_models(self.index, proposed))

    def test_two_new_candidates_in_one_batch_need_one_pairwise_proof(self):
        row = self.index["entries"][1]
        first = {"model": "A"}
        second = {"model": "B", "distinction": "Different threshold"}
        proposed = {**self.index, "entries": [{**row, "models": [first, second]}]}
        self.assertEqual(["second.term: missing typed counterexample between A and B"],
                         MODULE.check_new_models(self.index, proposed))
        second["differenceProofs"] = [{"baseline": "A", "proposed": "B", "term": "second.term"}]
        self.assertEqual([], MODULE.check_new_models(self.index, proposed))

    def test_existing_pair_cannot_silently_drop_its_proof(self):
        row = self.index["entries"][0]
        a, b = row["models"]
        proved_b = {**b, "distinction": "Different threshold", "differenceProofs": [
            {"baseline": "A", "proposed": "B", "term": row["id"]}]}
        baseline = {**self.index, "entries": [{**row, "models": [a, proved_b]}]}
        self.assertEqual([], MODULE.check_new_models(baseline, baseline))
        self.assertEqual(["first.term: removed typed counterexample between A and B"],
                         MODULE.check_new_models(baseline, self.index))

    def test_first_candidate_requires_no_imaginary_predecessor(self):
        row = self.index["entries"][1]
        proposed = {**self.index, "entries": [{**row, "models": [{"model": "first"}]}]}
        self.assertEqual([], MODULE.check_new_models(self.index, proposed))

    def test_comparison_needs_a_clean_baseline_for_same_module_set(self):
        with self.assertRaisesRegex(ValueError, "clean commit"):
            MODULE.check_new_models({**self.index, "dirty": True}, self.index)
        with self.assertRaisesRegex(ValueError, "same module set"):
            MODULE.check_new_models({**self.index, "modules": ["CnLaw.Kernel"]}, self.index)

    def test_review_packet_lists_real_baseline_candidates_not_the_claimed_subset(self):
        row = self.index["entries"][0]
        proposed = {**self.index, "commit": "new-revision", "entries": [
            {**row, "models": [*row["models"], {"model": "C", "comparedWith": ["A"]}]}
        ]}
        report = MODULE.review_new_models(self.index, proposed)
        self.assertEqual("fixed-revision", report["baseCommit"])
        self.assertEqual("new-revision", report["proposedCommit"])
        added, = report["newModels"]
        self.assertEqual(["A", "B"], [candidate["model"] for candidate in added["priorCandidates"]])
        self.assertEqual("C", added["newCandidate"]["model"])

    def test_lookup_uses_half_open_windows_and_keeps_historical_candidates(self):
        row = self.index["entries"][0]
        row["models"][0]["recordedWindows"] = [
            {"edition": "2004", "window": {"from": 20040314, "until": 20180311}}
        ]
        row["models"][1]["recordedWindows"] = [
            {"edition": "2018", "window": {"from": 20180311, "until": None}}
        ]
        before = MODULE.lookup(self.index, "first.term", "2018-03-10")["matches"][0]
        after = MODULE.lookup(self.index, "first.term", "2018-03-11")["matches"][0]
        self.assertEqual(2, after["candidateCount"])
        self.assertEqual(1, after["inForceSourceCandidateCount"])
        self.assertEqual(["recorded-in-force", "outside-recorded-windows"],
                         [m["recordedSourceStatus"] for m in before["models"]])
        self.assertEqual(["outside-recorded-windows", "recorded-in-force"],
                         [m["recordedSourceStatus"] for m in after["models"]])

    def test_combined_scope_uses_each_candidate_origin_and_keeps_date(self):
        row = self.index["entries"][0]
        row["source"] = "fixture_statute:2018:1:2"
        row["models"][0]["source"] = "cn_03_001:2020:10:1"
        row["models"][1]["source"] = "fixture_statute:2018:1:2"
        result = MODULE.lookup(self.index, "同名", "2020-03-01", country="cn", department="民法商法")
        hit, = result["matches"]
        self.assertEqual(("CN", "CivilCommercial", "2020-03-01"),
                         (result["country"], result["department"], result["effectiveOn"]))
        self.assertEqual(["A"], [model["model"] for model in hit["models"]])
        self.assertEqual((1, 2), (hit["candidateCount"], hit["totalCandidateCount"]))
        self.assertFalse(MODULE.lookup(self.index, "同名", country="JP", department="03")["found"])

    def test_pending_source_is_not_assigned_a_country_or_department(self):
        row = self.index["entries"][0]
        row["source"] = 'pending "fixture_statute":edition:1:1'
        self.assertTrue(MODULE.lookup(self.index, "first.term")["found"])
        self.assertFalse(MODULE.lookup(self.index, "first.term", country="CN")["found"])

    def test_missing_evidence_cannot_decide_invalidity(self):
        result = MODULE.lookup(self.index, "first.term", "2020-02-29")["matches"][0]
        self.assertEqual("unknown", result["recordedSourceStatus"])
        self.assertEqual(["unknown", "unknown"], [m["recordedSourceStatus"] for m in result["models"]])
        with self.assertRaises(ValueError):
            MODULE.date_key("2019-02-29")

class ColdLookup(unittest.TestCase):
    def test_source_search_is_literal_paginated_and_non_authoritative(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            subprocess.run(["git", "init", "-q", directory], check=True)
            path = root / "CnLaw/Semantics/Fixture.lean"
            path.parent.mkdir(parents=True)
            path.write_text("-- [民主] one\n-- 民主\n-- [民主] three\n", encoding="utf-8")
            real_run = subprocess.run
            with patch.object(MODULE.subprocess, "run", side_effect=lambda *args, **kw:
                              real_run(*args, cwd=root, **kw)):
                output = MODULE.source_search("[民主]", 2, 1)
                absent = MODULE.source_search("没有", 1, 1)
            self.assertFalse(output["authoritative"])
            self.assertEqual(2, output["matchCount"])
            self.assertEqual(3, output["matches"][0]["line"])
            self.assertEqual(0, absent["matchCount"])
            self.assertIn("does not establish uniqueness", absent["note"])

    def test_trusted_artifact_must_match_exact_full_clean_scope_and_schema(self):
        sha = "a" * 40
        index = {"commit": sha, "dirty": False, "modules": ["CnLaw"], "entries": [],
                 "lexicalDefinitions": [], "fieldReferences": [], "nodeCompetitionProofs": []}
        MODULE.require_full_snapshot(index, sha)
        for delta in ({"modules": ["CnLaw.Kernel.Syntax.Article"]}, {"commit": "b" * 40},
                      {"dirty": True}, {"entries": None}):
            with self.subTest(delta=delta), self.assertRaises(ValueError):
                MODULE.require_full_snapshot({**index, **delta}, sha)
