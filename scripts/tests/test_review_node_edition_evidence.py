"""AI: A historical review must not conflate an unavailable reading with a negative answer."""
from copy import deepcopy
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from project_review_node_interpretations import project


class ReviewEditionEvidence(unittest.TestCase):
    def fixture(self):
        broad = {"model": "general", "source": "test:1982:1:2", "quotation": "制度",
                 "proposal": "wide", "firstToken": 0, "tokenCount": 1,
                 "node": "review", "recordedWindows": [
                     {"edition": "2004", "window": {"from": 20040314, "until": 20180311}},
                     {"edition": "2018", "window": {"from": 20180311, "until": None}},
                 ]}
        narrow = {**broad, "model": "limited", "proposal": "narrow",
                  "requiredWindow": {"from": 20180311, "until": None},
                  "requiredContextSource": {"location": "test:2018:1:2", "quotation": "必要语境"}}
        row = {"source": {"law": "test", "articleKey": "1", "paragraph": "2", "quotation": "制度",
                          "registration": "registered", "edition": "2018"}, "tree": {"text": "制度"}}
        return ({"sourceRef": "clean", "groups": [{"syntaxRows": [row]}]},
                {"dirty": False, "commit": "clean", "entries": [{"models": [broad, narrow]}],
                 "nodeCompetitionProofs": [{"node": "review", "left": "general", "right": "limited",
                                            "fragment": "checked proof"}]},
                row)

    def test_earlier_edition_keeps_both_origins_without_manufacturing_pair(self):
        workbench, catalogue, row = self.fixture()
        row["source"]["edition"] = "2004"
        self.assertEqual(project(workbench, catalogue), 0)
        evidence = row["tree"]["interpretationEditionEvidence"]
        self.assertEqual([m["editionStatus"] for m in evidence],
                         ["visible", "outside-required-context"])
        self.assertEqual(evidence[1]["requiredContextSource"]["quotation"], "必要语境")
        self.assertNotIn("interpretationEvidence", row["tree"])
        self.assertTrue(all("answer" not in entry for entry in evidence))

    def test_later_pair_exports_each_side_with_own_context(self):
        workbench, catalogue, row = self.fixture()
        self.assertEqual(project(workbench, catalogue), 1)
        pair = row["tree"]["interpretationEvidence"]["pairs"][0]
        self.assertEqual(pair["leftBasis"]["definitionSource"], "test:1982:1:2")
        self.assertIsNone(pair["leftBasis"]["requiredContextWindow"])
        self.assertIsNone(pair["leftBasis"]["requiredContextSource"])
        self.assertEqual(pair["rightBasis"]["requiredContextSource"],
                         {"location": "test:2018:1:2", "quotation": "必要语境"})
        self.assertEqual(pair["rightBasis"]["requiredContextWindow"]["from"], 20180311)
        self.assertEqual(pair["rightBasis"]["recordedEditionWindow"]["from"], 20180311)
        self.assertEqual(pair["rightBasis"]["editionStatus"], "visible")

    def test_missing_recorded_window_is_not_an_answer(self):
        workbench, catalogue, row = self.fixture()
        row["source"]["edition"] = "unregistered-edition"
        self.assertEqual(project(workbench, catalogue), 0)
        evidence = row["tree"]["interpretationEditionEvidence"]
        self.assertEqual([m["editionStatus"] for m in evidence],
                         ["unresolved-edition", "unresolved-edition"])

    def test_snapshot_and_unique_span_remain_required(self):
        workbench, catalogue, row = self.fixture()
        catalogue["dirty"] = True
        with self.assertRaises(ValueError):
            project(workbench, catalogue)
        catalogue["dirty"] = False
        row["tree"] = {"children": [row["tree"]]}
        self.assertEqual(project(workbench, catalogue), 0)
        self.assertNotIn("interpretationEditionEvidence", row["tree"])


    def test_reprojection_replaces_both_derived_fields(self):
        workbench, catalogue, row = self.fixture()
        self.assertEqual(project(workbench, catalogue), 1)
        fresh, _, fresh_row = self.fixture()
        row["source"]["edition"] = fresh_row["source"]["edition"] = "2004"
        self.assertEqual(project(workbench, catalogue), 0)
        self.assertEqual(project(fresh, catalogue), 0)
        self.assertEqual(workbench, fresh)
        self.assertNotIn("interpretationEvidence", row["tree"])
        catalogue["entries"] = []
        self.assertEqual(project(workbench, catalogue), 0)
        self.assertEqual(row["tree"], {"text": "制度"})

    def test_candidate_title_is_keyed_by_proof_node_and_id(self):
        workbench, catalogue, row = self.fixture()
        original = catalogue["entries"][0]["models"]
        duplicate_node = [{**model, "node": "other", "proposal": "other " + model["proposal"]}
                          for model in deepcopy(original)]
        original.extend(duplicate_node)
        proof = catalogue["nodeCompetitionProofs"][0]
        catalogue["nodeCompetitionProofs"].append({**proof, "node": "other"})
        self.assertEqual(project(workbench, catalogue), 1)
        evidence = row["tree"]["interpretationEvidence"]
        titles = {(model["node"], model["id"]): model["title"] for model in evidence["competing"]}
        self.assertEqual(titles["review", "general"], "wide")
        self.assertEqual(titles["other", "general"], "other wide")
        self.assertEqual({edge["proof"]["node"] for edge in evidence["pairs"]}, {"review", "other"})
