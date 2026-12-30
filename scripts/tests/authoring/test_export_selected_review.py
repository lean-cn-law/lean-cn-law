from pathlib import Path
import json
import tempfile
import unittest
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from export_selected_review import checked_packet, checked_row, render_selected, sha


class SelectedReviewCommandTests(unittest.TestCase):
    def test_packet_boundary(self):
        source = "1" * 64
        data = b"actual approved packet bytes"
        artifact = sha(data)
        with tempfile.TemporaryDirectory() as temp:
            p = Path(temp)
            packet, receipt = p / "law.bin", p / "receipt.json"
            packet.write_bytes(data)
            row = dict(schema=2, source=source, artifact=artifact, owners=2)
            receipt.write_text(json.dumps(row), "utf-8")
            self.assertEqual(checked_packet(p, source, artifact, source), (data, 2))
            with self.assertRaises(ValueError):
                checked_packet(p, source, artifact, "2" * 64)
            packet.write_bytes(b"different")
            with self.assertRaises(ValueError):
                checked_packet(p, source, artifact, source)
            packet.write_bytes(data)
            row["owners"] = True
            receipt.write_text(json.dumps(row), "utf-8")
            with self.assertRaises(ValueError):
                checked_packet(p, source, artifact, source)

    def test_selected_boundary(self):
        row = {"source": {"edition": "2018", "identity": "owner", "registration": "registered"}, "grammarReview": {"schema": 2}}
        self.assertEqual(checked_row(json.dumps(row), "2018", "owner"), row)
        for edition, provision in [("1982", "owner"), ("2018", "other")]:
            with self.assertRaises(ValueError):
                checked_row(json.dumps(row), edition, provision)
        with self.assertRaises(ValueError):
            checked_row(json.dumps(row) + "\n{}", "2018", "owner")
        row["grammarReview"]["schema"] = 1
        with self.assertRaises(ValueError):
            checked_row(json.dumps(row), "2018", "owner")

    def test_existing_workbench_renderer(self):
        # Same renderer path and source geometry as a production selected row.
        source = dict(registration="registered", law="law", edition="2018", articleKey="1", paragraph="1", quotation="前", identity="owner", position=dict(corpusId="corpus", sha256="a"*64, articleKey="1", path=[1,1]))
        tree = dict(text="前", nodeId=0, first=0, stop=1)
        row = dict(source=source, tree=tree, grammarReview=dict(schema=2, source=source, sourceKey="law:2018:1:1", quotation="前", shape=["token","前"], facts=[dict(kind="dependency", mode="obj", nodeId=0, path=[], targets=[], targetIds=[])]))
        index = dict(dirty=False, commit="revision", entries=[], nodeCompetitionProofs=[])
        output = render_selected(row, index, "revision", "en", "source", "artifact")
        self.assertEqual(output["groups"][0]["syntaxRows"][0]["source"], source)
        self.assertEqual(output["staticSelection"], dict(source="source", artifact="artifact"))
        self.assertEqual(tree["generatedGrammarReview"]["language"], "en")
        with self.assertRaises(ValueError):
            render_selected(row, index, "wrong", "en", "source", "artifact")


if __name__ == "__main__":
    unittest.main()
