from pathlib import Path
import json
import tempfile
import unittest
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from export_selected_review import checked_packet, checked_row, render_selected, sha
from verify_static_batch import archive_signature, publish


class SelectedReviewCommandTests(unittest.TestCase):
    def test_packet_boundary(self):
        source = "1" * 64
        data = b"actual approved packet bytes"
        artifact = sha(data)
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            # Exercise the actual independent archive digest and receipt
            # producer; no hand-authored approximation of receipt fields.
            files = ["corpus/manifest.json", "CnLaw/Generated/Corpus/Constitution.lean",
                     "CnLaw/Semantics/Constitution/Editions.lean",
                     "corpus/constitution-history/edition.txt"]
            for file in files:
                path = root / file
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(file.encode())
            archive = archive_signature(root)
            stage, store = root / "stage", root / "store"
            stage.mkdir()
            store.mkdir()
            (stage / "0.bin").write_bytes(data)
            p = publish(stage, store, source, artifact, 2, archive)
            packet, receipt = p / "law.bin", p / "receipt.json"
            original = json.loads(receipt.read_text("utf-8"))
            self.assertEqual(checked_packet(p, source, artifact, source, archive), (data, 2))
            with self.assertRaises(ValueError):
                checked_packet(p, source, artifact, "2" * 64, archive)
            with self.assertRaises(ValueError):
                checked_packet(p, source, artifact, source, "not-a-digest")
            for file in files:
                path = root / file
                before = path.read_bytes()
                path.write_bytes(before + b"changed")
                changed = archive_signature(root)
                self.assertNotEqual(changed, archive)
                with self.assertRaises(ValueError):
                    checked_packet(p, source, artifact, source, changed)
                path.write_bytes(before)
            self.assertEqual(archive_signature(root), archive)
            packet.write_bytes(b"different")
            with self.assertRaises(ValueError):
                checked_packet(p, source, artifact, source, archive)
            packet.write_bytes(data)
            for invalid in ({k: v for k, v in original.items() if k != "archive"},
                            {**original, "archive": "0" * 64},
                            {**original, "archive": None},
                            {**original, "owners": True},
                            {**original, "extra": True}):
                receipt.write_text(json.dumps(invalid), "utf-8")
                with self.assertRaises(ValueError):
                    checked_packet(p, source, artifact, source, archive)
            receipt.write_text(json.dumps(original), "utf-8")
            self.assertEqual(checked_packet(p, source, artifact, source, archive), (data, 2))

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
