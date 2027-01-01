"""Pure boundary checks for the same-HEAD review data artifact."""
from pathlib import Path
import json
import tempfile
import unittest
from unittest.mock import patch
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import review_site_bundle as bundle
from export_selected_review import checked_edition, checked_workbench


def row(law="cn_01_001", edition="2018-03-11", identity="actual-identity", article="1", path=(1, 1)):
    return dict(source=dict(law=law, edition=edition, identity=identity, registration="registered",
                            position=dict(articleKey=article, path=list(path))),
                grammarReview=dict(schema=2))


class ReviewSiteBundleTests(unittest.TestCase):
    def test_native_batch_fail_closed(self):
        a, b = row(), row(identity="another", path=(1, 2))
        lines = lambda *rs: "\n".join(json.dumps(r) for r in rs)
        check_decoded=lambda *rs:checked_workbench({"groups":[{"syntaxRows":list(rs)}]},
                                                    "2018-03-11","cn_01_001","wrong instrument")
        self.assertEqual(checked_edition(lines(a, b), "2018-03-11"), [a, b])
        self.assertEqual(check_decoded(a,b),2)
        for rs in ([], [a, a], [a, row(identity="other")], [row(edition="1982-12-04")]):
            with self.subTest(rows=rs), self.assertRaises(ValueError):
                checked_edition(lines(*rs), "2018-03-11")
            with self.subTest(decoded=rs), self.assertRaises(ValueError):check_decoded(*rs)
        with self.assertRaisesRegex(ValueError,"wrong instrument"):
            check_decoded(row(law="other"))

    def test_valid_empty_review_is_not_invalid_geometry(self):
        from review_source_explanations import checked_grammar_source,grammar_review_result,grammar_review_rows
        source=dict(registration="registered",law="fixture",edition="test",articleKey="1",
                    paragraph="1",quotation="前",identity="owner",position=dict(
                    corpusId="corpus",sha256="a"*64,articleKey="1",path=[1,1]))
        tree=dict(text="前",nodeId=0,first=0,stop=1)
        bundle=dict(schema=2,source=source,sourceKey="fixture:test:1:1",quotation="前",
                    shape=["token","前"],facts=[])
        row=dict(source=source,tree=tree,grammarReview=bundle)
        self.assertIsNotNone(checked_grammar_source(row,bundle))
        self.assertEqual(grammar_review_result(row,bundle,"zh"),[])
        self.assertEqual(grammar_review_rows(row,bundle,"zh"),[])
        malformed={**bundle,"shape":["token","后"]}
        self.assertIsNone(checked_grammar_source(row,malformed))
        self.assertIsNone(grammar_review_result(row,malformed,"zh"))
        self.assertEqual(grammar_review_rows(row,malformed,"zh"),[])

    def test_source_only_full_archive(self):
        from build_law_review import build
        root=Path(__file__).resolve().parents[3]
        # The fixture runs against the actual repository checkout, not a
        # generated file or a duplicated statutory corpus.
        with tempfile.TemporaryDirectory() as tmp:
            output=Path(tmp)
            catalog=build(root, output)
            laws={law["law"]:law for law in catalog}
            from normverify_scaffold import load_registered_snapshots
            known={s["law"] for s in load_registered_snapshots(root) if s.get("complete_text")}
            self.assertEqual(set(laws),known)
            current=laws["cn_01_001"]["versions"][-1]
            self.assertEqual(current["reviewCoverage"]["current"], 0)
            doc=json.loads((output/"law-review-data"/current["file"]).read_text("utf8"))
            a=next(a for a in doc["articles"] if a["article"]=="1")
            self.assertEqual(len(a["paragraphs"][1]["sentences"]), 3)
            self.assertFalse(any(a.get("reviews") for a in doc["articles"]))
            civil=laws["cn_03_001"]["versions"][-1]
            self.assertNotEqual(civil["edition"], civil["effective"])
            water=laws["cn_07_007"]["versions"][-1]
            w=json.loads((output/"law-review-data"/water["file"]).read_text("utf8"))
            self.assertEqual(len(next(a for a in w["articles"] if a["article"]=="67")["paragraphs"]),2)
            # Actual printed enumeration with unconfirmed sentence boundaries:
            # preserve each original block, and never fabricate a sentence.
            from normverify_scaffold import resolve_official_articles
            n=laws["cn_02_005"]["versions"][-1]
            original=resolve_official_articles("cn_02_005",[],edition=n["edition"],root=root).articles["7"]
            printed=json.loads((output/"law-review-data"/n["file"]).read_text("utf8"))
            article=next(a for a in printed["articles"] if a["article"]=="7")
            self.assertEqual(article["printedLabel"],original.header_raw)
            self.assertEqual([p["unresolvedText"] for p in article["paragraphs"]],
                             [p.text+"".join(p.items) for p in original.paragraphs])
            self.assertTrue(all(not p["sentences"] for p in article["paragraphs"]))

    def test_manifest_bound_to_exact_commit_source_archive_and_bytes(self):
        head, source, archive, artifact = "a"*40, "b"*64, "c"*64, "d"*64
        day = "2018-03-11"
        with tempfile.TemporaryDirectory() as tmp, \
             patch.object(bundle, "source_identity", return_value=(head, source, archive)), \
             patch.object(bundle, "current_edition", return_value=day), \
             patch.object(bundle, "current_instrument", return_value="cn_01_001"):
            root = Path(tmp)
            f = root / bundle.WORKBENCH
            w = dict(sourceRef=head, staticSelection=dict(source=source, artifact=artifact),
                     groups=[dict(syntaxRows=[row()])])
            f.write_text(json.dumps(w), "utf8")
            m = dict(schema=1, commit=head, source=source, archive=archive, artifact=artifact,
                     edition=day, law="cn_01_001", rows=1, workbench=bundle.sha(f))
            receipt = root / bundle.MANIFEST
            receipt.write_text(json.dumps(m), "utf8")
            self.assertEqual(bundle.validate_bundle(root, root), (f,))
            for key, value in (("commit", "e"*40), ("source", "e"*64), ("archive", "e"*64),
                               ("edition", "1982-12-04"), ("law", "other-law"), ("rows", True), ("workbench", "e"*64)):
                receipt.write_text(json.dumps({**m, key:value}), "utf8")
                with self.subTest(key=key), self.assertRaises(ValueError):
                    bundle.validate_bundle(root, root)
            receipt.write_text(json.dumps(m), "utf8")
            extra = root / "extra.json"
            extra.write_text("{}", "utf8")
            with self.assertRaises(ValueError):
                bundle.validate_bundle(root, root)
            extra.unlink()
            # Rehashing a forged foreign-law row must not make it eligible
            # for the claimed Constitution packet.
            w["groups"][0]["syntaxRows"] = [row(law="cn_07_007")]
            f.write_text(json.dumps(w), "utf8")
            receipt.write_text(json.dumps({**m, "workbench":bundle.sha(f)}), "utf8")
            with self.assertRaises(ValueError):
                bundle.validate_bundle(root, root)


if __name__ == "__main__":
    unittest.main()
