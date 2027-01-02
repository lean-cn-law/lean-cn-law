from contextlib import closing
import json
from pathlib import Path
import sqlite3
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from check_term_import_cycles import proposed_imports
from term_binding_index import binding_reader, build


class TermBindingIndexTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.source = self.root / "full.json"
        self.index = self.root / "bindings.sqlite"
        self.revision = "d" * 40
        self.payload = {"commit": self.revision, "dirty": False, "modules": ["CnLaw"], "entries": [
            {"id": owner, "reuse": {"import": "import " + module},
             "interpretations": ["rich information the editor does not need"]}
            for owner, module in (("Cn.First.current", "CnLaw.«1-Title».«001-First»"),
                                  ("Cn.Second.other", "CnLaw.Second"),
                                  ("Cn.Third.current", "CnLaw.Third"),
                                  ("current", "CnLaw.Exact"))
        ]}
        self.payload.update(lexicalDefinitions=[], fieldReferences=[], nodeCompetitionProofs=[])
        self.payload["entries"].append({"id": "discoveryOnly", "interpretations": [1, 2]})
        self.source.write_text(json.dumps(self.payload))

    def test_partial_snapshot_cannot_replace_catalogue_or_serve_a_full_query(self):
        from query_terminology import lookup_database
        build(self.source, self.index, self.revision)
        old = self.index.read_bytes()
        for key in ("entries", "lexicalDefinitions", "fieldReferences", "nodeCompetitionProofs"):
            for partial in ({k: v for k, v in self.payload.items() if k != key},
                            {**self.payload, key: None}):
                with self.subTest(key=key, present=key in partial):
                    self.source.write_text(json.dumps(partial))
                    with self.assertRaisesRegex(ValueError, key):
                        build(self.source, self.index, self.revision)
                    self.assertEqual(self.index.read_bytes(), old)
        with closing(sqlite3.connect(self.index)) as db, db:
            db.execute("DELETE FROM catalogue_section WHERE name='lexicalDefinitions'")
        with self.assertRaisesRegex(ValueError, "lexicalDefinitions"):
            lookup_database(self.index, self.revision, "公民")

    def test_sqlite_matches_full_catalogue_without_needing_the_json_after_projection(self):
        build(self.source, self.index, self.revision)
        self.source.unlink()
        with binding_reader(self.index, self.revision) as reader:
            self.assertEqual(proposed_imports("use_term First.current => dummy", reader),
                             {"CnLaw.«1-Title».«001-First»"})
            self.assertEqual(reader.resolve("current"), "CnLaw.Exact")
            self.assertEqual(reader.resolve("_root_.Cn.Second.other"), "CnLaw.Second")
            with self.assertRaisesRegex(ValueError, "no reusable"):
                reader.resolve("_root_.other")
            self.assertEqual(reader.resolve("other"), "CnLaw.Second")
            with self.assertRaisesRegex(ValueError, "no reusable indexed declaration"):
                reader.resolve("discoveryOnly")

    def test_stale_and_ambiguous_fail_closed_and_failed_rebuild_preserves_index(self):
        self.payload["entries"].pop(3)
        self.source.write_text(json.dumps(self.payload))
        build(self.source, self.index, self.revision)
        old = self.index.read_bytes()
        with binding_reader(self.index, self.revision) as reader:
            with self.assertRaisesRegex(ValueError, "Cn.First.current, Cn.Third.current"):
                reader.resolve("current")
        with self.assertRaisesRegex(ValueError, "expected SHA"):
            with binding_reader(self.index, "e" * 40):
                pass
        self.payload["dirty"] = True
        self.source.write_text(json.dumps(self.payload))
        with self.assertRaisesRegex(ValueError, "clean full"):
            build(self.source, self.index, self.revision)
        self.assertEqual(self.index.read_bytes(), old)

    def test_btree_queries_use_exact_and_suffix_indexes(self):
        build(self.source, self.index, self.revision)
        with closing(sqlite3.connect(self.index)) as db:
            for sql in ("SELECT owner FROM binding WHERE name = 'test'",
                        "SELECT name FROM suffix WHERE key = 'test'"):
                plan = db.execute("EXPLAIN QUERY PLAN " + sql).fetchone()[3]
                self.assertIn("SEARCH", plan)
                self.assertNotIn("SCAN", plan)

    def test_full_records_scoped_lookup_and_cursor_pages_match_exchange_json(self):
        from query_terminology import lookup, lookup_database
        for item in self.payload["entries"]:
            item.setdefault("term", item["id"])
            item.setdefault("models", [])

        self.payload["entries"][0].update({
            "term": "公民", "lexical": {"english": "Citizen"},
            "models": [{"source": "fixture_statute:2018-03-11:33:1", "recordedWindows": [
                {"window": {"from": 20180311, "until": None}},
            ]}],
            "occurrences": [{"source": "fixture_statute:2018-03-11:33:1"}],
            "source": "fixture_statute:2018-03-11:33:1",
        })
        self.payload["lexicalDefinitions"] = [{"chinese": "公民", "english": "Citizen"}]
        self.payload["fieldReferences"] = [{"field": "characterization"}]
        self.payload["nodeCompetitionProofs"] = [{"reading": "保留原文"}]
        self.source.write_text(json.dumps(self.payload, ensure_ascii=False), encoding="utf-8")
        build(self.source, self.index, self.revision)
        terms = ("公民", "CITIZEN", "Cn.First.current", "未登记")
        for term in terms:
            self.assertEqual(lookup_database(self.index, self.revision, term, "2018-03-12",
                                            country="CN", department="Constitution"),
                             lookup(self.payload, term, "2018-03-12",
                                    country="CN", department="Constitution"))
        with binding_reader(self.index, self.revision) as catalog:
            self.assertEqual(catalog.entry("Cn.First.current"), self.payload["entries"][0])
            self.assertEqual(catalog.page("fieldReferences"), [(0, self.payload["fieldReferences"][0])])
            self.assertEqual(catalog.page("nodeCompetitionProofs"),
                             [(0, self.payload["nodeCompetitionProofs"][0])])
            self.assertEqual(catalog.page("entries", after=0, limit=1),
                             [(1, self.payload["entries"][1])])

    def test_instrument_scope_indexes_only_its_occurrences(self):
        from unittest.mock import patch
        import term_binding_index as module
        from query_terminology import lookup, lookup_database
        subject = {"id": "fixture.common", "term": "common", "source": "cn_01_000:v1:1:1",
                   "models": [], "occurrences": [
                       {"source": f"cn_{i // 1000 + 1:02d}_{i % 1000:03d}:v1:1:1",
                        "recordedWindows": [{"edition": "v1", "window": {"from": 20260101, "until": None}}]}
                       for i in range(8192)]}
        self.payload["entries"] = [subject]
        self.source.write_text(json.dumps(self.payload), encoding="utf-8")
        build(self.source, self.index, self.revision)
        self.source.unlink()
        with patch.object(module, "unpack_record", wraps=module.unpack_record) as decoded:
            result = lookup_database(self.index, self.revision, "common", "2026-12-26", law="cn_09_191")
            self.assertEqual(decoded.call_count, 2)
        self.assertEqual(result, lookup(self.payload, "common", "2026-12-26", law="cn_09_191"))
        self.assertEqual(result["matches"][0]["occurrenceCount"], 1)
        with closing(sqlite3.connect(self.index)) as db:
            plan = db.execute("""EXPLAIN QUERY PLAN SELECT payload FROM term_occurrence
                WHERE term_id = ? AND source >= ? AND source < ? ORDER BY ordinal""",
                (subject["id"], "cn_09_191:", "cn_09_191;")).fetchall()
            self.assertTrue(any("SEARCH" in row[3] and "occurrence_source" in row[3] for row in plan))
        for scope in ({"department": "Constitution"}, {"country": "CN"},
                      {"law": "cn_01_000", "country": "CN", "department": "Constitution"}):
            self.assertEqual(lookup_database(self.index, self.revision, "common", "2026-12-26", **scope),
                             lookup(self.payload, "common", "2026-12-26", **scope))

    def test_scope_preserves_relocated_precise_source_and_exact_instrument(self):
        from query_terminology import lookup, lookup_database
        law = "pending.法律_%"
        windows = [{"edition": "v1", "window": {"from": 20260101, "until":
                    {"day": 20260102, "tick": 32400, "precision": "minute"}, "timeBasis": "fixture"}},
                   {"edition": "v2", "window": {"from": {"day": 20260102, "tick": 32400,
                     "precision": "second"}, "until": None, "timeBasis": "fixture"}}]
        occurrence = {"source": f"{law}:v1:5:2", "printedSources": [f"{law}:v1:5:2", f"{law}:v2:6:3"],
                      "recordedWindows": windows}
        foreign = {**occurrence, "source": law + "extra:v1:5:2"}
        self.payload["entries"] = [{"id": "fixture.term", "term": "term", **occurrence,
                                    "models": [], "occurrences": [foreign, occurrence]}]
        self.source.write_text(json.dumps(self.payload, ensure_ascii=False), encoding="utf-8")
        build(self.source, self.index, self.revision)
        for scope in ({"law": law}, {"law": law, "article": "6", "effective_tick": 32400, "time_basis": "fixture"},
                      {"law": law, "article": "6"}, {"law": law, "article": "5", "effective_tick": 32399,
                                                     "time_basis": "fixture"}):
            actual = lookup_database(self.index, self.revision, "term", "2026-01-02", **scope)
            expected = lookup(self.payload, "term", "2026-01-02", **scope)
            self.assertEqual(actual, expected)
        selected = lookup_database(self.index, self.revision, "term", None, law=law, article="6", edition="v2")
        self.assertEqual(selected, lookup(self.payload, "term", None, law=law, article="6", edition="v2"))
        self.assertEqual(selected["matches"][0]["occurrences"], [occurrence])

    def test_old_schema_is_not_silently_read_as_a_scoped_index(self):
        build(self.source, self.index, self.revision)
        with closing(sqlite3.connect(self.index)) as db, db:
            db.execute("UPDATE metadata SET value='4' WHERE key='schema'")
        with self.assertRaisesRegex(ValueError, "expected SHA"):
            with binding_reader(self.index, self.revision):
                pass
        build(self.source, self.index, self.revision)
        with binding_reader(self.index, self.revision) as reader:
            self.assertEqual(reader.resolve("current"), "CnLaw.Exact")

    def test_rich_payload_is_compressed_separately_from_binding_rows(self):
        terms = self.payload["entries"]
        terms[0]["models"] = [{"explanation": "原文不丢失" * 1024}]
        self.source.write_text(json.dumps(self.payload, ensure_ascii=False), encoding="utf-8")
        build(self.source, self.index, self.revision)
        with closing(sqlite3.connect(self.index)) as db:
            mark, length = db.execute(
                "SELECT substr(payload, 1, 1), length(payload) FROM catalogue_record WHERE term_id=?",
                (terms[0]["id"],)).fetchone()
        self.assertEqual(mark, b"z")
        self.assertLess(length, 1024)
        with binding_reader(self.index, self.revision) as reader:
            self.assertEqual(reader.entry(terms[0]["id"])["models"], terms[0]["models"])
            self.assertEqual(reader.resolve(terms[0]["id"]), "CnLaw.«1-Title».«001-First»")

    def test_common_term_reads_only_requested_occurrence_page(self):
        from unittest.mock import patch
        import term_binding_index as module
        from query_terminology import lookup, lookup_database
        for item in self.payload["entries"]:
            item.update({"term": item["id"], "models": []})
        subject = self.payload["entries"][0]
        subject["term"] = "国家"
        subject["source"] = "fixture_statute:2018-03-11:1:1"
        subject["occurrences"] = [
            {"source": f"fixture_statute:2018-03-11:{i}:1",
             "recordedWindows": [{"window": {"from": 20180311, "until": None}}]}
            for i in range(25_000)
        ]
        self.source.write_text(json.dumps(self.payload, ensure_ascii=False), encoding="utf-8")
        build(self.source, self.index, self.revision)
        self.source.unlink()
        with patch.object(module, "unpack_record", wraps=module.unpack_record) as decoded:
            answer = lookup_database(self.index, self.revision, "国家", "2019-01-01",
                                     page=1025, page_size=20)
            self.assertEqual(decoded.call_count, 21)
        self.assertEqual(answer, lookup(self.payload, "国家", "2019-01-01",
                                        page=1025, page_size=20))
        with binding_reader(self.index, self.revision) as reader:
            self.assertEqual(reader.occurrence_page(subject["id"], 10 ** 30, 20), (25_000, []))
            self.assertEqual(reader.entry(subject["id"]), subject)
