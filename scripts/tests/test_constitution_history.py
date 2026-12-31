import hashlib
import json
import subprocess
import re
import unicodedata
import sys
import unittest
from pathlib import Path


HISTORY = Path(__file__).resolve().parents[2] / "corpus" / "constitution-history"


def archive_rows():
    manifest = json.loads((HISTORY.parent / "manifest.json").read_text(encoding="utf-8"))
    return [r for r in manifest["archived_texts"]
            if Path(r["local_file"]).parent.as_posix() == "corpus/constitution-history"]


class ConstitutionHistoryTests(unittest.TestCase):
    def test_independent_archive_printed_presence_and_renumbering(self):
        sys.path.insert(0, str(HISTORY.parents[1] / "scripts"))
        from verification import generate_constitution_historical_corpus as generator
        from archive_addresses import sentence_source_evidence
        from reconstruct import editions
        presence = generator.archive_presence(editions())
        self.assertEqual(set(presence), set(range(1, 144)))
        self.assertEqual([sum(day in days for days in presence.values()) for day in generator.fixed],
                         [138, 138, 138, 138, 138, 143])
        for number in range(139, 144):
            rows = list(sentence_source_evidence(number))
            self.assertEqual([row["present"] for row in rows], [False] * 5 + [True])
            self.assertTrue(all(not row["paragraphs"] for row in rows[:5]))
            self.assertTrue(rows[-1]["paragraphs"])
        # Text identity across the real moved article, not a current-number
        # assumption. The old printed address remains an independent source.
        early = list(sentence_source_evidence(138))
        late = list(sentence_source_evidence(143))
        self.assertEqual(early[0]["paragraphs"], late[-1]["paragraphs"])
        self.assertNotEqual(early[-1]["paragraphs"], late[-1]["paragraphs"])
        self.assertEqual(late[-1]["paragraphs"], [
            {"address": "1", "sentences": ["中华人民共和国首都是北京。"]}])

    def test_archive_composition_continuation_uses_actual_edition_heading(self):
        sys.path.insert(0, str(HISTORY))
        from archive_addresses import _composition_paragraphs, sentence_source_evidence
        from reconstruct import article_evidence
        raw = article_evidence(124)["editions"]
        current = list(sentence_source_evidence(124))[-1]
        self.assertEqual(current["paragraphs"], [
            {"address": "1", "sentences": [raw[-1]["paragraphs"][0]]},
            {"address": "2", "sentences": ["".join(raw[-1]["paragraphs"][1:5])]},
            {"address": "3", "sentences": [
                "监察委员会主任每届任期同本级人民代表大会每届任期相同。",
                "国家监察委员会主任连续任职不得超过两届。"]},
            {"address": "4", "sentences": ["监察委员会的组织和职权由法律规定。"]}])
        self.assertEqual(current["paragraphs"][1]["sentences"],
                         ["监察委员会由下列人员组成：主任，副主任若干人，委员若干人。"])
        self.assertEqual(list(sentence_source_evidence(124))[0]["paragraphs"],
                         list(sentence_source_evidence(129))[-1]["paragraphs"])
        malformed = list(raw[-1]["paragraphs"])
        malformed[2] = malformed[2].removesuffix("，") + "；"
        with self.assertRaisesRegex(ValueError, "malformed composition list"):
            _composition_paragraphs(malformed, "2018-03-11", 124)

    def test_archive_generator_fails_closed_on_missing_or_forged_presence(self):
        import copy
        sys.path.insert(0, str(HISTORY.parents[1] / "scripts"))
        from verification import generate_constitution_historical_corpus as generator
        from archive_addresses import sentence_source_evidence
        from reconstruct import editions
        expected = {143: generator.archive_presence(editions())[143]}
        valid = list(sentence_source_evidence(143))
        lines, totals = generator.collect_rows(expected, lambda _: valid)
        self.assertEqual(totals["sourceRows"], 1)
        self.assertIn(".amended2018", lines[0])
        self.assertNotIn(".enacted1982", lines[0])
        for mutate in (
            lambda rows: rows[0].update(present=True),
            lambda rows: rows[-1].update(present=False, paragraphs=[]),
            lambda rows: rows[0].update(paragraphs=copy.deepcopy(rows[-1]["paragraphs"])),
            lambda rows: rows[-1]["paragraphs"][0].update(sentences=[]),
            lambda rows: rows.pop(0),
            lambda rows: rows.append(copy.deepcopy(rows[-1])),
        ):
            rows = copy.deepcopy(valid)
            mutate(rows)
            with self.assertRaises(ValueError):
                generator.collect_rows(expected, lambda _: rows)

    def test_authored_addresses_cannot_claim_absent_or_wrong_archive_source(self):
        import copy
        sys.path.insert(0, str(HISTORY.parents[1] / "scripts"))
        from verification.check_sentence_sources import verify_positions
        from archive_addresses import sentence_source_evidence
        def authored_rows(number):
            return [dict(article=str(number), edition=row["edition"], paragraph=p["address"],
                         ordinal=i, quotation=q)
                    for row in sentence_source_evidence(number) for p in row["paragraphs"]
                    for i, q in enumerate(p["sentences"], 1)]
        actual = authored_rows(143)
        self.assertEqual(verify_positions(actual, {"143"}, sentence_source_evidence), (1, 1))
        forged = copy.deepcopy(actual)
        forged.append(dict(actual[0], edition="1982-12-04"))
        with self.assertRaisesRegex(ValueError, "Unexpected formal sentence parents"):
            verify_positions(forged, {"143"}, sentence_source_evidence)
        with self.assertRaisesRegex(ValueError, "Source mismatch"):
            verify_positions([], {"143"}, sentence_source_evidence)
        moved = authored_rows(129)
        verify_positions(moved, {"129"}, sentence_source_evidence)
        wrong = copy.deepcopy(moved)
        current = next(row for row in wrong if row["edition"] == "2018-03-11")
        current["quotation"] = moved[0]["quotation"]
        with self.assertRaisesRegex(ValueError, "Source mismatch"):
            verify_positions(wrong, {"129"}, sentence_source_evidence)

    def test_unnumbered_preamble_has_balanced_exact_sources(self):
        sys.path.insert(0, str(HISTORY.parents[1] / "scripts"))
        from verification import generate_constitution_historical_corpus as generator
        from archive_addresses import body_source_evidence, plain_sentences, sentence_source_evidence
        from reconstruct import article_number
        rows = list(body_source_evidence())
        self.assertEqual(rows, list(sentence_source_evidence("0")))
        self.assertEqual(rows, list(sentence_source_evidence("body")))
        self.assertEqual([len(row["paragraphs"]) for row in rows], [13] * 6)
        self.assertEqual([sum(len(p["sentences"]) for p in row["paragraphs"]) for row in rows],
                         [35, 35, 37, 37, 37, 37])
        self.assertTrue(all("“三个代表”" in "".join(row["paragraphs"][6]["sentences"])
                            for row in rows[-2:]))
        self.assertEqual(plain_sentences("甲“乙。丙”丁。戊。"), ["甲“乙。丙”丁。", "戊。"])
        for text in ("甲“乙。", "甲乙”。", "甲“乙」丙。", "甲。残文", "。", "甲！"):
            self.assertEqual(plain_sentences(text), [], text)
        with self.assertRaises(ValueError):
            article_number(0)
        # Exact source occurrences, not merely deduplicated wording.
        shared, totals = generator.collect_body()
        self.assertEqual(totals["sourceRows"], 218)
        self.assertEqual(totals["distinctRows"], 53)
        self.assertEqual(shared.count("⟨"), 53)

    def test_unnumbered_source_shards_in_history_driver(self):
        import tempfile
        sys.path.insert(0, str(HISTORY.parents[1] / "scripts"))
        from verification import constitution_history_audit as driver
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            base = root / "CnLaw/Semantics/Constitution"
            body = base / "0-Preamble"
            body.mkdir(parents=True)
            numbered = base / "1-GeneralPrinciples"
            numbered.mkdir()
            for paragraph in range(1, 14):
                (body / f"{paragraph:03d}-Paragraph.lean").write_text(
                    f'formalized_article body retained_from .initial source body where\n'
                    f'  | S source{paragraph} source "{paragraph}[1]"\n    | NOUN "source"\n',
                    encoding="utf-8")
            (numbered / "001-First.lean").write_text(
                'formalized_article article1 retained_from .initial source 1 where\n'
                '  | S first source "1[1]"\n    | NOUN "first"\n', encoding="utf-8")
            imports = [s for s in driver.render_repository(root).splitlines() if s.startswith("import ")]
            self.assertEqual(driver.build_targets(root), [line.removeprefix("import ") for line in imports])
            self.assertEqual(imports, [
                *[f"import CnLaw.Semantics.Constitution.«0-Preamble».«{i:03d}-Paragraph»"
                  for i in range(1, 14)],
                "import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-First»",
                "import CnLaw.Generated.Corpus.Constitution",
                "import CnLaw.Kernel.Syntax.Tree.Corpus",
                "import CnLaw.Kernel.Syntax.Tree.Audit",
                "import CnLaw.Kernel.Syntax.Compiler.StaticRoster",
            ])

    def test_history_driver_selects_source_commands_not_filenames(self):
        import tempfile
        sys.path.insert(0, str(HISTORY.parents[1] / "scripts"))
        from verification import constitution_history_audit as driver
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            base = root / "CnLaw/Semantics/Constitution"
            base.mkdir(parents=True)
            with self.assertRaises(ValueError):
                driver.render_repository(root)
            with self.assertRaises(ValueError):
                driver.build_targets(root)
            for name in ["002-Second", "001-First", "001-IndependentShard"]:
                (base / f"{name}.lean").write_text(
                    'formalized_article document retained_from .initial source 1 where\n'
                    '  | S first source "1[1]"\n    | NOUN "first"\n', encoding="utf-8")
            (base / "Helper.lean").write_text("def helper := 1\n", encoding="utf-8")
            (base / "001-Legacy.lean").write_text("def old := 1\n", encoding="utf-8")
            test = base / "Tests/Sources"
            test.mkdir(parents=True)
            (test / "Example.lean").write_text(
                "-- @audit-support\nformalized_article fixture where\n", encoding="utf-8")
            imports = [s for s in driver.render_repository(root).splitlines() if s.startswith("import ")]
            self.assertEqual(driver.build_targets(root), [line.removeprefix("import ") for line in imports])
            self.assertEqual(imports, [
                "import CnLaw.Semantics.Constitution.«001-First»",
                "import CnLaw.Semantics.Constitution.«001-IndependentShard»",
                "import CnLaw.Semantics.Constitution.«002-Second»",
                "import CnLaw.Generated.Corpus.Constitution",
                "import CnLaw.Kernel.Syntax.Tree.Corpus",
                "import CnLaw.Kernel.Syntax.Tree.Audit",
                "import CnLaw.Kernel.Syntax.Compiler.StaticRoster",
            ])
        for invalid in [["X", "X"], ["X\nimport Y"]]:
            with self.assertRaises(ValueError):
                driver.render(invalid)

    def test_pinned_texts(self):
        records = archive_rows()
        self.assertCountEqual((Path(row["local_file"]).name for row in records),
                              (path.name for path in HISTORY.glob("*.txt")))
        for row in records:
            with self.subTest(file=Path(row["local_file"]).name):
                digest = hashlib.sha256((HISTORY / Path(row["local_file"]).name).read_bytes()).hexdigest()
                self.assertEqual(digest, row["sha256"])

    def test_lean_version_pins_match_independent_source_files(self):
        # Edition identity is registered in Lean, but the independent text pin
        # comes from the corpus manifest, not another handwritten Version.
        root = HISTORY.parents[1]
        sys.path.insert(0, str(root / "scripts"))
        from verification.norm_verify_generation import historical_text

        subprocess.run(["lake", "build", "CnLaw.Semantics.Constitution.Editions"],
                       cwd=root, check=True, capture_output=True, text=True)
        code = """import CnLaw.Semantics.Constitution.Editions
open CnLaw.Semantics.Constitution
#eval do
  for edition in [Edition.amended2004, .amended2018] do
    let some ref := editionFamily.reference? edition | throw (IO.userError "unregistered edition")
    IO.println (ref.instrument ++ " " ++ ref.key)
"""
        result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=root, input=code,
                                check=True, capture_output=True, text=True)
        lines = result.stdout.splitlines()
        self.assertEqual(len(lines), 2)
        for line, year in zip(lines, (2004, 2018)):
            law, edition = line.split()
            path = HISTORY / f"edition-{year}.txt"
            row, = [r for r in archive_rows() if Path(r["local_file"]).name == path.name]
            self.assertEqual((law, edition), (row["law_id"], row["edition"]))
            raw = path.read_bytes()
            self.assertEqual(row["sha256"], hashlib.sha256(raw).hexdigest())
            self.assertEqual(historical_text(law, edition), (raw.decode("utf-8"), "fixed official text"))
            self.assertIsNone(historical_text("synthetic-other-law", edition))

    def test_version_identity_keys_match_pinned_adoption_headers(self):
        # Amendment decisions identify the resulting edition, not a reconstructed
        # full edition or an automatically inferred commencement date.
        paths = ["edition-1954.txt", "edition-1975.txt", "edition-1978.txt",
                 "amendment-1979.txt", "amendment-1980.txt", "edition-1982.txt",
                 "amendment-1988.txt", "amendment-1993.txt", "amendment-1999.txt",
                 "amendment-2004.txt", "amendment-2018.txt"]
        pins = {Path(row["local_file"]).name: row["sha256"] for row in
                archive_rows()}
        expected = []
        for name in paths:
            raw = (HISTORY / name).read_bytes()
            self.assertEqual(hashlib.sha256(raw).hexdigest(), pins[name])
            header = unicodedata.normalize("NFKC", "\n".join(raw.decode("utf-8").splitlines()[:2]))
            match = re.search(r"(\d{4})年(\d{1,2})月(\d{1,2})日", header)
            self.assertIsNotNone(match, name)
            y, m, d = map(int, match.groups())
            expected.append(f"{y:04d}-{m:02d}-{d:02d}")
        root = HISTORY.parents[1]
        subprocess.run(["lake", "build", "CnLaw.Semantics.Constitution.Editions"],
                       cwd=root, check=True, capture_output=True, text=True)
        code = """import CnLaw.Semantics.Constitution.Editions
open CnLaw.Semantics.Constitution
#eval IO.println (String.intercalate "\\n" editionFamily.keys)
"""
        result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=root,
                                input=code, check=True, capture_output=True, text=True)
        self.assertEqual(result.stdout.splitlines(), expected)

    def test_edition_replay(self):
        subprocess.run([sys.executable, "test_reconstruct.py"], cwd=HISTORY, check=True)
