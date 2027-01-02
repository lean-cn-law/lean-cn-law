from pathlib import Path
import json
import tempfile
import subprocess
import unittest
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from export_selected_review import checked_packet, checked_row, checked_edition, render_selected, sha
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

    def test_real_native_review_command_source_scope(self):
        # Exercise the actual two private-subset command programs, not a
        # hand-written packet or self-derived expected owner roster. The
        # fixture verifies the independently registered source archive.
        from check_term_import_cycles import header_imports
        root = Path(__file__).resolve().parents[3]
        packet_fixture = "tests/fixtures/authoring/review/CurrentReviewPacketFixture.lean"
        pilot_fixture = "tests/fixtures/authoring/review/SelectedPilotReviewCommand.lean"
        selected_command = "CnLawNormVerify/SelectedReviewCommand.lean"
        imports = header_imports(root, [packet_fixture, pilot_fixture, selected_command])
        from lean_module_path import source_path_for_module
        modules = sorted(module for module in set().union(*imports)
                         if (root / source_path_for_module(module)).is_file())
        self.assertTrue(modules, "fixtures must import actual project modules")
        subprocess.run(["lake", "build", *modules], cwd=root, check=True)

        def invoke(command, *args, reject=None):
            proc = subprocess.run(["lake", "env", "lean", "-j1", "--run", command, *args],
                                  cwd=root, text=True, encoding="utf-8", capture_output=True)
            if reject is not None:
                self.assertNotEqual(proc.returncode, 0, proc.stdout)
                self.assertIn(reject, proc.stdout + proc.stderr)
                return None
            self.assertEqual(proc.returncode, 0, proc.stdout[-2000:] + proc.stderr[-2000:])
            return proc.stdout

        def rows(stdout, law, edition, expected):
            result = checked_edition(stdout, edition)
            self.assertTrue(all(row["source"]["law"] == law for row in result))
            self.assertCountEqual([(row["source"]["articleKey"], tuple(row["source"]["position"]["path"]),
                                    row["source"]["identity"]) for row in result], expected)
            return {row["source"]["identity"]: row for row in result}

        # Fixed independent printed positions and genuine stable owners for
        # these deliberately bounded sample inputs (not a whole-law roster).
        exact = [("1", (1,1), "9:cn_01_0018:article1stateNature"),
                 ("1", (2,1), "9:cn_01_0018:article1fundamentalSystem"),
                 ("1", (2,2), "9:cn_01_0018:article1partyLeadership"),
                 ("1", (2,3), "9:cn_01_0018:article1prohibitUndermine"),
                 ("43", (1,1), "9:cn_01_0019:article43rightToRest"),
                 ("43", (2,1), "9:cn_01_0019:article43supportRest")]
        with tempfile.TemporaryDirectory() as folder:
            packet = str(Path(folder) / "private.bin")
            invoke(packet_fixture, packet)
            self.assertGreater(Path(packet).stat().st_size, 0)
            result = rows(invoke(selected_command, packet, "2", "2018-03-11", "--all-provisions"),
                          "cn_01_001", "2018-03-11", exact)
            # Deliberately absent first-source owners must remain unresolved.
            missing=result[exact[1][2]]["competitionReview"]
            self.assertEqual(len(missing),1)
            self.assertEqual(missing[0]["status"],"unresolved-certificate")
            self.assertNotIn("pairs",missing[0])
            self.assertFalse(result[exact[2][2]]["competitionReview"])
            for identity in (exact[0][2], exact[1][2], exact[4][2]):
                self.assertEqual(checked_row(invoke(selected_command, packet, "2", "2018-03-11", identity),
                                             "2018-03-11", identity), result[identity])
            # Actual independent first-owner paragraphs; no whole body coverage claim.
            supports = [("0",(5,1),"9:cn_01_0018:preambleparagraph5.sentence1"),
                        ("0",(5,2),"9:cn_01_0018:preambleparagraph5.sentence2"),
                        ("0",(6,1),"9:cn_01_0018:preambleparagraph6.sentence1"),
                        ("0",(6,2),"9:cn_01_0018:preambleparagraph6.sentence2"),
                        ("0",(6,3),"9:cn_01_0018:preambleparagraph6.sentence3"),
                        ("0",(6,4),"9:cn_01_0018:preambleplaHistory"),
                        ("0",(6,5),"9:cn_01_0018:preambleparagraph6.sentence5"),
                        ("0",(6,6),"9:cn_01_0018:preambleparagraph6.sentence6"),
                        ("0",(6,7),"9:cn_01_0018:preambleparagraph6.sentence7")]
            contextual = str(Path(folder) / "private-context.bin")
            invoke(packet_fixture, contextual, "--competition-context")
            supported=rows(invoke(selected_command, contextual, "4", "2018-03-11", "--all-provisions"),
                           "cn_01_001", "2018-03-11", exact + supports)
            competition=supported[exact[1][2]]["competitionReview"]
            self.assertEqual(len(competition),1)
            self.assertEqual(competition[0]["status"],"certified")
            self.assertEqual(len(competition[0]["pairs"]),3)
            self.assertEqual(competition[0]["context"]["identity"],exact[2][2])
            self.assertEqual(competition[0]["context"]["position"],supported[exact[2][2]]["source"]["position"])
            self.assertFalse(supported[exact[2][2]]["competitionReview"])
            self.assertEqual(checked_row(invoke(selected_command, contextual, "4", "2018-03-11", exact[1][2]),
                                         "2018-03-11", exact[1][2]), supported[exact[1][2]])
            invoke(selected_command, packet, "3", "2018-03-11", "--all-provisions", reject="wrong accepted article roster")
            invoke(selected_command, packet, "2", "not-registered", "--all-provisions", reject="missing or ambiguous edition reference")
        civil = rows(invoke(pilot_fixture, "cn_03_001", "2020-05-28"), "cn_03_001", "2020-05-28",
             [("965", (1,1), "9:cn_03_00110:article965brokerage"),
              ("1124", (2,1), "9:cn_03_00111:article1124acceptance")])
        water = rows(invoke(pilot_fixture, "cn_07_007", "2016-07-02"), "cn_07_007", "2016-07-02",
             [("67", (1,1), "9:cn_07_0079:article67outletPenalty")])
        self.assertFalse(civil["9:cn_03_00110:article965brokerage"]["competitionReview"])
        [deadline] = civil["9:cn_03_00111:article1124acceptance"]["competitionReview"]
        self.assertEqual(deadline["status"], "conditional-theorem")
        self.assertEqual(deadline["conditionalDifference"]["measure"]["amount"], 60)
        self.assertEqual(deadline["conditionalDifference"]["measure"]["scale"], "calendarDay")
        self.assertNotIn("pairs", deadline)  # no actual case certificate
        [grouping] = water["9:cn_07_0079:article67outletPenalty"]["competitionReview"]
        self.assertEqual(grouping["status"], "logical-certified")
        self.assertEqual(len(grouping["logicalDifference"]["pairs"]), 1)
        self.assertNotIn("pairs", grouping)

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
