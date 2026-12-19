"""Tests for sharded NormVerify registrations, 3-mode complete_text, and law-closure conformance scoping."""
from __future__ import annotations

import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

import norm_verify_registrations as nvr
from generation import build_norm_verify as nv
from verification import check_semantics_conformance as csc


class ShardedRegistrationsAndCompleteTextTests(unittest.TestCase):
    def test_live_complete_text_laws_and_shards(self) -> None:
        regs = nvr.load_registrations()
        base = json.loads(nvr.REGISTRATIONS.read_text(encoding="utf-8"))
        shards = []
        for path in nvr.REGISTRATIONS.with_suffix("").glob("*.json"):
            shard = json.loads(path.read_text(encoding="utf-8"))
            if "edition" not in shard:
                shard["edition"] = nvr._derive_pinned_edition(shard, shard["law"], ROOT, path.name)
            shards.append(shard)
        self.assertCountEqual(
            [(s["law"], s["edition"]) for s in regs["sources"]],
            [(s["law"], s["edition"]) for s in base["sources"] + shards],
        )
        self.assertCountEqual(
            [g["module"] for g in regs["groups"]],
            {g["module"] for g in base["groups"]} | {s["owner"] for s in regs["sources"]},
        )

        complete_sources = [s for s in regs["sources"] if s.get("complete_text")]

        expected_counts = {
            "cn_01_001": 143,
            "cn_02_035": 120,
            "cn_03_001": 1260,
            "cn_03_006": 63,
            "cn_03_007": 266,
            "cn_03_020": 136,
            "cn_04_026": 86,
            "cn_04_044": 124,
            "cn_05_002": 22,
            "cn_06_010": 107,
            "cn_06_018": 98,
            "cn_06_020": 98,
            "cn_06_027": 71,
            "cn_09_007": 54,
        }
        catalog = nvr._load_national_statutes(ROOT)
        assert catalog is not None
        by_law = {s["law"]: s for s in complete_sources
                  if s["law"] in catalog and s["sha256"] == catalog[s["law"]]["sha256"]}
        self.assertLessEqual(set(expected_counts), set(by_law))

        for src in complete_sources:
            law_id = src["law"]
            self.assertTrue(src["fingerprint"].endswith(".sha256"), src["fingerprint"])
            self.assertIn(".", src["declaration"])
            articles = csc.complete_source_articles(src)
            self.assertTrue(articles, law_id)
            if law_id in expected_counts and src is by_law[law_id]:
                self.assertEqual(len(articles), expected_counts[law_id], law_id)
            self.assertTrue(all(a.law_id == law_id for a in articles))

        # Verify per-statute owners for newly sharded statutes
        self.assertEqual(by_law["cn_04_026"]["owner"], "CnLaw.Generated.Administrative.S026.NormVerify")
        self.assertEqual(by_law["cn_06_027"]["owner"], "CnLaw.Generated.Social.S027.NormVerify")
        self.assertEqual(by_law["cn_09_007"]["owner"], "CnLaw.Generated.Procedural.S007.NormVerify")

        # Civil Code Art. 939 (Property Services) must now have full complete_source_rows
        civil_rows = csc.complete_source_rows(by_law["cn_03_001"])
        art939 = [r for r in civil_rows if '(.ordinary 939), "1"' in r]
        self.assertEqual(len(art939), 1)
        self.assertIn("建设单位依法与物业服务人订立的前期物业服务合同", art939[0])

    def test_fail_closed_partial_excerpts_and_tampered_manifests(self) -> None:
        statutes = nvr._load_national_statutes(ROOT)
        assert statutes is not None

        # 1. Partial excerpt starting at article 1: criminal_law_general (103 / 505 articles)
        criminal_meta = statutes["cn_08_001"]
        partial_criminal = {
            "law": "cn_08_001",
            "edition": "2023-12-29",
            "effective": criminal_meta["effective_date"],
            "sha256": criminal_meta["sha256"],
            "complete_text": {
                "manifest": "corpus/manifest.json",
                "corpus_id": "criminal_law_general",
            },
        }
        with self.assertRaisesRegex(ValueError, "incomplete or mismatched article inventory"):
            csc.complete_source_articles(partial_criminal)

        # 2. Single-article excerpt: insurance_law_2015_article_56 (expected_start_article = 56)
        insurance_meta = statutes["cn_03_010"]
        partial_insurance = {
            "law": "cn_03_010",
            "edition": "2015-04-24",
            "effective": "2015-04-24",
            "sha256": insurance_meta["sha256"],
            "complete_text": {
                "manifest": "corpus/manifest.json",
                "corpus_id": "insurance_law_2015_article_56",
            },
        }
        with self.assertRaisesRegex(ValueError, "partial excerpt"):
            csc.complete_source_articles(partial_insurance)

        # 3. Incomplete multi-book Civil Code (omitting supplementary book 1259-1260)
        civil_meta = statutes["cn_03_001"]
        incomplete_civil = {
            "law": "cn_03_001",
            "edition": "2020-05-28",
            "effective": "2021-01-01",
            "sha256": civil_meta["sha256"],
            "complete_text": {
                "manifest": "corpus/manifest.json",
                "corpus_ids": [
                    "civil_code_general",
                    "civil_code_property",
                    "civil_code_contracts",
                    "civil_code_personality",
                    "civil_code_family",
                    "civil_code_succession",
                    "civil_code_tort",
                ],
            },
        }
        with self.assertRaisesRegex(ValueError, "incomplete or mismatched article inventory"):
            csc.complete_source_articles(incomplete_civil)

        # 4. Non-nationalLaw corpus entry (adminRegulation)
        non_national = {
            "law": "cn_04_026",
            "edition": "2007-12-14",
            "effective": "2008-01-01",
            "sha256": statutes["cn_04_026"]["sha256"],
            "complete_text": {
                "manifest": "corpus/manifest.json",
                "corpus_id": "annual_leave_regulation",
            },
        }
        with self.assertRaisesRegex(ValueError, "nationalLaw"):
            csc.complete_source_articles(non_national)

        # 5. Mismatched edition & effective date
        wrong_edition = {
            "law": "cn_03_007",
            "edition": "2018-10-26",
            "effective": "2024-07-01",
            "sha256": statutes["cn_03_007"]["sha256"],
            "complete_text": {
                "manifest": "corpus/manifest.json",
                "corpus_id": "company_law",
            },
        }
        with self.assertRaisesRegex(ValueError, "registered law edition"):
            csc.complete_source_articles(wrong_edition)

        # 6. Empty numbered article list cannot spoof unnumbered_body or numbered statute (#23 Item 5)
        unnumbered_decision = next(m for m in statutes.values() if m.get("is_unnumbered_body"))
        with self.assertRaisesRegex(ValueError, "requires exactly one body article"):
            nvr._verify_national_completeness([], unnumbered_decision, ROOT, "empty_test")
        with self.assertRaisesRegex(ValueError, "parsed article list is empty"):
            nvr._verify_national_completeness([], statutes["cn_05_002"], ROOT, "empty_numbered")

    def test_shard_validation_invariants_and_hermetic_isolation(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = Path(tmp)
            reg_file = tmp_dir / "custom_regs.json"
            reg_file.write_text('{"sources": [], "groups": []}\n', encoding="utf-8")

            # Without sibling custom_regs/ dir, real repo shards must NOT leak into custom_regs.json
            isolated = nvr.load_registrations(reg_file, root=ROOT)
            self.assertEqual(isolated, {"sources": [], "groups": []})

            shards_dir = tmp_dir / "custom_regs"
            shards_dir.mkdir()
            (shards_dir / "cn_05_002.json").write_text(
                json.dumps({
                    "law": "cn_05_002",
                    "edition": "2018-08-31",
                    "models": ["CnLaw.Semantics.Economic.IndividualIncomeTax.Rates"],
                }) + "\n",
                encoding="utf-8",
            )
            loaded = nvr.load_norm_verify_registrations(reg_file, root=ROOT)
            self.assertEqual(len(loaded["sources"]), 1)
            src = loaded["sources"][0]
            self.assertEqual(src["declaration"], "NormSemanticsPilot.snapshot_cn_05_002")
            self.assertEqual(src["fingerprint"], "CnLawNational.S.Economic.S002.sha256")
            self.assertEqual(src["statute"], "CnLawNational.S.Economic.S002.statute")
            self.assertEqual(src["items"], "CnLawNational.N.Economic.S002.items")
            self.assertEqual(src["owner"], "CnLaw.Generated.Economic.S002.NormVerify")
            self.assertEqual(
                loaded["groups"][0]["imports"],
                ["CnLaw.Semantics.Economic.IndividualIncomeTax.Rates"],
            )
            self.assertEqual(loaded["groups"][0]["witnesses"], [])
            self.assertEqual(loaded["groups"][0]["sources"], ["NormSemanticsPilot.snapshot_cn_05_002"])

            # Verify `load_registrations(root=tmp_root)` without `registrations_path` respects `root` (#62 Item 1)
            default_root_dir = tmp_dir / "root_default"
            (default_root_dir / "scripts").mkdir(parents=True)
            (default_root_dir / "scripts/norm_verify_registrations.json").write_text(
                '{"sources": [], "groups": []}\n',
                encoding="utf-8",
            )
            self.assertEqual(
                nvr.load_registrations(root=default_root_dir),
                {"sources": [], "groups": []},
            )

            # Verify base group extra keys (`witnesses`, `sources`, `parent_evidence_witnesses`,
            # `witness_source_projections`) are preserved intact (#62 Item 2)
            live_regs = nvr.load_registrations()
            const_group = next(g for g in live_regs["groups"] if g["module"] == "CnLaw.Generated.Constitution.NormVerify")
            self.assertIn("parent_evidence_witnesses", const_group)
            self.assertIn("witness_source_projections", const_group)
            civil_group = next(g for g in live_regs["groups"] if g["module"] == "CnLaw.Generated.CivilCommercial.NormVerify")
            self.assertIn("NormSemanticsPilot.civilCode", civil_group["sources"])
            self.assertTrue(civil_group["witnesses"])

            # Historical shard `<law>__<edition>.json` must inherit the exact same owner (#23 Item 1)
            (shards_dir / "cn_05_002__2011-06-30.json").write_text(
                json.dumps({
                    "law": "cn_05_002",
                    "edition": "2011-06-30",
                    "effective": "2011-09-01",
                    "sha256": "a" * 64,
                    "statute": "CnLawNational.S.Economic.S002.statute",
                    "fingerprint": "CnLawNational.S.Economic.S002.sha256",
                    "items": "CnLawNational.N.Economic.S002.items",
                }) + "\n",
                encoding="utf-8",
            )
            with_hist = nvr.load_registrations(reg_file, root=ROOT)
            self.assertEqual(len(with_hist["sources"]), 2)
            self.assertEqual(with_hist["sources"][1]["owner"], "CnLaw.Generated.Economic.S002.NormVerify")
            self.assertEqual(
                with_hist["sources"][1]["declaration"],
                "NormSemanticsPilot.snapshot_cn_05_002_2011_06_30",
            )
            self.assertEqual(len(with_hist["groups"]), 1)
            self.assertEqual(
                with_hist["groups"][0]["sources"],
                [
                    "NormSemanticsPilot.snapshot_cn_05_002",
                    "NormSemanticsPilot.snapshot_cn_05_002_2011_06_30",
                ],
            )

            # Conflicting owner for historical shard must fail closed
            (shards_dir / "cn_05_002__2011-06-30.json").write_text(
                json.dumps({
                    "law": "cn_05_002",
                    "edition": "2011-06-30",
                    "effective": "2011-09-01",
                    "owner": "CnLaw.Generated.Economic.NormVerify",
                    "sha256": "a" * 64,
                    "statute": "CnLawNational.S.Economic.S002.statute",
                    "fingerprint": "CnLawNational.S.Economic.S002.sha256",
                    "items": "CnLawNational.N.Economic.S002.items",
                }) + "\n",
                encoding="utf-8",
            )
            with self.assertRaisesRegex(ValueError, "share one owner"):
                nvr.load_registrations(reg_file, root=ROOT)
            (shards_dir / "cn_05_002__2011-06-30.json").unlink()

            # Dotless declaration must fail closed (#23 Item 1)
            (shards_dir / "cn_04_026.json").write_text(
                json.dumps({
                    "law": "cn_04_026",
                    "edition": "2021-01-22",
                    "declaration": "cn_04_026_current",
                }) + "\n",
                encoding="utf-8",
            )
            with self.assertRaisesRegex(ValueError, "invalid Lean qualified name for declaration"):
                nvr.load_registrations(reg_file, root=ROOT)

            # Wrong filename stem must fail closed
            (shards_dir / "cn_04_026.json").unlink()
            (shards_dir / "wrong_stem.json").write_text(
                json.dumps({"law": "cn_04_026", "edition": "2021-01-22"}) + "\n",
                encoding="utf-8",
            )
            with self.assertRaisesRegex(ValueError, "shard filename stem"):
                nvr.load_registrations(reg_file, root=ROOT)
            (shards_dir / "wrong_stem.json").unlink()

            # Unknown key must fail closed
            (shards_dir / "cn_04_026.json").write_text(
                json.dumps({"law": "cn_04_026", "edition": "2021-01-22", "extra": 1}) + "\n",
                encoding="utf-8",
            )
            with self.assertRaisesRegex(ValueError, "unsupported registration shard field"):
                nvr.load_registrations(reg_file, root=ROOT)
            (shards_dir / "cn_04_026.json").unlink()

            # Omitted edition derives from pinned corpus amended_date (2018-08-31), NEVER effective_date (2019-01-01)
            (shards_dir / "cn_05_002.json").write_text(
                json.dumps({
                    "law": "cn_05_002",
                    "complete_text": {"manifest": "corpus/manifest.json", "corpus_id": "income_tax_law"},
                }) + "\n",
                encoding="utf-8",
            )
            derived_ed = nvr.load_registrations(reg_file, root=ROOT)
            self.assertEqual(derived_ed["sources"][0]["edition"], "2018-08-31")
            self.assertEqual(derived_ed["sources"][0]["effective"], "2019-01-01")

            # Omitted edition without pinned corpus or ValidityEvents anchor must fail closed
            (shards_dir / "cn_05_002.json").write_text(
                json.dumps({"law": "cn_05_002"}) + "\n",
                encoding="utf-8",
            )
            with self.assertRaisesRegex(ValueError, "'edition' is required"):
                nvr.load_registrations(reg_file, root=ROOT)
            (shards_dir / "cn_05_002.json").write_text(
                json.dumps({"law": "cn_05_002", "edition": "2018-08-31"}) + "\n",
                encoding="utf-8",
            )

            # Non-JSON file in shard directory must fail closed
            (shards_dir / "notes.txt").write_text("stray", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "only regular \\*\\.json shard files"):
                nvr.load_registrations(reg_file, root=ROOT)

    def test_closure_scoping_precision_and_zero_blind_spots(self) -> None:
        regs = nvr.load_registrations()
        sources = regs["sources"]

        # 1. Civil Code PropertyBinding scopes strictly to cn_03_001 (1 law instead of 20!)
        civil_laws = nvr.referenced_laws_in_closure(
            ["CnLaw.Semantics.CivilCommercial.Contracts.PropertyBinding"],
            sources,
            root=ROOT,
        )
        self.assertEqual(civil_laws, {"cn_03_001"})
        s_imports, s_values, s_complete = csc.structural_snapshot_inputs(
            relevant_laws=civil_laws,
            registrations=regs,
        )
        self.assertEqual(s_imports, ["CnLawNational.S.CivilCommercial.S001"])
        self.assertNotIn("cn_01_001", s_values)
        self.assertNotIn("cn_04_026", s_complete)
        self.assertIn("cn_03_001", s_complete)

        # 2. EditionHistory symbol selectivity (#23 Item 3) & `dict[str, dict]` sources (#62 Item 3)
        # & `national_law_id` in `law_identity_links` (#62 Item 5):
        sources_by_decl = {s["declaration"]: dict(s) for s in sources}
        sources_no_ct = [dict(s, complete_text=None) for s in sources]
        tmap_no_ct = nvr._build_law_token_map(sources_no_ct, ROOT)
        self.assertEqual(tmap_no_ct.get("legislation_law"), {"cn_02_035"})
        leg_laws = nvr.referenced_laws_in_closure(
            ["CnLaw.Semantics.Constitutional.Legislation.Editions"],
            sources_by_decl,
            root=ROOT,
        )
        self.assertEqual(leg_laws, {"cn_02_035"})

        # Flat-dict `source.json` and `{"manifest": "..."}` without `"file"` (#62 Item 4)
        with tempfile.TemporaryDirectory() as tmp:
            flat_root = Path(tmp)
            (flat_root / "corpus/flat").mkdir(parents=True)
            md_bytes = "# 测试法\n\n第一条 独立单文件正文。\n".encode("utf-8")
            (flat_root / "corpus/flat/doc.md").write_bytes(md_bytes)
            import hashlib
            (flat_root / "corpus/flat/source.json").write_text(
                json.dumps({
                    "file": "doc.md",
                    "format": "single_md",
                    "law_id": "cn_99_001",
                    "edition": "2025-01-01",
                    "kind": "consolidated_edition",
                    "body_sha256": hashlib.sha256(md_bytes).hexdigest(),
                }) + "\n",
                encoding="utf-8",
            )
            flat_arts = csc.complete_source_articles(
                {
                    "law": "cn_99_001",
                    "edition": "2025-01-01",
                    "complete_text": {"manifest": "corpus/flat/source.json"},
                },
                root=flat_root,
            )
            self.assertEqual(len(flat_arts), 1)

        # 3. Domain enums with `.registered` constructor must NOT trigger false fallback (#26)
        factoring_laws = nvr.referenced_laws_in_closure(
            ["CnLaw.Semantics.CivilCommercial.Contracts.FactoringPriority"],
            sources,
            root=ROOT,
        )
        self.assertIsNotNone(factoring_laws)

        # 4. Synthetic closure tests: transitive import resolution, comment ignoring, & dynamic fallback
        with tempfile.TemporaryDirectory() as tmp:
            tmp_root = Path(tmp)
            (tmp_root / "CnLaw/Semantics/Topic").mkdir(parents=True)
            (tmp_root / "CnLaw/Kernel").mkdir(parents=True)
            (tmp_root / "CnLaw/Kernel/LawSource.lean").write_text(
                'def helper (id : String) := LawIdentity.registered id\n-- "宪法"\n',
                encoding="utf-8",
            )
            (tmp_root / "CnLaw/Semantics/Topic/Owner.lean").write_text(
                'import CnLaw.Kernel.LawSource\n-- cn_01_001 in comment ignored\n'
                'def src := "cn_04_026"\n',
                encoding="utf-8",
            )
            (tmp_root / "CnLaw/Semantics/Topic/Consumer.lean").write_text(
                "import CnLaw.Semantics.Topic.Owner\ndef x := src\n",
                encoding="utf-8",
            )
            scoped = nvr.referenced_laws_in_closure(
                ["CnLaw.Semantics.Topic.Consumer"],
                sources,
                root=tmp_root,
            )
            self.assertEqual(scoped, {"cn_04_026"})

            # Non-literal LawIdentity.registered in Semantics must trigger fail-closed None fallback
            (tmp_root / "CnLaw/Semantics/Topic/Dynamic.lean").write_text(
                "def makeId (s : String) := LawIdentity.registered s\n",
                encoding="utf-8",
            )
            fallback = nvr.referenced_laws_in_closure(
                ["CnLaw.Semantics.Topic.Dynamic"],
                sources,
                root=tmp_root,
            )
            self.assertIsNone(fallback)

            # Non-literal Provision `⟨.registered dyn, ...⟩` must also trigger fail-closed None fallback
            (tmp_root / "CnLaw/Semantics/Topic/DynamicProv.lean").write_text(
                'def p (dyn : String) := ⟨.registered dyn, "2021-07-15", (.ordinary 1), "1"⟩\n',
                encoding="utf-8",
            )
            self.assertIsNone(
                nvr.referenced_laws_in_closure(
                    ["CnLaw.Semantics.Topic.DynamicProv"],
                    sources,
                    root=tmp_root,
                )
            )

    def test_parenthesized_law_identity_and_topic_part_are_not_skipped(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            topic = root / "CnLaw/Semantics/Topic"
            topic.mkdir(parents=True)
            sources = [{"law": "cn_06_018"}]
            module = "CnLaw.Semantics.Topic.Owner"
            (topic / "Owner.lean").write_text("import CnLaw.Semantics.Topic.Part001\n", encoding="utf-8")
            part = topic / "Part001.lean"
            part.write_text('def law := "cn_06_018"\n', encoding="utf-8")
            self.assertEqual(nvr.referenced_laws_in_closure([module], sources, root=root), {"cn_06_018"})
            self.assertIn("CnLaw.Semantics.Topic.Part001", nv._semantics_import_closure({module}, root))
            for code in (
                'def p : Provision := ⟨(.registered ("cn_06_" ++ "018") : LawIdentity), "2012-12-28", (.ordinary 82), "1"⟩',
                'def p (dyn : String) : Provision := ⟨((.registered dyn)), "2012-12-28", (.ordinary 82), "1"⟩',
                'def idFor (s : String) : LawIdentity := .registered s',
                'def idFor (s : String) := (.registered s : LawSource.LawIdentity)',
                'def idFor (s : String) := (.registered s : CnLaw.LawSource.LawIdentity)',
            ):
                with self.subTest(code=code):
                    part.write_text(code + "\n", encoding="utf-8")
                    self.assertIsNone(nvr.referenced_laws_in_closure([module], sources, root=root))
                    self.assertIsNone(nv._scan_text_for_laws(code, {}, check_dynamic=True))

            for code in ('def law : LawIdentity := .registered "cn_06_018"',
                         'def law := (.registered "cn_06_018" : LawIdentity)'):
                part.write_text(code + "\n", encoding="utf-8")
                self.assertEqual(nvr.referenced_laws_in_closure([module], sources, root=root), {"cn_06_018"})
                self.assertEqual(nv._scan_text_for_laws(code, {}, check_dynamic=True), {"cn_06_018"})

    def test_inventory_batching_and_optional_wsl_lean_smoke(self) -> None:
        mods = [
            "CnLaw.Semantics.Social.A",
            "CnLaw.Semantics.Administrative.A",
            "CnLaw.Semantics.Administrative.B",
            "CnLaw.Semantics.CivilCommercial.A",
        ]
        batches = csc.inventory_module_batches(mods, max_batch_size=1)
        self.assertEqual(
            batches,
            [
                ["CnLaw.Semantics.Administrative.A"],
                ["CnLaw.Semantics.Administrative.B"],
                ["CnLaw.Semantics.CivilCommercial.A"],
                ["CnLaw.Semantics.Social.A"],
            ],
        )

        # If WSL Ubuntu + prebuilt `.lake/build` are available, verify compiled Conformance `#eval`
        # with scoped Civil Code complete_text + #2348 registeredCatalog.
        if not (ROOT / ".lake/build/lib/lean/CnLawNormVerify/Conformance.olean").is_file():
            return
        if shutil.which("wsl") is None:
            return
        regs = nvr.load_registrations()
        mod = "CnLaw.Semantics.CivilCommercial.Contracts.PropertyBinding"
        rel_laws = nvr.referenced_laws_in_closure([mod], regs["sources"], root=ROOT)
        self.assertEqual(rel_laws, {"cn_03_001"})
        s_imports, s_values, s_prelude, s_complete = csc.structural_snapshot_driver_inputs(
            relevant_laws=rel_laws,
            registrations=regs,
        )
        reg_cat = csc.registered_law_catalog_inputs()
        imports = sorted(
            {mod}
            | csc.edition_owner_candidates()
            | csc.organization_owner_candidates()
            | set(s_imports)
        )
        with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
            driver = Path(tmp) / "ScopedAuditSmoke.lean"
            driver.write_text(
                "".join(f"import {m}\n" for m in imports)
                + "import CnLawNormVerify.Conformance\n\n"
                + s_prelude
                + f'#eval auditSemantics ["{mod}"] "." false false {s_values} {s_complete} '
                + f"(registeredCatalog := {reg_cat})\n",
                encoding="utf-8",
            )
            rel_driver = driver.relative_to(ROOT).as_posix()
            proc = subprocess.run(
                [
                    "wsl",
                    "-d",
                    "Ubuntu",
                    "--",
                    "bash",
                    "-lc",
                    f'export PATH="$HOME/.elan/bin:$PATH"; lake env lean "{rel_driver}"',
                ],
                cwd=ROOT,
                capture_output=True,
                text=True,
                encoding="utf-8",
                check=False,
            )
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            self.assertIn(f"ARCHITECTURE PASS {mod}", proc.stdout)


if __name__ == "__main__":
    unittest.main()
