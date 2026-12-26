"""One Norm review question, never a defect finding or a completed opinion."""
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import build_review as review
import review_desk
import review_exchange
import review_impact
import review_inbox
import review_queue


class NormReviewQuestionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        from build_defect_ledger import build_ledger
        cls.ledger = build_ledger(review.ROOT, include_source_proofs=True)
        cls.data = review.collect(ledger=cls.ledger)
        cls.packet, = [p for p in review_exchange.packets(cls.data) if p["id"] == "361dfe5b9568"]
        cls.card = "docs/review/standing-committee-scope.json"

    def change(self, name, mutate):
        original = Path.read_text
        path = review.ROOT / name
        content = original(path, encoding="utf-8")
        edited = mutate(content)
        self.assertNotEqual(content, edited)

        def read(p, *args, **kwargs):
            return edited if p == path else original(p, *args, **kwargs)

        with patch.object(Path, "read_text", read):
            return review.scope_question(review.ROOT)

    def test_exact_binding(self):
        p = self.packet
        self.assertTrue(review_inbox.public_card(p))
        self.assertNotIn("normBinding", p)
        self.assertEqual(p["group"], "premises")
        self.assertEqual(p["key"], review.question_key(p))
        self.assertFalse(review_impact.roots(review.evidence_material(p)))
        self.assertEqual(p["date"], "2018-03-11")
        self.assertNotIn("status", p)
        for key, value in (("article", 97), ("paragraph", "1"), ("edition", "2004-03-14"),
                           ("quotation", p["quote"][:4]), ("declaration", "other"),
                           ("models", []), ("readingDetail", None), ("conclusion", "altered")):
            def edit(text):
                card = json.loads(text)
                target = card["binding"]
                if key == "conclusion":
                    target = target["readingDetail"]
                target[key] = value
                return json.dumps(card, ensure_ascii=False)
            with self.subTest(field=key):
                self.assertIsNone(self.change(self.card, edit))

    def test_approval_and_sources(self):
        regs = "scripts/norm_verify_registrations.json"
        checks = "data/norm_verify_required_regressions.json"

        def snapshots(text, copies):
            doc = json.loads(text)
            source, = [s for s in doc["sources"] if s["declaration"] == "NormSemanticsPilot.constitution"]
            doc["sources"].remove(source)
            doc["sources"].extend([source] * copies)
            return json.dumps(doc)

        for count in (0, 2):
            self.assertIsNone(self.change(regs, lambda t: snapshots(t, count)))
        self.assertIsNone(self.change(checks, lambda t: json.dumps(
            [x for x in json.loads(t) if not x["function"].endswith(".standingCommitteeScopeReview")])))
        self.assertIsNone(self.change(self.packet["proof"], lambda t: t.replace("县级以上包含县级", "altered")))
        self.assertIsNone(self.change("scripts/norm_verify_witnesses.lean",
                                      lambda t: t.replace("standingPhrases", "otherPhrases")))
        self.assertIsNone(self.change("CnLaw/Generated/Constitution/NormVerify.lean",
                                      lambda t: t.replace("standingCommitteeScopeReview", "missing")))
        self.assertEqual(review.scope_question(review.ROOT)["kind"], self.packet["kind"])

    def test_inactive_guard_or_changed_snapshot_suppresses_card(self):
        path = "CnLaw/Generated/Constitution/NormVerify.lean"
        guard = ("#guard (fun results : List Bool => !results.isEmpty && results.all id)\n"
                 "  (CnLaw.Semantics.Constitution.LocalOrgans.standingCommitteeScopeReview\n"
                 "    CnLaw.Semantics.Constitution.LocalOrgans.standingCommitteeScope\n"
                 "    NormSemanticsPilot.constitution)")
        for original, replacement in (
            (guard, "/-\n" + guard + "\n-/"),
            ("items := CnLawNational.N.Constitution.S001.items", "items := []"),
            ("#guard CnLawNormVerify.snapshotMatchesSource", "-- #guard CnLawNormVerify.snapshotMatchesSource"),
            ("import CnLawNational.S.Constitution.S001", "-- import CnLawNational.S.Constitution.S001"),
        ):
            with self.subTest(original=original):
                self.assertIsNone(self.change(path, lambda t: t.replace(original, replacement, 1)))

    def test_commented_model_or_witness_suppresses_card(self):
        for path in (self.packet["proof"], "scripts/norm_verify_witnesses.lean"):
            with self.subTest(path=path):
                self.assertIsNone(self.change(path, lambda t: "/-\n" + t + "\n-/"))

    def test_relocated_quote_with_updated_manifest_suppresses_card(self):
        corpus = review.ROOT / "corpus/constitution-history"
        path = corpus / "edition-2018.txt"
        index = corpus / "sources.json"
        read = review.read
        lines = read(path).splitlines(keepends=True)
        i = lines.index(self.packet["quote"] + "\n")
        lines[i], lines[i + 1] = lines[i + 1], lines[i]
        changed = "".join(lines)
        sources = read(index).replace(review.digest(read(path)), review.digest(changed))
        self.assertNotEqual(sources, read(index))
        edits = {path: changed, index: sources}
        with patch.object(review, "read", lambda p: edits[p] if p in edits else read(p)):
            self.assertIsNone(review.scope_question(review.ROOT))

    def test_delivery_and_restoration(self):
        from tempfile import TemporaryDirectory
        current = review_impact.snapshot(self.data, "a" * 40)
        rid = self.packet["id"]
        # A stale card is withheld without a manual withdrawal or a ledger edit.
        card = review.ROOT / self.card
        read = review.read
        stale = json.loads(read(card))
        stale["modelDigest"] = "0" * 64
        with patch.object(review, "read", lambda p: json.dumps(stale) if p == card else read(p)):
            absent = review_impact.snapshot(review.collect(), "b" * 40)
        self.assertEqual(review_impact.compare(current, absent)["affected"],
                         {rid: {"material": ["removed"], "paths": []}})
        self.assertEqual(review_impact.compare(absent, current)["affected"],
                         {rid: {"material": ["added"], "paths": []}})
        packets = list(review_exchange.packets(self.data))
        for before, after in ((current, current), (current, absent)):
            _, batch = review_queue.build_bundle(before, after, None, packets)
            self.assertEqual(batch, [])
        manifest, batch = review_queue.build_bundle(absent, current, None, packets)
        self.assertEqual(batch, [self.packet])
        self.assertEqual(manifest["queue"][0]["material"], ["added"])
        self.assertEqual(review_queue.build_bundle(absent, current, None, packets), (manifest, batch))
        self.assertTrue(review_inbox.task_index(manifest, batch))
        with TemporaryDirectory() as tmp:
            directory = Path(tmp) / "bundle"
            review_queue.write_bundle(directory, manifest, batch)
            desk = review_desk.select(self.data, absent, current, directory)
            self.assertEqual([row["id"] for row in desk["pilot"]], [rid])
            with self.assertRaises(ValueError):
                review_desk.select(self.data, current, absent, directory)
        with self.assertRaisesRegex(ValueError, "invalid interval"):
            review_inbox.task_index(dict(manifest, comparison=dict(
                manifest["comparison"], after=current["head"] + "+local")), batch)

    def test_owner_and_snapshot(self):
        def detach(text):
            registry = json.loads(text)
            name = self.packet["proof"].removesuffix(".lean").replace("/", ".")
            for group in registry["groups"]:
                if name in group["imports"]:
                    group["imports"].remove(name)
            return json.dumps(registry)

        self.assertIsNone(self.change("scripts/norm_verify_registrations.json", detach))
        for layer in ("N", "S"):
            self.assertIsNone(self.change(f"CnLawNational/{layer}/Constitution/S001.lean",
                                          lambda t: t + "-- changed\n"))
        self.assertEqual(review.scope_question(review.ROOT)["kind"], self.packet["kind"])

    def test_receipt_is_not_an_opinion(self):
        import norm_verify_results as receiver
        from tempfile import TemporaryDirectory
        root = review.ROOT
        card = review.scope_question(root)
        with patch.object(receiver, "_resolve", return_value=(None, "fixture")), patch.object(
                receiver, "_execute", return_value=[True] * 14):
            first, second = [review.scope_receipt(root, card, receiver) for _ in range(2)]
            self.assertEqual(first["machine"], "PASS")
            self.assertNotEqual(first["batch"], second["batch"])
            self.assertEqual(first["basis"], second["basis"])
            self.assertNotIn("independent", first)
            self.assertEqual(review.scope_receipt(root, None, receiver)["reason"], "card")
        with TemporaryDirectory() as tmp, patch.object(receiver, "INVENTORY", Path(tmp, "absent")):
            missing = review.scope_receipt(root, card, receiver)
            self.assertEqual((missing["machine"], missing["reason"]), ("PENDING", "inventory"))
            links = Path(tmp, "docs/review/links")
            links.mkdir(parents=True)
            link = dict(kind="independent", ids=[card["id"]], edition=self.packet["edition"],
                        scopeKey=first["basis"], reviewer="fixture", reason="fixture", source="issues/2252")

            def state(receipt, *records):
                (links / "test.jsonl").write_text("".join(json.dumps(r) + "\n" for r in records))
                row = dict(card, edition=self.packet["edition"])
                review.evidence(Path(tmp), [row], scope=receipt)
                return row.get("status")

            self.assertIsNone(state(first))
            self.assertIsNone(state(missing, link))
            for status in ("FAIL", "ERROR", "REJECTED", "PENDING"):
                self.assertIsNone(state(dict(first, machine=status), link))
            self.assertIsNone(state(first, dict(link, scopeKey="old")))
            self.assertIsNone(state(first, dict(link, edition="old")))
            self.assertEqual(state(first, link), "independent")
            reopen = dict(link, kind="reopened")
            del reopen["scopeKey"]
            self.assertEqual(state(first, link, reopen), "reopened")
            self.assertEqual(state(first, link, reopen, link), "independent")

    def test_scope_and_shard_checks_survive_mixed_review_links(self):
        from tempfile import TemporaryDirectory

        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            path = root / "docs/review/links/review.jsonl"
            path.parent.mkdir(parents=True)
            receipt = dict(id="scope", machine="PASS", basis="verified")
            opinion = dict(kind="independent", ids=["prior", "ordinary"], edition="v1",
                           scopeKey="old", reviewer="fixture", reason="fixture", source="issues/2252")

            def read(*links):
                path.write_text("".join(json.dumps(link) + "\n" for link in links), encoding="utf-8")
                rows = [dict(id="scope", aliases=["prior"], edition="v1"),
                        dict(id="ordinary", edition="v1")]
                review.evidence(root, rows, scope=receipt, retired_split_ids={"split": ["p1", "p2"]})
                return [r.get("status") for r in rows]

            self.assertEqual(read(opinion), [None, "independent"])
            current = dict(opinion, scopeKey="verified")
            self.assertEqual(read(current), ["independent", "independent"])
            reopened = dict(opinion, kind="reopened", ids=["prior"])
            self.assertEqual(read(current, reopened), ["reopened", "independent"])
            with self.assertRaisesRegex(ValueError, "retired pre-split"):
                read(dict(opinion, ids=["scope", "split"]))
            with self.assertRaisesRegex(ValueError, "Invalid disposition"):
                read(dict(opinion, ids=["scope"], disposition="falsePositive"))
            receipt["basis"] = None
            self.assertEqual(read(dict(opinion, scopeKey=None)), [None, "independent"])

    def test_ambiguous_source_blocks_static_collection_and_verified_queue(self):
        import norm_verify_results as receiver
        rid = self.packet["id"]
        selected = dict(self.data, pilot=[self.packet], followUp={"changes": {rid: {}}})
        original = Path.read_text
        for path, key, field, reason in (
            (review.ROOT / "reports/national_300_skeleton_index.json", "statutes", "law_id", "source/version"),
            (receiver.gen.REGISTRATIONS, "sources", "law", "registry"),
        ):
            doc = json.loads(review.read(path))
            doc[key].append(next(row for row in doc[key] if row[field] == receiver.OBJECT["law"]))
            changed = json.dumps(doc)

            def read(p, *args, **kwargs):
                return changed if p == path else original(p, *args, **kwargs)

            with self.subTest(path=path), patch.object(Path, "read_text", read), patch.object(
                    receiver, "_resolve", side_effect=AssertionError("ambiguous input reached Lean")):
                self.assertIsNone(review.scope_question(review.ROOT))
                if key == "statutes":
                    # The live ledger rejects the corrupt catalogue even earlier.
                    with self.assertRaisesRegex(ValueError, "duplicate IDs"):
                        review.collect(scope_receiver=receiver)
                # With a prebuilt ledger the receiver must still reject the source.
                result = review.collect(scope_receiver=receiver, ledger=self.ledger if key == "statutes" else None)
                self.assertEqual(result["scopeReceipt"]["reason"], reason)
                self.assertNotIn(rid, {row["id"] for row in result["groups"][0]})
                self.assertNotIn(rid, {p["id"] for p in review_exchange.packets(result)})
                with patch.object(review, "collect", return_value=result), self.assertRaisesRegex(
                        ValueError, reason):
                    review_desk.verify_scope_batch(selected)
                self.assertIs(selected["scopeReceipt"], self.data["scopeReceipt"])

    def test_invalid_registration_shard_blocks_both_paths(self):
        import norm_verify_results as receiver
        shard = next(receiver.gen.REGISTRATIONS.with_suffix("").glob("*.json"))
        original = Path.read_text

        def malformed(path, *args, **kwargs):
            return "{}" if path == shard else original(path, *args, **kwargs)

        with patch.object(Path, "read_text", malformed), patch.object(
                receiver, "_resolve", side_effect=AssertionError("invalid shard reached Lean")):
            self.assertIsNone(review.scope_question(review.ROOT))
            batch = receiver.Batch()
            result = batch.receive(batch.export(), batch.export())
            self.assertEqual((result["status"], result["reason"], result["checks"]),
                             ("ERROR", "registry", []))

    def test_receiver_gates_queue_even_when_static_card_is_unchanged(self):
        import norm_verify_results as receiver
        rid = self.packet["id"]
        card = review.scope_question(review.ROOT)
        for status, reason, public, available in (
                ("PENDING", "source/version", "source/version", False),
                ("PENDING", "review", "review", False),
                ("PENDING", "Norm unavailable", "Norm unavailable", False),
                ("ERROR", "Norm unavailable", "Norm unavailable", False),
                ("ERROR", "registry", "registry", False),
                ("ERROR", "Missing national source module: /private/path", "execution", False),
                ("PENDING", "inventory", "inventory", True),
                ("PENDING", "inventory mismatch", "inventory mismatch", True),
                ("FAIL", None, None, True),
                ("PASS", None, None, True)):
            with self.subTest(status=status, reason=reason):
                selected = dict(self.data, pilot=[self.packet], followUp={"changes": {rid: {}}})
                result = dict(status=status, reason=reason, batch="a" * 32)
                with patch.object(receiver.Batch, "receive", return_value=result):
                    receipt = review.scope_receipt(review.ROOT, card, receiver)
                self.assertEqual((receipt["machine"], receipt["reason"]), (status, public))
                self.assertNotIn("/private", review.canonical(receipt))
                with patch.object(review, "collect", return_value=dict(self.data, scopeReceipt=receipt)):
                    if available:
                        review_desk.verify_scope_batch(selected)
                        self.assertIs(selected["scopeReceipt"], receipt)
                    else:
                        with self.assertRaisesRegex(ValueError, "refresh the queue"):
                            review_desk.verify_scope_batch(selected)
        for change in (dict(independent={"reviewer": "fixture"}), dict(basis="old")):
            with patch.object(review, "collect", return_value=dict(self.data, scopeReceipt=dict(receipt, **change))):
                with self.assertRaisesRegex(ValueError, "refresh the queue"):
                    review_desk.verify_scope_batch(selected)

        for change in (dict(edition="old"), dict(links=[{"kind": "reopened", "source": "issues/2252"}])):
            stale = dict(self.data, groups=[[dict(self.packet, **change)], [], [], []], scopeReceipt=receipt)
            with patch.object(review, "collect", return_value=stale):
                with self.assertRaisesRegex(ValueError, "refresh the queue"):
                    review_desk.verify_scope_batch(selected)
