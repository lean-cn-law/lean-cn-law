"""A05 → A06, a synthetic replay. An absent identifier has not necessarily retired."""
from dataclasses import replace
from itertools import combinations
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
sys.path.insert(0, str(Path(__file__).resolve().parent))
import review_desk
import review_exchange
import review_inbox
import review_queue
from review_support import Obligation, Registry, Table, VerifiedExit, binding
from test_review_queue import data, snapshot, unlinked

# (allowed answers, cause, cost). At most one common cause fails. Answer 1
# is the counterexample, 0 the trigger. Only the target catalogue omits n.
CLAIMS = {"n": ("0", "h", 2), "p": ("1", "i", 4), "mention": ("01", None, 0),
          "transcript": ("0", "h", 1), "original": ("0", "i", 2)}
FAILURES = ((), ("h",), ("i",))
OLD = Table("A05", frozenset(CLAIMS), (
    Obligation("1", (), frozenset({"n", "transcript", "original"})),
    Obligation("1", ("h",), frozenset({"original"})),
    Obligation("1", ("i",), frozenset({"n", "transcript"}))))
NEW = Table("A06", OLD.members - {"n"}, (
    Obligation("1", (), frozenset({"transcript", "original"})),
    Obligation("1", ("h",), frozenset({"original"})),
    Obligation("1", ("i",), frozenset({"transcript"}))))


def possible(plan, answer, failures):
    # Independent reference, working directly from the claims.
    return all(CLAIMS[name][1] in failures or answer in CLAIMS[name][0] for name in plan)


def passes(names):
    return [frozenset(plan) for size in range(len(names) + 1)
            for plan in combinations(sorted(names), size)
            if not any(possible(plan, "1", f) for f in FAILURES)]


class SupportTests(unittest.TestCase):
    def setUp(self):
        self.question = unlinked("formed", summary="共同可行答案 0，触发", example="同一事实")
        self.plans = passes(OLD.members)
        self.exit = VerifiedExit(binding(self.question, OLD, NEW), "r2", "register-2",
                                 frozenset({"n"}))

    def check(self, revision, receipt=None, **options):
        source = "register-2" if revision == "r2" else None
        return review_desk.support_question(self.question, OLD, NEW, self.plans,
                                            registry=Registry(revision, NEW.members, source),
                                            exit_record=receipt, **options)

    def test_complete_replay_and_withdrawal(self):
        self.assertEqual((len(self.plans), len(passes(NEW.members))), (12, 4))
        for revision, receipt, verified in (("r1", None, False), ("r2", self.exit, True),
                                             ("r3", None, False), ("r3", self.exit, False)):
            with self.subTest(revision=revision, receipt=bool(receipt)):
                card, direct = self.check(revision, receipt)
                reduced, report = self.check(revision, receipt, residual=True)
                self.assertEqual(card, reduced)
                self.assertEqual(report["results"], direct["results"])
                self.assertEqual(direct["checked"], [0, 1, 2])
                self.assertEqual(report["checked"], [] if verified else [2])
                passed = failed = outside = pending = 0
                plans = sorted(self.plans, key=sorted)
                for plan, result in zip(plans, report["results"], strict=True):
                    self.assertEqual(result["plan"], sorted(plan))
                    if verified and "n" in plan:
                        outside += 1
                        self.assertEqual(result["status"], "outside")
                        self.assertIsNone(result["missed"])
                        continue
                    missing = [i for i, f in enumerate(FAILURES)
                               if possible(plan & NEW.members, "1", f)]
                    self.assertEqual(result["missed"], missing)
                    self.assertEqual(result["pending"], sorted(plan - NEW.members))
                    self.assertTrue(any(possible(plan & NEW.members, "0", f) for f in FAILURES))
                    pending += result["status"] == "membership_pending"
                    passed += not missing
                    failed += bool(missing)
                self.assertEqual((passed, failed, outside, pending),
                                 (4, 0, 8, 0) if verified else (8, 4, 0, 8))

    def test_winners_alone_hide_the_bad_reduction(self):
        _, report = self.check("r1", residual=True)
        winners = [x for x in report["results"] if sum(CLAIMS[n][2] for n in x["plan"]) == 3]
        self.assertEqual(len(winners), 2)
        self.assertTrue(all(x["missed"] == [] for x in winners))
        # Pretending absence proves exit hides four failures, including this pair.
        missed = [x for x in report["results"] if x["missed"]]
        self.assertEqual(len(missed), 4)
        self.assertIn(dict(plan=["n", "original"], pending=["n"],
                           status="membership_pending", missed=[2]), missed)
        self.assertEqual(NEW.obligations[2].faults, ("i",))

    def test_exit_must_cover_this_question_and_interval(self):
        for other in (replace(self.exit, source="other"),
                      replace(self.exit, retired=frozenset({"original"})),
                      replace(self.exit, revision="r1"),
                      replace(self.exit, binding=binding(self.question, NEW, OLD)),
                      replace(self.exit, binding=binding(dict(self.question, id="other"), OLD, NEW)),
                      replace(self.exit, binding=binding(self.question, OLD, replace(NEW, version="A07")))):
            _, report = self.check("r2", other, residual=True)
            self.assertEqual(report["evidence"]["exit"], "unusable")
            self.assertEqual(report["checked"], [2])
        # A matching revision alone cannot reactivate a withdrawn source.
        _, revoked = self.check("r3", replace(self.exit, revision="r3"), residual=True)
        self.assertEqual(revoked["checked"], [2])
        with self.assertRaisesRegex(ValueError, "registry"):
            self.check("", self.exit)
        self.plans.append(frozenset({"original"}))
        with self.assertRaisesRegex(ValueError, "old passing"):
            self.check("r2", self.exit, residual=True)

    def test_one_old_hit_cannot_be_split_and_failures_keep_their_tags(self):
        old = Table("a", OLD.members, (OLD.obligations[0],))
        new = Table("b", NEW.members, (
            Obligation("bad", (), frozenset({"original"})),
            Obligation("bad", ("h",), frozenset({"transcript"})),
            Obligation("other", ("i",), frozenset())))
        plan = frozenset({"n"})
        card, report = review_desk.support_question(
            self.question, old, new, [plan, plan], registry=Registry("r1", new.members),
            residual=True)
        self.assertEqual(report["checked"], [0, 1, 2])
        self.assertEqual([x["missed"] for x in report["results"]], [[0, 1, 2]])
        self.assertIn("同一事实", card["example"])
        self.assertEqual(card["summary"], self.question["summary"])
        duplicate = replace(new, obligations=new.obligations * 2)
        with self.assertRaisesRegex(ValueError, "ambiguous"):
            binding(self.question, old, duplicate)

    def test_inbox_replay_and_old_opinion(self):
        self.question["evidence"]["files"] = ["Example.lean"]
        self.exit = replace(self.exit, binding=binding(self.question, OLD, NEW))
        docs = [data(self.check(rev, record)[0]) for rev, record in
                (("r1", None), ("r2", self.exit), ("r3", None))]
        shots = [snapshot(doc, str(i) * 40) for i, doc in enumerate(docs, 1)]
        packets = [next(review_exchange.packets(doc)) for doc in docs]
        self.assertEqual(len({p["key"] for p in packets}), 3)
        with tempfile.TemporaryDirectory() as root:
            folders = []
            for i in (1, 2):
                previous, current = shots[i - 1:i + 1]
                manifest, batch = review_queue.build_bundle(previous, current, None, [packets[i]])
                self.assertEqual(batch, [packets[i]])
                self.assertEqual(review_inbox.receive(root, manifest, batch), "received")
                self.assertEqual(review_inbox.receive(root, manifest, batch), "duplicate")
                folder = Path(root) / (previous["head"] + "-" + current["head"]) / "bundle"
                folders.append(folder)
                selected = review_desk.select(docs[i], previous, current, folder)
                self.assertEqual(selected["pilot"], docs[i]["groups"][0])
                stale = dict(id="formed", key=packets[i - 1]["key"], assessment="yes",
                             reason="旧意见", sources=["旧依据"])
                with self.assertRaisesRegex(ValueError, "key"):
                    review_exchange.note(packets[i], stale, "offline")
                relabeled = dict(packets[i - 1], key=packets[i]["key"])
                relabeled_note = dict(stale, key=packets[i]["key"])
                with self.assertRaisesRegex(ValueError, "changed or unavailable"):
                    review_exchange.prepare(docs[i], [json.dumps(relabeled)],
                                            [json.dumps(relabeled_note)], "offline")
                note = review_exchange.note(packets[i], relabeled_note, "offline")
                self.assertFalse(note["finished"])
                self.assertEqual(note["basis"]["state"], "unknown")
            with self.assertRaisesRegex(ValueError, "manifest differs"):
                review_desk.select(docs[2], shots[1], shots[2], folders[0])

    def test_receipt_and_finding_are_not_inputs(self):
        for field, value in (("proofVersion", {}), ("proofSource", {}), ("status", "confirmed")):
            with self.assertRaisesRegex(ValueError, "available question"):
                review_desk.support_question(dict(self.question, **{field: value}), OLD, NEW,
                                             self.plans, registry=Registry("r1", NEW.members))
