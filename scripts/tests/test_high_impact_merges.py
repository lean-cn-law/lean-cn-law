"""Replay self-merge evidence offline."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import audit_high_impact_merges as audit  # noqa: E402

HEAD = "a" * 40
BEFORE = "2026-12-01T10:00:00Z"
MERGED = "2026-12-01T11:00:00Z"
AFTER = "2026-12-01T12:00:00Z"
BODY = f"""### Independent PR Audit (`{HEAD}`)
**Scope**: G
**High-Impact**: REQUIRED
- **Intent**: PASS — example
- **System**: PASS — example
- **Safety**: PASS — example
- **G**: PASS — example
- **High-Impact**: PASS — example
**VERDICT: CONVERGED**"""


def review(**changes):
    item = dict(author={"login": "other", "__typename": "User"}, commit={"oid": HEAD},
                body=BODY, state="COMMENTED", submittedAt=BEFORE, updatedAt=BEFORE,
                url="https://example.org/review")
    return {**item, **changes}


def pr(*reviews):
    return dict(author={"login": "Author"}, mergedBy={"login": "author"}, mergedAt=MERGED,
                headRefOid=HEAD, files=dict(nodes=[{"path": ".agents/skills/README.md"}],
                                           pageInfo={"hasNextPage": False}),
                reviews=dict(nodes=list(reviews), pageInfo={"hasPreviousPage": False}))


class TestMergeAudit(unittest.TestCase):
    def test_only_premerge_evidence(self):
        for node in [pr(), pr(review(submittedAt=AFTER, updatedAt=AFTER))]:
            self.assertEqual(audit.classify(node)["status"], "NO_PREMERGE_REVIEW")
        result = audit.classify(pr(review(), review(submittedAt=AFTER, updatedAt=AFTER)))
        self.assertEqual(result["status"], "EVIDENCE_FOUND")
        self.assertEqual(result["reviewsBeforeMerge"], ["https://example.org/review"])

    def test_wrong_version_or_non_independent(self):
        for item in [review(commit={"oid": "b" * 40}), review(body=BODY.replace(HEAD, "b" * 40)),
                     review(author={"login": "author", "__typename": "User"}),
                     review(author={"login": "robot", "__typename": "Bot"}),
                     review(state="APPROVED", body=""), review(state="CHANGES_REQUESTED")]:
            with self.subTest(item=item):
                self.assertEqual(audit.classify(pr(item))["status"], "CHECK_EVIDENCE")
        node = pr(review(), review(state="CHANGES_REQUESTED"))
        self.assertEqual(audit.classify(node)["status"], "CHECK_EVIDENCE")

    def test_auditor_is_in_scope(self):
        node = pr()
        node["files"]["nodes"] = [{"path": "scripts/audit_high_impact_merges.py"}]
        self.assertEqual(audit.classify(node)["status"], "NO_PREMERGE_REVIEW")
        node["files"]["nodes"][0]["path"] += ".bak"
        self.assertEqual(audit.classify(node)["status"], "OUT_OF_SCOPE")

    def test_incomplete_nodes(self):
        for key in ("state", "url"):
            item = review()
            del item[key]
            self.assertEqual(audit.classify(pr(item))["status"], "INCOMPLETE")
        for group in ("files", "reviews"):
            node = pr(review())
            node[group]["nodes"].append(None)
            self.assertEqual(audit.classify(node)["status"], "INCOMPLETE")

    def test_high_impact_review_format(self):
        legacy = f"""### Independent 3-Track Audit (`{HEAD}`)
- **Track 1 法源与条件** PASS　核对示例条文。
- **Track 2 工程与内核** PASS　核对示例测试。
- **Track 3 双语与链接** PASS　核对示例链接。
**VERDICT: CONVERGED**"""
        missing = "\n".join(line for line in BODY.splitlines() if "High-Impact" not in line)
        self.assertEqual(audit.rsi._audit_details(legacy, HEAD)[0], "CONVERGED")
        self.assertEqual(audit.rsi._audit_details(missing, HEAD)[0], "CONVERGED")
        for body in (legacy, missing):
            self.assertEqual(audit.classify(pr(review(body=body)))["status"], "CHECK_EVIDENCE")
        later = "2026-12-01T10:30:00Z"
        note = review(body="Thanks", updatedAt=later, submittedAt=later)
        self.assertEqual(audit.classify(pr(review(), note))["status"], "CHECK_EVIDENCE")
        inline = BODY.replace("PASS — example\n**VERDICT", "PASS — 豁免记录见示例链接。\n**VERDICT")
        self.assertEqual(audit.classify(pr(review(body=inline)))["status"], "EVIDENCE_FOUND")

    def test_uncertain_timeline(self):
        for change in [dict(updatedAt=AFTER), dict(submittedAt=MERGED), dict(author=None),
                       dict(state="DISMISSED"), dict(submittedAt=None)]:
            self.assertEqual(audit.classify(pr(review(**change)))["status"], "INCOMPLETE")

    def test_scope_and_pagination(self):
        node = pr()
        node["reviews"]["pageInfo"]["hasPreviousPage"] = True
        self.assertEqual(audit.classify(node)["status"], "INCOMPLETE")
        node["files"]["nodes"][0]["path"] = "README.md"
        self.assertEqual(audit.classify(node)["status"], "OUT_OF_SCOPE")
        node["files"]["pageInfo"]["hasNextPage"] = True
        self.assertEqual(audit.classify(node)["status"], "INCOMPLETE")
        self.assertEqual(audit.classify(dict(node, mergedBy={"login": "other"}))["status"], "NOT_SELF_MERGED")
        self.assertEqual(audit.classify(dict(node, mergedAt=None))["status"], "NOT_MERGED")
