#!/usr/bin/env python3
"""Offline unit tests for scripts/auto_merge_converged.py and its workflow contract."""

from __future__ import annotations

import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

import auto_merge_converged as amc  # noqa: E402
import repo_rsi_digest as rsi  # noqa: E402

HEAD_SHA = "a" * 40
OLD_SHA = "b" * 40
ZERO_DRIFT: dict = {"complete": True, "commits": [], "files": []}


def _v2_converged_body(head: str = HEAD_SHA, *, high_impact: bool = False) -> str:
    hi_lines = "\n**High-Impact**: REQUIRED\n- **High-Impact**: PASS — verified.\n" if high_impact else "\n"
    return (
        f"### Independent PR Audit (`{head}`)\n\n"
        f"**Scope**: K{hi_lines}"
        "- **Intent**: PASS — ok\n"
        "- **System**: PASS — ok\n"
        "- **Safety**: PASS — ok\n"
        "- **K**: PASS — ok\n\n"
        "**VERDICT: CONVERGED**\n"
    )


def _make_check_run(
    name: str,
    *,
    status: str = "COMPLETED",
    conclusion: str = "SUCCESS",
    run_id: int = 50001,
    run_attempt: int = 1,
    created_at: str = "2026-12-19T08:00:00Z",
    workflow_name: str = amc.CANONICAL_CI_WORKFLOW,
    include_run_meta: bool = True,
) -> dict:
    ctx: dict = {
        "__typename": "CheckRun",
        "name": name,
        "status": status,
        "conclusion": conclusion,
        "startedAt": created_at,
        "completedAt": created_at,
        "databaseId": run_id * 10 + run_attempt,
    }
    if include_run_meta:
        ctx["checkSuite"] = {
            "workflowRun": {
                "databaseId": run_id,
                "runNumber": 100,
                "runAttempt": run_attempt,
                "event": "pull_request",
                "createdAt": created_at,
                "workflow": {"name": workflow_name},
            }
        }
    return ctx


def _make_commit(
    oid: str = HEAD_SHA,
    *,
    author_login: str | None = "contrib1",
    author_email: str = "contrib1@users.noreply.github.com",
    committer_login: str | None = "contrib1",
    committer_name: str = "Contributor",
    committer_email: str = "contrib1@users.noreply.github.com",
    message: str = "feat(demo): add model",
) -> dict:
    return {
        "commit": {
            "oid": oid,
            "author": {
                "user": {"login": author_login} if author_login is not None else None,
                "name": author_login or "Unknown",
                "email": author_email,
            },
            "committer": {
                "user": {"login": committer_login} if committer_login is not None else None,
                "name": committer_name,
                "email": committer_email,
            },
            "message": message,
        }
    }


def _make_pr(
    *,
    number: int = 100,
    author: str = "contrib1",
    state: str = "OPEN",
    is_draft: bool = False,
    base_ref: str = "main",
    head_ref: str = "feat/demo",
    head_owner: str = "contrib1",
    head_sha: str = HEAD_SHA,
    mergeable: str = "MERGEABLE",
    merge_state: str = "CLEAN",
    labels: list[str] | None = None,
    files: list[str] | None = None,
    files_truncated: bool = False,
    unresolved_threads: int = 0,
    threads_truncated: bool = False,
    reviews: list[dict] | None = None,
    reviews_truncated: bool = False,
    commits: list[dict] | None = None,
    commits_truncated: bool = False,
    check_contexts: list[dict] | None = None,
    checks_truncated: bool = False,
    updated_at: str = "2026-12-19T08:00:00Z",
) -> dict:
    if labels is None:
        labels = ["dept:economic", "track:cross-disciplinary"]
    if files is None:
        files = ["CnLaw/Semantics/Economic/Demo/Rule.lean"]
    if reviews is None:
        reviews = [
            {
                "author": {"login": "zaenzhang", "__typename": "User"},
                "authorAssociation": "MEMBER",
                "state": "APPROVED",
                "body": _v2_converged_body(head_sha),
                "submittedAt": "2026-12-19T08:05:00Z",
                "commit": {"oid": head_sha},
            }
        ]
    if commits is None:
        commits = [_make_commit(head_sha, author_login=author, committer_login=author)]
    if check_contexts is None:
        check_contexts = [
            _make_check_run("verify"),
            _make_check_run("verify-national"),
        ]
    return {
        "number": number,
        "title": f"PR #{number}",
        "url": f"https://github.com/lean-cn-law/lean-cn-law/pull/{number}",
        "state": state,
        "isDraft": is_draft,
        "baseRefName": base_ref,
        "headRefName": head_ref,
        "headRefOid": head_sha,
        "mergeable": mergeable,
        "mergeStateStatus": merge_state,
        "createdAt": "2026-12-19T07:00:00Z",
        "updatedAt": updated_at,
        "author": {"login": author},
        "headRepositoryOwner": {"login": head_owner},
        "labels": {"pageInfo": {"hasNextPage": False}, "nodes": [{"name": l} for l in labels]},
        "files": {"pageInfo": {"hasNextPage": files_truncated}, "nodes": [{"path": f} for f in files]},
        "reviewThreads": {
            "pageInfo": {"hasNextPage": threads_truncated},
            "nodes": [{"isResolved": False} for _ in range(unresolved_threads)],
        },
        "reviews": {"pageInfo": {"hasPreviousPage": reviews_truncated}, "nodes": reviews},
        "commits": {"pageInfo": {"hasNextPage": commits_truncated}, "nodes": commits},
        "headCommit": {
            "nodes": [
                {
                    "commit": {
                        "oid": head_sha,
                        "statusCheckRollup": {
                            "contexts": {
                                "pageInfo": {"hasNextPage": checks_truncated, "endCursor": None},
                                "nodes": check_contexts,
                            }
                        },
                    }
                }
            ]
        },
    }


class AutoMergeGateTests(unittest.TestCase):
    def test_ordinary_pr_requires_parsed_independent_audit_not_bare_lgtm_approval(self) -> None:
        # Positive 1: parsed V2 CONVERGED inside APPROVED body (post-#3214).
        dec_approved = amc.evaluate_pr(_make_pr(), main_drift=ZERO_DRIFT)
        self.assertTrue(dec_approved.eligible, dec_approved)
        self.assertEqual(dec_approved.action, "MERGE")
        self.assertEqual(dec_approved.converged_by, ("zaenzhang",))

        # Positive 2: parsed V2 CONVERGED inside COMMENTED body.
        commented_pr = _make_pr(
            reviews=[
                {
                    "author": {"login": "Acfufu", "__typename": "User"},
                    "authorAssociation": "OWNER",
                    "state": "COMMENTED",
                    "body": _v2_converged_body(),
                    "submittedAt": "2026-12-19T08:05:00Z",
                    "commit": {"oid": HEAD_SHA},
                }
            ]
        )
        dec_commented = amc.evaluate_pr(commented_pr, main_drift=ZERO_DRIFT)
        self.assertTrue(dec_commented.eligible, dec_commented)
        self.assertEqual(dec_commented.converged_by, ("Acfufu",))

        # Negative: bare APPROVED vote with body "LGTM" (no parsed independent audit) must HOLD.
        bare_lgtm = _make_pr(
            reviews=[
                {
                    "author": {"login": "zaenzhang", "__typename": "User"},
                    "authorAssociation": "MEMBER",
                    "state": "APPROVED",
                    "body": "LGTM",
                    "submittedAt": "2026-12-19T08:05:00Z",
                    "commit": {"oid": HEAD_SHA},
                }
            ]
        )
        dec_bare = amc.evaluate_pr(bare_lgtm, main_drift=ZERO_DRIFT)
        self.assertFalse(dec_bare.eligible)
        self.assertEqual(dec_bare.action, "HOLD_NEEDS_AUDIT")

        # Negative: ordinary follow-up comment by same reviewer supersedes earlier CONVERGED.
        superseded = _make_pr(
            reviews=[
                {
                    "author": {"login": "zaenzhang", "__typename": "User"},
                    "authorAssociation": "MEMBER",
                    "state": "COMMENTED",
                    "body": _v2_converged_body(),
                    "submittedAt": "2026-12-19T08:05:00Z",
                    "commit": {"oid": HEAD_SHA},
                },
                {
                    "author": {"login": "zaenzhang", "__typename": "User"},
                    "authorAssociation": "MEMBER",
                    "state": "COMMENTED",
                    "body": "Hold on, checking one more edge case",
                    "submittedAt": "2026-12-19T08:06:00Z",
                    "commit": {"oid": HEAD_SHA},
                },
            ]
        )
        self.assertFalse(amc.evaluate_pr(superseded, main_drift=ZERO_DRIFT).eligible)

    def test_participants_exclude_commit_authors_coauthors_and_hold_incomplete_identity(self) -> None:
        # Maintainer who pushed a fix commit onto contrib1's PR is NOT an independent reviewer.
        pushed_by_reviewer = _make_pr(
            commits=[
                _make_commit(OLD_SHA, author_login="contrib1", committer_login="contrib1"),
                _make_commit(HEAD_SHA, author_login="zaenzhang", committer_login="zaenzhang"),
            ]
        )
        dec_pushed = amc.evaluate_pr(pushed_by_reviewer, main_drift=ZERO_DRIFT)
        self.assertFalse(dec_pushed.eligible)
        self.assertEqual(dec_pushed.action, "SKIP")

        # Maintainer listed as Co-authored-by via GitHub noreply is ALSO excluded.
        coauthored_by_reviewer = _make_pr(
            commits=[
                _make_commit(
                    HEAD_SHA,
                    author_login="contrib1",
                    committer_login="contrib1",
                    message="fix: polish\n\nCo-authored-by: zaenzhang <23573175+zaenzhang@users.noreply.github.com>",
                )
            ]
        )
        self.assertFalse(amc.evaluate_pr(coauthored_by_reviewer, main_drift=ZERO_DRIFT).eligible)

        # Unlinked commit author identity must fail closed for human review.
        unlinked_author = _make_pr(
            commits=[_make_commit(HEAD_SHA, author_login=None, author_email="mystery@example.com")]
        )
        dec_unlinked = amc.evaluate_pr(unlinked_author, main_drift=ZERO_DRIFT)
        self.assertFalse(dec_unlinked.eligible)
        self.assertEqual(dec_unlinked.action, "HOLD_PARTICIPANT_UNKNOWN")

        # Unresolved human Co-authored-by email must fail closed.
        unresolved_coauthor = _make_pr(
            commits=[
                _make_commit(
                    HEAD_SHA,
                    message="feat: add rule\n\nCo-authored-by: Mystery <mystery@example.com>",
                )
            ]
        )
        dec_co = amc.evaluate_pr(unresolved_coauthor, main_drift=ZERO_DRIFT)
        self.assertFalse(dec_co.eligible)
        self.assertEqual(dec_co.action, "HOLD_PARTICIPANT_UNKNOWN")

        # Truncated commits pagination must fail closed.
        trunc_commits = _make_pr(commits_truncated=True)
        self.assertEqual(amc.evaluate_pr(trunc_commits, main_drift=ZERO_DRIFT).action, "HOLD_PARTICIPANT_UNKNOWN")

        # Known AI co-author trailer + GitHub web-flow committer remain eligible.
        ai_and_webflow = _make_pr(
            commits=[
                _make_commit(
                    HEAD_SHA,
                    author_login="contrib1",
                    committer_login=None,
                    committer_name="GitHub",
                    committer_email="noreply@github.com",
                    message="feat: model\n\nCo-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>",
                )
            ]
        )
        self.assertTrue(amc.evaluate_pr(ai_and_webflow, main_drift=ZERO_DRIFT).eligible)

    def test_checks_order_independence_truncation_and_same_valid_run(self) -> None:
        # 1. Truncated check contexts must fail closed even if page 1 has both checks SUCCESS.
        trunc = _make_pr(checks_truncated=True)
        dec_trunc = amc.evaluate_pr(trunc, main_drift=ZERO_DRIFT)
        self.assertFalse(dec_trunc.eligible)
        self.assertEqual(dec_trunc.action, "HOLD_CI")

        # 2. Same name swapped order WITHOUT unique run metadata: BOTH orders must fail closed.
        c_fail = _make_check_run("verify", conclusion="FAILURE", include_run_meta=False)
        c_pass = _make_check_run("verify", conclusion="SUCCESS", include_run_meta=False)
        c_nat = _make_check_run("verify-national", conclusion="SUCCESS", include_run_meta=False)
        for pair in ([c_fail, c_pass, c_nat], [c_pass, c_fail, c_nat]):
            dec = amc.evaluate_pr(_make_pr(check_contexts=pair), main_drift=ZERO_DRIFT)
            self.assertFalse(dec.eligible)
            self.assertEqual(dec.action, "HOLD_CI")

        # 3. Same workflowRun re-run: attempt 1 FAIL + attempt 2 PASS -> MERGE in BOTH orders.
        a1_fail = _make_check_run("verify", conclusion="FAILURE", run_id=600, run_attempt=1)
        a2_pass = _make_check_run("verify", conclusion="SUCCESS", run_id=600, run_attempt=2)
        nat_pass = _make_check_run("verify-national", conclusion="SUCCESS", run_id=600, run_attempt=1)
        for order in ([a1_fail, a2_pass, nat_pass], [a2_pass, a1_fail, nat_pass]):
            dec = amc.evaluate_pr(_make_pr(check_contexts=order), main_drift=ZERO_DRIFT)
            self.assertTrue(dec.eligible, dec)

        # 4. Same workflowRun re-run: attempt 1 PASS + attempt 2 FAIL -> HOLD_CI in BOTH orders.
        a1_pass = _make_check_run("verify", conclusion="SUCCESS", run_id=600, run_attempt=1)
        a2_fail = _make_check_run("verify", conclusion="FAILURE", run_id=600, run_attempt=2)
        for order in ([a1_pass, a2_fail, nat_pass], [a2_fail, a1_pass, nat_pass]):
            dec = amc.evaluate_pr(_make_pr(check_contexts=order), main_drift=ZERO_DRIFT)
            self.assertFalse(dec.eligible)
            self.assertEqual(dec.action, "HOLD_CI")

        # 5. Split workflowRuns (verify green in run 600, verify-national green in newer run 601) -> HOLD_CI.
        split = [
            _make_check_run("verify", run_id=600, created_at="2026-12-19T08:00:00Z"),
            _make_check_run("verify-national", run_id=601, created_at="2026-12-19T08:05:00Z"),
        ]
        self.assertEqual(amc.evaluate_pr(_make_pr(check_contexts=split), main_drift=ZERO_DRIFT).action, "HOLD_CI")

        # 6. Newer run FAILED after older run PASSED -> HOLD_CI regardless of order.
        old_v = _make_check_run("verify", run_id=600, created_at="2026-12-19T08:00:00Z")
        old_n = _make_check_run("verify-national", run_id=600, created_at="2026-12-19T08:00:00Z")
        new_v_fail = _make_check_run("verify", conclusion="FAILURE", run_id=601, created_at="2026-12-19T08:05:00Z")
        new_n_pass = _make_check_run("verify-national", run_id=601, created_at="2026-12-19T08:05:00Z")
        for order in ([old_v, old_n, new_v_fail, new_n_pass], [new_v_fail, new_n_pass, old_v, old_n]):
            self.assertEqual(amc.evaluate_pr(_make_pr(check_contexts=order), main_drift=ZERO_DRIFT).action, "HOLD_CI")

        # 7. Tie at identical runAttempt or identical createdAt across 2 runs -> HOLD_CI.
        tie_attempt = [a1_pass, _make_check_run("verify", conclusion="FAILURE", run_id=600, run_attempt=1), nat_pass]
        self.assertEqual(amc.evaluate_pr(_make_pr(check_contexts=tie_attempt), main_drift=ZERO_DRIFT).action, "HOLD_CI")

        tie_ts = [
            _make_check_run("verify", run_id=700, created_at="2026-12-19T08:00:00Z"),
            _make_check_run("verify-national", run_id=700, created_at="2026-12-19T08:00:00Z"),
            _make_check_run("verify", conclusion="FAILURE", run_id=701, created_at="2026-12-19T08:00:00Z"),
        ]
        self.assertEqual(amc.evaluate_pr(_make_pr(check_contexts=tie_ts), main_drift=ZERO_DRIFT).action, "HOLD_CI")

        # 8. StatusContext spoofing or non-canonical workflow name or in-progress run -> HOLD_CI.
        spoofed_status = [
            {"__typename": "StatusContext", "context": "verify", "state": "SUCCESS"},
            _make_check_run("verify-national"),
        ]
        self.assertEqual(amc.evaluate_pr(_make_pr(check_contexts=spoofed_status), main_drift=ZERO_DRIFT).action, "HOLD_CI")

        wrong_wf = [
            _make_check_run("verify", workflow_name="Untrusted Workflow"),
            _make_check_run("verify-national"),
        ]
        self.assertEqual(amc.evaluate_pr(_make_pr(check_contexts=wrong_wf), main_drift=ZERO_DRIFT).action, "HOLD_CI")

        in_prog = [
            _make_check_run("verify", status="IN_PROGRESS", conclusion=""),
            _make_check_run("verify-national"),
        ]
        self.assertEqual(amc.evaluate_pr(_make_pr(check_contexts=in_prog), main_drift=ZERO_DRIFT).action, "HOLD_CI")

    def test_main_drift_blocks_2053_high_impact_infra_and_overlap_but_allows_disjoint_statutes(self) -> None:
        # 1. #2053 counterexample: High-Impact PR + ANY newer main commit (e.g. Tests/Semantics/ReviewOutputs.lean) -> HOLD_MAIN_DRIFT.
        hi_pr = _make_pr(
            files=["scripts/verification/verify_coverage.py"],
            reviews=[
                {
                    "author": {"login": "zaenzhang", "__typename": "User"},
                    "authorAssociation": "MEMBER",
                    "state": "COMMENTED",
                    "body": _v2_converged_body(high_impact=True),
                    "submittedAt": "2026-12-19T08:05:00Z",
                    "commit": {"oid": HEAD_SHA},
                }
            ],
        )
        drift_test_file = {
            "complete": True,
            "commits": [{"oid": "c" * 40, "committedDate": "2026-12-19T08:10:00Z"}],
            "files": ["Tests/Semantics/ReviewOutputs.lean"],
        }
        dec_2053 = amc.evaluate_pr(hi_pr, allow_high_impact=True, main_drift=drift_test_file)
        self.assertFalse(dec_2053.eligible)
        self.assertEqual(dec_2053.action, "HOLD_MAIN_DRIFT")

        # 2. #3181 counterexample: ordinary statute PR + main added a new CI/layout gate -> HOLD_MAIN_DRIFT.
        drift_gate = {
            "complete": True,
            "commits": [{"oid": "d" * 40, "committedDate": "2026-12-19T08:10:00Z"}],
            "files": ["scripts/verification/repo_layout.py", "ARCHITECTURE.md"],
        }
        self.assertEqual(amc.evaluate_pr(_make_pr(), main_drift=drift_gate).action, "HOLD_MAIN_DRIFT")

        # 3. Ordinary statute PR + overlapping statute scope on main -> HOLD_MAIN_DRIFT.
        drift_overlap = {
            "complete": True,
            "commits": [{"oid": "e" * 40, "committedDate": "2026-12-19T08:10:00Z"}],
            "files": ["CnLaw/Semantics/Economic/Demo/Other.lean"],
        }
        self.assertEqual(amc.evaluate_pr(_make_pr(), main_drift=drift_overlap).action, "HOLD_MAIN_DRIFT")

        # 4. Missing or incomplete main_drift fails closed.
        self.assertEqual(amc.evaluate_pr(_make_pr(), main_drift=None).action, "HOLD_MAIN_DRIFT")
        self.assertEqual(
            amc.evaluate_pr(_make_pr(), main_drift={"complete": False, "reason": "truncated"}).action,
            "HOLD_MAIN_DRIFT",
        )

        # 5. Disjoint isolated statute + chore(sync) drift on main -> MERGE allowed for ordinary statute PR.
        drift_disjoint = {
            "complete": True,
            "commits": [{"oid": "f" * 40, "committedDate": "2026-12-19T08:10:00Z"}],
            "files": [
                "CnLaw/Semantics/Administrative/InfectiousDisease/Response.lean",
                "data/semantic_coverage/infectious-disease-response.json",
                "docs/mapping/administrative/infectious-disease-response.md",
                "README.md",
                "site/index.html",
            ],
        }
        self.assertTrue(amc.evaluate_pr(_make_pr(), main_drift=drift_disjoint).eligible)

    def test_blocks_draft_non_main_blocking_labels_and_unresolved_threads(self) -> None:
        self.assertFalse(amc.evaluate_pr(_make_pr(is_draft=True), main_drift=ZERO_DRIFT).eligible)
        self.assertFalse(amc.evaluate_pr(_make_pr(base_ref="feat/parent"), main_drift=ZERO_DRIFT).eligible)
        for lbl in ("needs-legal-review", "needs-owner-decision", "do-not-merge"):
            self.assertFalse(amc.evaluate_pr(_make_pr(labels=[lbl]), main_drift=ZERO_DRIFT).eligible, lbl)
        self.assertFalse(amc.evaluate_pr(_make_pr(unresolved_threads=1), main_drift=ZERO_DRIFT).eligible)
        self.assertFalse(amc.evaluate_pr(_make_pr(threads_truncated=True), main_drift=ZERO_DRIFT).eligible)
        self.assertFalse(amc.evaluate_pr(_make_pr(reviews_truncated=True), main_drift=ZERO_DRIFT).eligible)
        self.assertFalse(amc.evaluate_pr(_make_pr(files_truncated=True), main_drift=ZERO_DRIFT).eligible)

    def test_same_reviewer_stale_cr_is_cleared_but_cross_reviewer_stale_cr_holds(self) -> None:
        same_rev = _make_pr(
            reviews=[
                {
                    "author": {"login": "zaenzhang", "__typename": "User"},
                    "authorAssociation": "MEMBER",
                    "state": "CHANGES_REQUESTED",
                    "body": "Fix proof",
                    "submittedAt": "2026-12-19T07:00:00Z",
                    "commit": {"oid": OLD_SHA},
                },
                {
                    "author": {"login": "zaenzhang", "__typename": "User"},
                    "authorAssociation": "MEMBER",
                    "state": "APPROVED",
                    "body": _v2_converged_body(),
                    "submittedAt": "2026-12-19T08:00:00Z",
                    "commit": {"oid": HEAD_SHA},
                },
            ]
        )
        self.assertTrue(amc.evaluate_pr(same_rev, main_drift=ZERO_DRIFT).eligible)

        cross_rev = _make_pr(
            reviews=[
                {
                    "author": {"login": "laazy", "__typename": "User"},
                    "authorAssociation": "OWNER",
                    "state": "CHANGES_REQUESTED",
                    "body": "Check edge case",
                    "submittedAt": "2026-12-19T07:00:00Z",
                    "commit": {"oid": OLD_SHA},
                },
                {
                    "author": {"login": "zaenzhang", "__typename": "User"},
                    "authorAssociation": "MEMBER",
                    "state": "APPROVED",
                    "body": _v2_converged_body(),
                    "submittedAt": "2026-12-19T08:00:00Z",
                    "commit": {"oid": HEAD_SHA},
                },
            ]
        )
        dec = amc.evaluate_pr(cross_rev, main_drift=ZERO_DRIFT)
        self.assertFalse(dec.eligible)
        self.assertEqual(dec.action, "HOLD_STALE_CROSS_CR")
        self.assertEqual(dec.stale_cross_reviewers, ("laazy",))

    def test_high_impact_gate_and_dynamic_delegation_for_3040_and_3246(self) -> None:
        # High-Impact path without V2 High-Impact verification -> HOLD_HIGH_IMPACT.
        bare_hi = _make_pr(number=201, files=["CnLaw/Kernel/Organization.lean"])
        dec_bare = amc.evaluate_pr(bare_hi, main_drift=ZERO_DRIFT)
        self.assertFalse(dec_bare.eligible)
        self.assertTrue(dec_bare.high_impact)
        self.assertEqual(dec_bare.action, "HOLD_HIGH_IMPACT")

        # High-Impact path with V2 High-Impact VERIFIED is STILL held when allow_high_impact=False (--no-high-impact).
        verified_hi = _make_pr(
            number=202,
            files=["CnLaw/Kernel/Organization.lean"],
            updated_at="2026-12-19T09:00:00Z",
            reviews=[
                {
                    "author": {"login": "zaenzhang", "__typename": "User"},
                    "authorAssociation": "MEMBER",
                    "state": "APPROVED",
                    "body": _v2_converged_body(high_impact=True),
                    "submittedAt": "2026-12-19T09:00:00Z",
                    "commit": {"oid": HEAD_SHA},
                }
            ],
        )
        self.assertEqual(
            amc.evaluate_pr(verified_hi, allow_high_impact=False, main_drift=ZERO_DRIFT).action,
            "HOLD_HIGH_IMPACT",
        )
        dec_hi = amc.evaluate_pr(verified_hi, allow_high_impact=True, main_drift=ZERO_DRIFT)
        self.assertTrue(dec_hi.eligible, dec_hi)
        older_ord = amc.evaluate_pr(_make_pr(number=101, updated_at="2026-12-19T06:00:00Z"), main_drift=ZERO_DRIFT)
        self.assertEqual([d.number for d in amc.rank_candidates([older_ord, dec_hi])], [202, 101])

        # Dynamic delegation compatibility with #3246 (expanded HIGH_IMPACT_INFRA_EXACT) and #3040 (bilingual parser).
        audit_script_pr = _make_pr(number=203, files=["scripts/audit_high_impact_merges.py"])
        with patch.object(rsi, "is_high_impact_infra_path", side_effect=lambda p: p == "scripts/audit_high_impact_merges.py"):
            dec_3246 = amc.evaluate_pr(audit_script_pr, allow_high_impact=False, main_drift=ZERO_DRIFT)
            self.assertTrue(dec_3246.high_impact)
            self.assertEqual(dec_3246.action, "HOLD_HIGH_IMPACT")

        bilingual_pr = _make_pr(
            number=204,
            reviews=[
                {
                    "author": {"login": "zaenzhang", "__typename": "User"},
                    "authorAssociation": "MEMBER",
                    "state": "COMMENTED",
                    "body": f"### 独立 PR 审查 (`{HEAD_SHA}`)\n**审查范围**: 法律语义\n**VERDICT: CONVERGED**",
                    "submittedAt": "2026-12-19T09:00:00Z",
                    "commit": {"oid": HEAD_SHA},
                }
            ],
        )
        with (
            patch.object(rsi, "_audit_details", return_value=("CONVERGED", "v2", False)),
            patch.object(rsi, "_evaluate_head_reviews", return_value=(True, True, "v2", False, "NOT_REQUIRED", False)),
        ):
            self.assertTrue(amc.evaluate_pr(bilingual_pr, main_drift=ZERO_DRIFT).eligible)

    def test_apply_mode_live_rechecks_stacked_children_and_main_drift_before_merge_and_retry(self) -> None:
        # Case A: New stacked child PR opens AFTER initial scan, right before merge -> MUST ABORT.
        pr_parent = _make_pr(number=301, head_owner="lean-cn-law", head_ref="feat/parent-live")
        merged_calls: list[tuple[str, int, str]] = []

        with (
            patch.object(amc, "fetch_open_prs", return_value=[pr_parent]),
            patch.object(amc, "fetch_single_pr", return_value=pr_parent),
            patch.object(amc, "fetch_stacked_child_prs", return_value=[999]),
            patch.object(amc, "fetch_main_drift", return_value=ZERO_DRIFT),
            patch.object(amc, "execute_squash_merge", side_effect=lambda r, n, s: (merged_calls.append((r, n, s)) or True, "ok")),
        ):
            rc = amc.main(["--apply", "--no-high-impact", "--max-merges", "5"])
        self.assertEqual(rc, 0)
        self.assertEqual(merged_calls, [])

        # Case B: Transient merge error triggers retry; on retry, breaking main infra drift appears -> MUST ABORT RETRY.
        pr_retry = _make_pr(number=302, head_owner="lean-cn-law", head_ref="feat/retry-drift")
        retry_calls: list[int] = []
        drift_seq = [
            ZERO_DRIFT,  # initial scan
            ZERO_DRIFT,  # live pre-merge check #1
            {  # live re-check during retry: new CI gate landed on main!
                "complete": True,
                "commits": [{"oid": "d" * 40, "committedDate": "2026-12-19T08:15:00Z"}],
                "files": ["scripts/verification/verify_coverage.py"],
            },
        ]

        def fail_transient(repo: str, number: int, sha: str) -> tuple[bool, str]:
            retry_calls.append(number)
            return False, "GraphQL: Base branch was modified. Review and try the merge again."

        with (
            patch.object(amc, "fetch_open_prs", return_value=[pr_retry]),
            patch.object(amc, "fetch_single_pr", return_value=pr_retry),
            patch.object(amc, "fetch_stacked_child_prs", return_value=[]),
            patch.object(amc, "fetch_main_drift", side_effect=drift_seq),
            patch.object(amc, "execute_squash_merge", side_effect=fail_transient),
            patch.object(amc.time, "sleep", return_value=None),
        ):
            rc = amc.main(["--apply", "--no-high-impact", "--max-merges", "5"])
        self.assertEqual(rc, 0)
        self.assertEqual(retry_calls, [302])  # Never retried after drift appeared!

        # Case B2: New stacked child PR opens DURING transient merge retry -> MUST ABORT RETRY.
        pr_retry_stack = _make_pr(number=304, head_owner="lean-cn-law", head_ref="feat/retry-child")
        retry_stack_calls: list[int] = []
        child_seq = [
            [],       # live pre-merge check #1: no child PR yet
            [1001],   # live re-check during retry: new child PR opened!
        ]

        def fail_transient_stack(repo: str, number: int, sha: str) -> tuple[bool, str]:
            retry_stack_calls.append(number)
            return False, "GraphQL: Base branch was modified. Review and try the merge again."

        with (
            patch.object(amc, "fetch_open_prs", return_value=[pr_retry_stack]),
            patch.object(amc, "fetch_single_pr", return_value=pr_retry_stack),
            patch.object(amc, "fetch_stacked_child_prs", side_effect=child_seq),
            patch.object(amc, "fetch_main_drift", return_value=ZERO_DRIFT),
            patch.object(amc, "execute_squash_merge", side_effect=fail_transient_stack),
            patch.object(amc.time, "sleep", return_value=None),
        ):
            rc = amc.main(["--apply", "--no-high-impact", "--max-merges", "5"])
        self.assertEqual(rc, 0)
        self.assertEqual(retry_stack_calls, [304])  # Never retried after child PR appeared!

        # Case B3: Paginated check contexts hydrated via fetch_all_head_check_contexts; failing page-2 check blocks.
        trunc_pr = _make_pr(number=305, checks_truncated=True)
        paginated_with_newer_fail = [
            _make_check_run("verify", run_id=600, created_at="2026-12-19T08:00:00Z"),
            _make_check_run("verify-national", run_id=600, created_at="2026-12-19T08:00:00Z"),
            _make_check_run("verify", conclusion="FAILURE", run_id=601, created_at="2026-12-19T08:05:00Z"),
        ]
        with (
            patch.object(amc, "fetch_all_head_check_contexts", return_value=paginated_with_newer_fail),
            patch.object(amc, "fetch_main_drift", return_value=ZERO_DRIFT),
        ):
            dec_page2 = amc._hydrate_and_evaluate(
                amc.DEFAULT_REPO,
                trunc_pr,
                open_non_main_bases=frozenset(),
                repo_owner="lean-cn-law",
                allow_high_impact=False,
            )
        self.assertFalse(dec_page2.eligible)
        self.assertEqual(dec_page2.action, "HOLD_CI")

        # Case C: Happy retry with UNKNOWN -> MERGEABLE + transient error -> succeeds and writes GITHUB_OUTPUT.
        list_pr = _make_pr(number=303, mergeable="UNKNOWN", merge_state="UNKNOWN")
        unknown_pr = _make_pr(number=303, mergeable="UNKNOWN", merge_state="UNKNOWN")
        fresh_pr = _make_pr(number=303, mergeable="MERGEABLE", merge_state="CLEAN")
        ok_calls: list[tuple[str, int, str]] = []

        def flake_once(repo: str, number: int, sha: str) -> tuple[bool, str]:
            ok_calls.append((repo, number, sha))
            if len(ok_calls) == 1:
                return False, "GraphQL: Base branch was modified. Review and try the merge again."
            return True, "merged"

        with tempfile.TemporaryDirectory() as tmp:
            gh_out = Path(tmp) / "github_output.txt"
            with (
                patch.object(amc, "fetch_open_prs", return_value=[list_pr]),
                patch.object(amc, "fetch_single_pr", side_effect=[list_pr, unknown_pr, fresh_pr, fresh_pr]),
                patch.object(amc, "fetch_stacked_child_prs", return_value=[]),
                patch.object(amc, "fetch_main_drift", return_value=ZERO_DRIFT),
                patch.object(amc, "execute_squash_merge", side_effect=flake_once),
                patch.object(amc.time, "sleep", return_value=None),
            ):
                rc = amc.main(["--apply", "--no-high-impact", "--max-merges", "5", "--github-output", str(gh_out)])
            self.assertEqual(rc, 0)
            self.assertEqual(ok_calls, [(amc.DEFAULT_REPO, 303, HEAD_SHA), (amc.DEFAULT_REPO, 303, HEAD_SHA)])
            self.assertIn("merged_count=1\n", gh_out.read_text(encoding="utf-8"))

    def test_workflow_security_and_post_batch_cache_refresh_contract(self) -> None:
        wf = (ROOT / ".github/workflows/converged-pr-automerge.yml").read_text(encoding="utf-8")
        self.assertNotIn("pull_request_target", wf)
        self.assertNotIn("pull_request:", wf)
        self.assertIn("schedule:", wf)
        self.assertIn("workflow_dispatch:", wf)
        self.assertIn("ref: main", wf)
        self.assertIn("persist-credentials: false", wf)
        self.assertIn("sparse-checkout:", wf)
        self.assertIn("scripts/auto_merge_converged.py", wf)
        self.assertIn("--no-high-impact", wf)
        self.assertIn("--github-output", wf)
        self.assertNotIn("--delete-branch", wf)
        self.assertIn("dry_run", wf)
        self.assertIn("steps.sweep.outputs.merged_count != '0'", wf)
        self.assertIn("gh workflow run ci.yml --repo \"$GITHUB_REPOSITORY\" --ref main", wf)


if __name__ == "__main__":
    unittest.main()
