#!/usr/bin/env python3
"""Audited auto-merge engine for converged Ready PRs in lean-cn-law.

Solves the structural 'reviewed-but-unmerged' bottleneck without relaxing any
constitutional quality bar. Enforces all Step-6 merge preconditions from
`.agents/skills/lean-cn-law-pr-review/SKILL.md` fail-closed before invoking
`gh pr merge --squash --match-head-commit <40-char-sha>`:

1. Open, non-Draft PR targeting `main` with valid 40-char `headRefOid`.
2. Zero blocking labels (`needs-legal-review`, `needs-owner-decision`, `do-not-merge`).
3. Complete PR commit participant audit: excludes PR author, all commit authors,
   committers, and GitHub-noreply `Co-authored-by` logins from acting as
   independent reviewers; fails closed (`HOLD_PARTICIPANT_UNKNOWN`) when any
   commit has unlinked author/committer or unresolved human co-author identity.
4. Complete review history (`hasPreviousPage == false`) requiring a trusted
   non-participant human reviewer (`OWNER`, `MEMBER`, or `COLLABORATOR`) to give
   a parsed independent `VERDICT: CONVERGED` audit on exact `headRefOid` (via
   `repo_rsi_digest._evaluate_head_reviews`, supporting both `COMMENTED` and
   `APPROVED` bodies as well as bilingual templates), with zero active objections.
   Bare `APPROVED` votes without a parsed audit are held (`HOLD_NEEDS_AUDIT`).
5. High-Impact PRs (per `repo_rsi_digest.is_high_impact_infra_path`) require an
   explicit V2 `High-Impact` VERIFIED audit on `headRefOid` (and are held by
   default in scheduled runs via `--no-high-impact`).
6. Stale `CHANGES_REQUESTED` / `CHANGES_REQUIRED` on older commits is cleared
   only when the SAME reviewer subsequently gives parsed `VERDICT: CONVERGED` on
   `headRefOid`; stale objections from another trusted reviewer hold the PR
   (`HOLD_STALE_CROSS_CR`).
7. Zero unresolved review threads (fail-closed if paginated/incomplete).
8. Complete, order-independent, same-valid-run CI check verification: fails
   closed on truncated `statusCheckRollup` contexts, non-canonical workflows,
   `StatusContext` spoofing, pending runs, or ambiguous duplicate check names;
   requires both `verify` and `verify-national` to be `COMPLETED`/`SUCCESS` in
   the uniquely newest canonical workflow run on exact `headRefOid`.
9. Main-branch drift verification: compares `main` commits landed since the PR's
   authoritative CI run started; fails closed (`HOLD_MAIN_DRIFT`) for any drift
   on High-Impact PRs, any infra/gate/kernel/test drift on `main`, any
   overlapping statute scope, or incomplete drift data.
10. Live stacked-PR check right before EVERY merge and retry: re-queries open
    PRs targeting the candidate's branch before merging (`HOLD_STACKED`).
11. Atomic race-free merge with `--squash --match-head-commit <sha>` (never
    `--delete-branch`), bounded by `--max-merges` per run.
"""

from __future__ import annotations

import argparse
import dataclasses
import json
import re
import subprocess
import sys
import time
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Any, Sequence

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT / "scripts") not in sys.path:
    sys.path.insert(0, str(ROOT / "scripts"))

import repo_rsi_digest as rsi  # noqa: E402

DEFAULT_REPO = "lean-cn-law/lean-cn-law"
CANONICAL_CI_WORKFLOW = "Verify Lean 4 Formalization & Corpus Sync"
BLOCKING_LABELS: frozenset[str] = frozenset(
    {
        "needs-legal-review",
        "needs-owner-decision",
        "do-not-merge",
    }
)
TRUSTED_ASSOCIATIONS: frozenset[str] = frozenset({"OWNER", "MEMBER", "COLLABORATOR"})
REQUIRED_CHECKS: tuple[str, ...] = ("verify", "verify-national")
MERGEABLE_STATES: frozenset[str] = frozenset({"CLEAN", "HAS_HOOKS"})
TRANSIENT_MERGE_ERRORS: tuple[str, ...] = (
    "base branch was modified",
    "mergeability is still being calculated",
    "try again",
)

NON_HUMAN_COAUTHOR_EMAILS: frozenset[str] = frozenset(
    {
        "noreply@anthropic.com",
        "noreply@openai.com",
        "noreply@github.com",
        "noreply@google.com",
        "codex@openai.com",
        "copilot@github.com",
        "gemini@google.com",
    }
)
_COAUTHOR_RE = re.compile(r"(?im)^Co-authored-by:\s*(.+?)\s*<([^>]+)>\s*$")
_GH_NOREPLY_RE = re.compile(r"^(?:\d+\+)?([a-z0-9](?:[a-z0-9-]*[a-z0-9])?)@users\.noreply\.github\.com$", re.IGNORECASE)

MAIN_DRIFT_SAFETY_WINDOW_SECONDS = 60
MAX_MAIN_DRIFT_COMMITS = 30
COMPARE_FILES_LIMIT = 300

ISOLATED_STATUTE_PREFIXES: tuple[str, ...] = (
    "CnLaw/Semantics/",
    "data/semantic_coverage/",
    "docs/mapping/",
    "docs/en/mapping/",
    "docs/topics/",
    "docs/en/topics/",
)
AUTO_SYNC_GENERATED_PREFIXES: tuple[str, ...] = (
    "site/",
    "CnLaw/Generated/",
    "results/",
    "reports/",
)
AUTO_SYNC_GENERATED_EXACT: frozenset[str] = frozenset(
    {
        "README.md",
        "README_EN.md",
        "CnLaw.lean",
        "CnLaw/AxiomAudit.lean",
    }
)
DRIFT_BLOCKING_TOP_DIRS: frozenset[str] = frozenset(
    {
        "scripts",
        ".github",
        ".agents",
        "Tests",
        "CnLawNational",
        "corpus",
    }
)
DRIFT_BLOCKING_PREFIXES: tuple[str, ...] = (
    "CnLaw/Kernel/",
    "CnLaw/Shared/",
    "CnLaw/Core/",
    "CnLaw/Foundations/",
    "CnLaw/National/",
)
DRIFT_BLOCKING_EXACT: frozenset[str] = frozenset(
    {
        "ARCHITECTURE.md",
        "CLAUDE.md",
        "Main.lean",
        "lakefile.lean",
        "lakefile.toml",
        "lean-toolchain",
    }
)

_CHECK_CONTEXT_NODES = """
__typename
... on CheckRun {
  name status conclusion startedAt completedAt databaseId
  checkSuite {
    workflowRun {
      databaseId runNumber runAttempt event createdAt
      workflow { name }
    }
  }
}
... on StatusContext { context state createdAt }
"""

_PR_FIELDS = f"""
number title url state isDraft baseRefName headRefName headRefOid
mergeable mergeStateStatus createdAt updatedAt
author {{ login }}
headRepositoryOwner {{ login }}
labels(first: 25) {{
  pageInfo {{ hasNextPage }}
  nodes {{ name }}
}}
files(first: 100) {{
  pageInfo {{ hasNextPage }}
  nodes {{ path }}
}}
reviewThreads(first: 50) {{
  pageInfo {{ hasNextPage }}
  nodes {{ isResolved }}
}}
reviews(last: 100) {{
  pageInfo {{ hasPreviousPage }}
  nodes {{
    author {{ login __typename }}
    authorAssociation
    state
    body
    submittedAt
    commit {{ oid }}
  }}
}}
commits(first: 100) {{
  pageInfo {{ hasNextPage }}
  nodes {{
    commit {{
      oid
      author {{ user {{ login }} name email }}
      committer {{ user {{ login }} name email }}
      message
    }}
  }}
}}
headCommit: commits(last: 1) {{
  nodes {{
    commit {{
      oid
      statusCheckRollup {{
        contexts(first: 100) {{
          pageInfo {{ hasNextPage endCursor }}
          nodes {{ {_CHECK_CONTEXT_NODES} }}
        }}
      }}
    }}
  }}
}}
"""

_LIGHTWEIGHT_PR_FIELDS = """
number title url state isDraft baseRefName headRefName headRefOid updatedAt
author { login }
headRepositoryOwner { login }
labels(first: 25) {
  pageInfo { hasNextPage }
  nodes { name }
}
reviews(last: 30) {
  pageInfo { hasPreviousPage }
  nodes {
    author { login __typename }
    authorAssociation
    state
    body
    commit { oid }
  }
}
"""

LIST_OPEN_PRS_QUERY = f"""
query($owner: String!, $name: String!, $cursor: String) {{
  repository(owner: $owner, name: $name) {{
    pullRequests(states: OPEN, first: 100, after: $cursor, orderBy: {{field: UPDATED_AT, direction: DESC}}) {{
      pageInfo {{ hasNextPage endCursor }}
      nodes {{ {_LIGHTWEIGHT_PR_FIELDS} }}
    }}
  }}
}}
"""

SINGLE_PR_QUERY = f"""
query($owner: String!, $name: String!, $number: Int!) {{
  repository(owner: $owner, name: $name) {{
    pullRequest(number: $number) {{ {_PR_FIELDS} }}
  }}
}}
"""

COMMIT_CHECK_CONTEXTS_QUERY = f"""
query($owner: String!, $name: String!, $oid: GitObjectID!, $cursor: String) {{
  repository(owner: $owner, name: $name) {{
    object(oid: $oid) {{
      ... on Commit {{
        oid
        statusCheckRollup {{
          contexts(first: 100, after: $cursor) {{
            pageInfo {{ hasNextPage endCursor }}
            nodes {{ {_CHECK_CONTEXT_NODES} }}
          }}
        }}
      }}
    }}
  }}
}}
"""

CHECK_STACKED_CHILD_PRS_QUERY = """
query($owner: String!, $name: String!, $baseRef: String!) {
  repository(owner: $owner, name: $name) {
    pullRequests(states: OPEN, baseRefName: $baseRef, first: 5) {
      totalCount
      nodes { number }
    }
  }
}
"""

MAIN_HISTORY_QUERY = """
query($owner: String!, $name: String!) {
  repository(owner: $owner, name: $name) {
    defaultBranchRef {
      target {
        ... on Commit {
          oid
          committedDate
          history(first: 35) {
            pageInfo { hasNextPage }
            nodes {
              oid
              committedDate
              messageHeadline
              parents(first: 1) { nodes { oid } }
            }
          }
        }
      }
    }
  }
}
"""


@dataclasses.dataclass(frozen=True)
class MergeDecision:
    number: int
    title: str
    url: str
    author: str
    head_sha: str
    updated_at: str
    eligible: bool
    high_impact: bool
    # MERGE | HOLD_CI | HOLD_MAIN_DRIFT | HOLD_NEEDS_AUDIT | HOLD_PARTICIPANT_UNKNOWN
    # | HOLD_STALE_CROSS_CR | HOLD_STACKED | HOLD_HIGH_IMPACT | SKIP
    action: str
    reasons: tuple[str, ...]
    converged_by: tuple[str, ...]
    stale_cross_reviewers: tuple[str, ...]
    needs_mergeability_refresh: bool = False
    ci_created_at: str | None = None
    ci_workflow_run_id: int | None = None


def _parse_iso(ts: str | None) -> datetime | None:
    if not isinstance(ts, str) or not ts.strip():
        return None
    try:
        dt = datetime.fromisoformat(ts.strip().replace("Z", "+00:00"))
    except ValueError:
        return None
    if dt.tzinfo is None:
        dt = dt.replace(tzinfo=timezone.utc)
    return dt.astimezone(timezone.utc)


def _extract_pr_participants(
    pr: dict[str, Any],
    *,
    all_commits: Sequence[dict[str, Any]] | None = None,
) -> tuple[frozenset[str], bool, str]:
    """Collect all PR authors/committers/co-authors; fail closed on incomplete identity."""
    author = str((pr.get("author") or {}).get("login") or "").strip()
    if not author:
        return frozenset(), True, "missing PR author login"
    participants: set[str] = {author.casefold()}

    if all_commits is not None:
        commit_nodes = list(all_commits)
        commits_complete = True
    else:
        commits_conn = pr.get("commits") or {}
        commits_complete = (commits_conn.get("pageInfo") or {}).get("hasNextPage") is False
        commit_nodes = list(commits_conn.get("nodes") or [])

    if not commits_complete or not commit_nodes:
        return frozenset(participants), True, "incomplete or empty PR commits history"

    for node in commit_nodes:
        if not isinstance(node, dict):
            return frozenset(participants), True, "malformed commit node"
        c = node.get("commit") if isinstance(node.get("commit"), dict) else node
        oid_short = str(c.get("oid") or node.get("sha") or "")[:8] or "unknown"

        c_author = c.get("author") if isinstance(c.get("author"), dict) else {}
        a_user = ((c_author.get("user") or {}) if isinstance(c_author.get("user"), dict) else {}).get("login")
        if not a_user and isinstance(node.get("author"), dict):
            a_user = node["author"].get("login")
        if not isinstance(a_user, str) or not a_user.strip():
            return frozenset(participants), True, f"commit {oid_short} has unlinked author identity"
        participants.add(a_user.strip().casefold())
        author_email_cf = str(c_author.get("email") or "").strip().casefold()

        c_committer = c.get("committer") if isinstance(c.get("committer"), dict) else {}
        cm_user = ((c_committer.get("user") or {}) if isinstance(c_committer.get("user"), dict) else {}).get("login")
        if not cm_user and isinstance(node.get("committer"), dict):
            cm_user = node["committer"].get("login")
        if isinstance(cm_user, str) and cm_user.strip():
            participants.add(cm_user.strip().casefold())
        else:
            cm_name = str(c_committer.get("name") or "").strip()
            cm_email_cf = str(c_committer.get("email") or "").strip().casefold()
            if not (cm_name == "GitHub" and cm_email_cf == "noreply@github.com"):
                return frozenset(participants), True, f"commit {oid_short} has unlinked committer identity"

        msg = str(c.get("message") or "")
        for _co_name, co_email in _COAUTHOR_RE.findall(msg):
            email_cf = co_email.strip().casefold()
            m_noreply = _GH_NOREPLY_RE.fullmatch(email_cf)
            if m_noreply:
                participants.add(m_noreply.group(1).casefold())
            elif email_cf in NON_HUMAN_COAUTHOR_EMAILS:
                continue
            elif author_email_cf and email_cf == author_email_cf:
                continue
            else:
                return (
                    frozenset(participants),
                    True,
                    f"commit {oid_short} has unresolved Co-authored-by identity ({email_cf})",
                )

    return frozenset(participants), False, ""


def _filter_trusted_reviews(
    reviews_nodes: Sequence[dict[str, Any]],
    participants: frozenset[str],
) -> list[dict[str, Any]]:
    """Keep only human, non-participant, non-bot reviews from trusted repository members."""
    out: list[dict[str, Any]] = []
    for review in reviews_nodes:
        if not isinstance(review, dict):
            continue
        reviewer = review.get("author") or {}
        login = reviewer.get("login")
        if (
            reviewer.get("__typename") != "User"
            or not login
            or login.casefold() in participants
            or rsi._is_ignored_bot_login(login)
            or review.get("state") in {"PENDING", "DISMISSED"}
        ):
            continue
        assoc = str(review.get("authorAssociation") or "").upper()
        if assoc not in TRUSTED_ASSOCIATIONS:
            continue
        out.append(review)
    return out


def _evaluate_required_checks(
    pr: dict[str, Any],
    head_sha: str,
    *,
    required_checks: Sequence[str] = REQUIRED_CHECKS,
    all_check_contexts: Sequence[dict[str, Any]] | None = None,
    expected_workflow_name: str = CANONICAL_CI_WORKFLOW,
) -> tuple[bool, str, str | None, int | None]:
    """Order-independent, pagination-complete, single-valid-run check verification.

    Returns ``(ok, reason, ci_created_at, workflow_run_id)``.
    """
    req_set = set(required_checks)
    if all_check_contexts is not None:
        contexts = list(all_check_contexts)
        complete = True
    else:
        head_conn = pr.get("headCommit") or pr.get("commits") or {}
        nodes = head_conn.get("nodes") or []
        if not nodes:
            return False, "missing head commit check rollup", None, None
        commit_obj = nodes[-1].get("commit") or {}
        if commit_obj.get("oid") != head_sha:
            return False, "headCommit oid does not match headRefOid", None, None
        rollup = commit_obj.get("statusCheckRollup")
        if not rollup:
            return False, "missing statusCheckRollup on HEAD", None, None
        ctx_conn = rollup.get("contexts") or {}
        complete = (ctx_conn.get("pageInfo") or {}).get("hasNextPage") is False
        contexts = list(ctx_conn.get("nodes") or [])

    if not complete:
        return False, "truncated statusCheckRollup contexts", None, None

    # Group all matching required CheckRuns by workflowRun.databaseId.
    # Reject StatusContexts, non-canonical workflows, in-progress checks, or missing run identity.
    runs_meta: dict[int, tuple[datetime, str]] = {}
    runs_checks: dict[int, dict[str, list[tuple[int, str, str]]]] = {}

    for ctx in contexts:
        if not isinstance(ctx, dict):
            continue
        typename = str(ctx.get("__typename") or "")
        if "context" in ctx and ctx.get("context") in req_set:
            return False, f"StatusContext `{ctx['context']}` cannot satisfy canonical workflow check", None, None
        name = str(ctx.get("name") or "")
        if name not in req_set:
            continue
        if typename and typename != "CheckRun":
            return False, f"non-CheckRun context `{name}` ({typename}) rejected", None, None

        status = str(ctx.get("status") or "")
        conclusion = str(ctx.get("conclusion") or "")
        if status != "COMPLETED":
            return False, f"required check `{name}` not completed (status={status or 'UNKNOWN'})", None, None

        suite = ctx.get("checkSuite") if isinstance(ctx.get("checkSuite"), dict) else {}
        wf_run = suite.get("workflowRun") if isinstance(suite.get("workflowRun"), dict) else {}
        wf_name = str(((wf_run.get("workflow") or {}) if isinstance(wf_run.get("workflow"), dict) else {}).get("name") or "")
        if wf_name and expected_workflow_name and wf_name != expected_workflow_name:
            return False, f"non-canonical workflow `{wf_name}` emitted `{name}`", None, None

        run_id = wf_run.get("databaseId")
        run_attempt = wf_run.get("runAttempt")
        run_created_str = wf_run.get("createdAt")
        run_created_dt = _parse_iso(run_created_str)
        if (
            not isinstance(run_id, int)
            or isinstance(run_id, bool)
            or not isinstance(run_attempt, int)
            or isinstance(run_attempt, bool)
            or run_attempt < 1
            or run_created_dt is None
        ):
            return False, f"required check `{name}` lacks unique workflowRun identity/attempt/timestamp", None, None

        prev_meta = runs_meta.get(run_id)
        if prev_meta is not None and prev_meta[0] != run_created_dt:
            return False, f"inconsistent createdAt timestamps inside workflowRun {run_id}", None, None
        runs_meta[run_id] = (run_created_dt, str(run_created_str))
        runs_checks.setdefault(run_id, {}).setdefault(name, []).append((run_attempt, status, conclusion))

    if not runs_meta:
        return False, "required checks missing on HEAD", None, None

    # Deterministically select the uniquely newest canonical workflow run (order-independent).
    ordered_runs = sorted(runs_meta.items(), key=lambda item: (item[1][0], item[0]), reverse=True)
    if len(ordered_runs) >= 2 and ordered_runs[0][1][0] == ordered_runs[1][1][0]:
        return False, "ambiguous concurrent workflowRuns with identical createdAt", None, None

    latest_run_id, (_latest_dt, latest_created_str) = ordered_runs[0]
    latest_map = runs_checks.get(latest_run_id, {})

    missing_or_failed: list[str] = []
    for req in required_checks:
        entries = latest_map.get(req)
        if not entries:
            missing_or_failed.append(f"{req}=missing_in_run_{latest_run_id}")
            continue
        max_attempt = max(att for att, _, _ in entries)
        top_entries = [e for e in entries if e[0] == max_attempt]
        if len(top_entries) != 1:
            return (
                False,
                f"ambiguous duplicate `{req}` entries at workflowRun {latest_run_id} attempt {max_attempt}",
                None,
                None,
            )
        _, st, concl = top_entries[0]
        if (st, concl) != ("COMPLETED", "SUCCESS"):
            missing_or_failed.append(f"{req}={st}/{concl}(run={latest_run_id},attempt={max_attempt})")

    if missing_or_failed:
        return False, "latest workflow run failed or incomplete: " + ", ".join(missing_or_failed), None, None

    return True, "", latest_created_str, latest_run_id


def _statute_scope_keys(paths: Sequence[str]) -> set[str]:
    """Return coarse statute-level scope keys to detect same-statute overlap on main."""
    keys: set[str] = set()
    for p in paths:
        norm = p.strip().lstrip("/")
        if not norm:
            continue
        keys.add(norm)
        parts = norm.split("/")
        if len(parts) >= 4 and parts[0] == "CnLaw" and parts[1] == "Semantics":
            keys.add("/".join(parts[:4]))
    return keys


def _is_blocking_drift_path(path: str) -> bool:
    top_dir = path.split("/", 1)[0]
    return (
        rsi.is_high_impact_infra_path(path)
        or path in DRIFT_BLOCKING_EXACT
        or top_dir in DRIFT_BLOCKING_TOP_DIRS
        or path.startswith(DRIFT_BLOCKING_PREFIXES)
    )


def _evaluate_main_drift(
    main_drift: dict[str, Any] | None,
    *,
    high_impact: bool,
    candidate_paths: Sequence[str],
) -> tuple[bool, str]:
    """Verify commits landed on `main` since CI started cannot invalidate the PR's checks."""
    if main_drift is None or main_drift.get("complete") is not True:
        reason = str((main_drift or {}).get("reason") or "missing or truncated main drift check")
        return False, reason

    commits = main_drift.get("commits") or []
    if not commits:
        return True, ""

    if high_impact:
        return False, f"high-impact PR requires CI on current main ({len(commits)} newer main commit(s))"

    drift_files = [str(f) for f in (main_drift.get("files") or []) if f]
    if not drift_files:
        return False, "main advanced after CI but changed file list is unavailable"

    blocking_paths = sorted(p for p in drift_files if _is_blocking_drift_path(p))
    if blocking_paths:
        sample = ", ".join(blocking_paths[:3])
        return False, f"main changed infra/gate/kernel/test files after CI ({sample})"

    non_statute_candidate = sorted(p for p in candidate_paths if not p.startswith(ISOLATED_STATUTE_PREFIXES))
    if non_statute_candidate:
        return (
            False,
            f"non-statute PR requires CI on current main ({len(commits)} newer main commit(s), e.g. {non_statute_candidate[0]})",
        )

    unclassified_drift = sorted(
        p
        for p in drift_files
        if not p.startswith(ISOLATED_STATUTE_PREFIXES)
        and not p.startswith(AUTO_SYNC_GENERATED_PREFIXES)
        and p not in AUTO_SYNC_GENERATED_EXACT
    )
    if unclassified_drift:
        return False, f"main changed unclassified path after CI ({unclassified_drift[0]})"

    overlap = sorted(_statute_scope_keys(drift_files) & _statute_scope_keys(candidate_paths))
    if overlap:
        return False, f"main changed overlapping statute scope after CI ({overlap[0]})"

    return True, ""


def _collect_open_same_repo_bases(prs: Sequence[dict[str, Any]], repo_owner: str) -> set[str]:
    """Return branch names currently targeted as baseRefName by any open PR (excluding main)."""
    bases: set[str] = set()
    for pr in prs:
        base = str(pr.get("baseRefName") or "")
        if base and base != "main":
            bases.add(base)
    return bases


def evaluate_pr(
    pr: dict[str, Any],
    *,
    open_non_main_bases: set[str] | frozenset[str] = frozenset(),
    has_live_child_prs: bool | None = None,
    repo_owner: str = "lean-cn-law",
    required_checks: Sequence[str] = REQUIRED_CHECKS,
    allow_high_impact: bool = True,
    all_file_paths: Sequence[str] | None = None,
    all_commits: Sequence[dict[str, Any]] | None = None,
    all_check_contexts: Sequence[dict[str, Any]] | None = None,
    main_drift: dict[str, Any] | None = None,
) -> MergeDecision:
    """Deterministically evaluate whether a PR satisfies every constitutional merge gate."""
    number = int(pr.get("number") or 0)
    title = str(pr.get("title") or "")
    url = str(pr.get("url") or "")
    author = str((pr.get("author") or {}).get("login") or "")
    head_sha = str(pr.get("headRefOid") or "")
    updated_at = str(pr.get("updatedAt") or "")
    reasons: list[str] = []

    def decide(
        *,
        eligible: bool,
        high_impact: bool,
        action: str,
        converged_by: Sequence[str] = (),
        stale_cross: Sequence[str] = (),
        needs_refresh: bool = False,
        ci_created_at: str | None = None,
        ci_run_id: int | None = None,
    ) -> MergeDecision:
        return MergeDecision(
            number=number,
            title=title,
            url=url,
            author=author,
            head_sha=head_sha,
            updated_at=updated_at,
            eligible=eligible,
            high_impact=high_impact,
            action=action,
            reasons=tuple(reasons),
            converged_by=tuple(sorted(set(converged_by))),
            stale_cross_reviewers=tuple(sorted(set(stale_cross))),
            needs_mergeability_refresh=needs_refresh,
            ci_created_at=ci_created_at,
            ci_workflow_run_id=ci_run_id,
        )

    # Gate 1: Open, non-Draft, targeting main, valid 40-char SHA.
    if pr.get("state") != "OPEN":
        reasons.append(f"state={pr.get('state')}")
        return decide(eligible=False, high_impact=False, action="SKIP")
    if pr.get("isDraft"):
        reasons.append("draft PR")
        return decide(eligible=False, high_impact=False, action="SKIP")
    if pr.get("baseRefName") != "main":
        reasons.append(f"baseRefName={pr.get('baseRefName')} != main")
        return decide(eligible=False, high_impact=False, action="SKIP")
    if not author or not rsi._AUDIT_HEAD_SHA.fullmatch(head_sha):
        reasons.append("missing author or invalid 40-char headRefOid")
        return decide(eligible=False, high_impact=False, action="SKIP")

    # Gate 2: Labels complete & no blocking labels.
    labels_conn = pr.get("labels") or {}
    if (labels_conn.get("pageInfo") or {}).get("hasNextPage") is not False:
        reasons.append("truncated labels list")
        return decide(eligible=False, high_impact=False, action="SKIP")
    labels = {str(item.get("name") or "") for item in labels_conn.get("nodes") or []}
    blocked_labels = sorted(labels & BLOCKING_LABELS)
    if blocked_labels:
        reasons.append(f"blocking labels: {', '.join(blocked_labels)}")
        return decide(eligible=False, high_impact=False, action="SKIP")

    # Gate 3: Determine High-Impact file scope (fail-closed if files truncated without override).
    if all_file_paths is not None:
        paths = list(all_file_paths)
        files_complete = True
    else:
        files_conn = pr.get("files") or {}
        files_complete = (files_conn.get("pageInfo") or {}).get("hasNextPage") is False
        paths = [str(item.get("path") or "") for item in files_conn.get("nodes") or []]
    if not files_complete or not paths:
        reasons.append("incomplete or empty changed files list")
        return decide(eligible=False, high_impact=True, action="SKIP")
    high_impact = any(rsi.is_high_impact_infra_path(p) for p in paths)

    # Gate 4: Complete PR participant identity audit (exclude all commit authors/committers/co-authors).
    participants, incomplete_identity, identity_reason = _extract_pr_participants(pr, all_commits=all_commits)
    if incomplete_identity:
        reasons.append(f"incomplete participant identity: {identity_reason}")
        return decide(eligible=False, high_impact=high_impact, action="HOLD_PARTICIPANT_UNKNOWN")

    # Gate 5: Trusted non-participant independent review audit (complete history required).
    reviews_conn = pr.get("reviews") or {}
    if (reviews_conn.get("pageInfo") or {}).get("hasPreviousPage") is not False:
        reasons.append("truncated reviews history")
        return decide(eligible=False, high_impact=high_impact, action="SKIP")
    raw_reviews = reviews_conn.get("nodes") or []
    trusted_reviews = _filter_trusted_reviews(raw_reviews, participants)

    head_converged_by: set[str] = set()
    head_bare_approved_by: set[str] = set()
    head_blocked_by: set[str] = set()
    older_latest_state: dict[str, str] = {}

    for rev in trusted_reviews:
        login = str((rev.get("author") or {}).get("login") or "")
        key = login.casefold()
        state = str(rev.get("state") or "")
        oid = str((rev.get("commit") or {}).get("oid") or "")
        body = str(rev.get("body") or "")
        if oid == head_sha:
            if state == "CHANGES_REQUESTED":
                head_blocked_by.add(key)
                head_converged_by.discard(login)
                head_bare_approved_by.discard(login)
            elif state in {"COMMENTED", "APPROVED"}:
                verdict, _, _ = rsi._audit_details(body, head_sha)
                if verdict == "CONVERGED":
                    head_converged_by.add(login)
                    head_bare_approved_by.discard(login)
                    head_blocked_by.discard(key)
                elif verdict == "CHANGES_REQUIRED" or verdict is None:
                    head_blocked_by.add(key)
                    head_converged_by.discard(login)
                    head_bare_approved_by.discard(login)
                elif state == "APPROVED":
                    # Bare formal approval without a parsed independent audit on HEAD.
                    head_bare_approved_by.add(login)
                    head_converged_by.discard(login)
                else:
                    # Ordinary follow-up comment supersedes earlier positive evidence from same reviewer.
                    head_converged_by.discard(login)
        else:
            if state == "CHANGES_REQUESTED":
                older_latest_state[key] = "CHANGES_REQUESTED"
            elif state in {"COMMENTED", "APPROVED"}:
                verdict, _, _ = rsi._audit_details(body, oid)
                if verdict == "CHANGES_REQUIRED" or verdict is None:
                    older_latest_state[key] = "CHANGES_REQUESTED"
                elif verdict == "CONVERGED":
                    older_latest_state[key] = "CONVERGED"

    # Cross-check against canonical repo_rsi_digest._evaluate_head_reviews on the
    # participant-filtered trusted review subset (automatically inherits #3214 & #3040).
    trusted_node = {
        "headRefOid": head_sha,
        "reviews": {"pageInfo": {"hasPreviousPage": False}, "nodes": trusted_reviews},
    }
    rsi_converged, text_converged, _, hi_verified, hi_status, has_objection = rsi._evaluate_head_reviews(
        trusted_node,
        author,
        high_impact_needed=high_impact,
    )

    if head_blocked_by or has_objection:
        reasons.append("active non-participant objection or CHANGES_REQUESTED on HEAD")
        return decide(eligible=False, high_impact=high_impact, action="SKIP")

    if high_impact and not allow_high_impact:
        reasons.append("high-impact auto-merge disabled by flag")
        return decide(
            eligible=False,
            high_impact=True,
            action="HOLD_HIGH_IMPACT",
            converged_by=sorted(head_converged_by),
        )

    if not rsi_converged:
        if high_impact and text_converged and not (hi_verified and hi_status == "VERIFIED"):
            reasons.append(f"high-impact PR requires explicit V2 High-Impact VERIFIED audit (got {hi_status})")
            return decide(
                eligible=False,
                high_impact=True,
                action="HOLD_HIGH_IMPACT",
                converged_by=sorted(head_converged_by),
            )
        if head_bare_approved_by:
            reasons.append(
                f"formal APPROVED by {', '.join(sorted(head_bare_approved_by))} lacks parsed independent VERDICT: CONVERGED on HEAD"
            )
            return decide(eligible=False, high_impact=high_impact, action="HOLD_NEEDS_AUDIT")
        reasons.append("no trusted non-participant parsed VERDICT: CONVERGED on HEAD")
        return decide(eligible=False, high_impact=high_impact, action="SKIP")

    all_positive = sorted(head_converged_by)
    if not all_positive:
        reasons.append("no trusted non-participant parsed VERDICT: CONVERGED on HEAD")
        return decide(eligible=False, high_impact=high_impact, action="SKIP")

    if high_impact and not (hi_verified and hi_status == "VERIFIED"):
        reasons.append(f"high-impact PR requires explicit V2 High-Impact VERIFIED audit (got {hi_status})")
        return decide(eligible=False, high_impact=True, action="HOLD_HIGH_IMPACT", converged_by=all_positive)

    # Gate 6: Cross-reviewer stale CHANGES_REQUESTED safety.
    positive_keys = {u.casefold() for u in all_positive}
    stale_cross = sorted(k for k, st in older_latest_state.items() if st == "CHANGES_REQUESTED" and k not in positive_keys)
    if stale_cross:
        reasons.append(f"uncleared stale CHANGES_REQUESTED by other reviewer(s): {', '.join(stale_cross)}")
        return decide(
            eligible=False,
            high_impact=high_impact,
            action="HOLD_STALE_CROSS_CR",
            converged_by=all_positive,
            stale_cross=stale_cross,
        )

    # Gate 7: Stacked-PR safety (same-repo branch targeted by another open PR).
    head_owner = str((pr.get("headRepositoryOwner") or {}).get("login") or "")
    head_ref = str(pr.get("headRefName") or "")
    if head_owner.casefold() == repo_owner.casefold():
        if has_live_child_prs is True or head_ref in open_non_main_bases:
            reasons.append(f"stacked child PR targets branch `{head_ref}`")
            return decide(eligible=False, high_impact=high_impact, action="HOLD_STACKED", converged_by=all_positive)

    # Gate 8: Zero unresolved review threads.
    threads_conn = pr.get("reviewThreads") or {}
    if (threads_conn.get("pageInfo") or {}).get("hasNextPage") is not False:
        reasons.append("truncated reviewThreads list")
        return decide(eligible=False, high_impact=high_impact, action="SKIP", converged_by=all_positive)
    unresolved_count = sum(1 for t in threads_conn.get("nodes") or [] if not t.get("isResolved"))
    if unresolved_count > 0:
        reasons.append(f"{unresolved_count} unresolved review thread(s)")
        return decide(eligible=False, high_impact=high_impact, action="SKIP", converged_by=all_positive)

    # Gate 9: Order-independent, pagination-complete, single-valid-run required CI checks on HEAD.
    ci_ok, ci_reason, ci_created_at, ci_run_id = _evaluate_required_checks(
        pr,
        head_sha,
        required_checks=required_checks,
        all_check_contexts=all_check_contexts,
    )
    if not ci_ok:
        reasons.append(ci_reason)
        return decide(eligible=False, high_impact=high_impact, action="HOLD_CI", converged_by=all_positive)

    # Gate 10: Main-branch drift check since authoritative CI run started.
    drift_ok, drift_reason = _evaluate_main_drift(
        main_drift,
        high_impact=high_impact,
        candidate_paths=paths,
    )
    if not drift_ok:
        reasons.append(drift_reason)
        return decide(
            eligible=False,
            high_impact=high_impact,
            action="HOLD_MAIN_DRIFT",
            converged_by=all_positive,
            ci_created_at=ci_created_at,
            ci_run_id=ci_run_id,
        )

    # Gate 11: Mergeability.
    mergeable = str(pr.get("mergeable") or "UNKNOWN")
    merge_state = str(pr.get("mergeStateStatus") or "UNKNOWN")
    if mergeable == "CONFLICTING" or merge_state == "DIRTY":
        reasons.append(f"merge conflict ({mergeable}/{merge_state})")
        return decide(
            eligible=False,
            high_impact=high_impact,
            action="SKIP",
            converged_by=all_positive,
            ci_created_at=ci_created_at,
            ci_run_id=ci_run_id,
        )
    if mergeable == "UNKNOWN" or merge_state == "UNKNOWN":
        reasons.append(f"mergeability pending recalculation ({mergeable}/{merge_state})")
        return decide(
            eligible=True,
            high_impact=high_impact,
            action="MERGE",
            converged_by=all_positive,
            needs_refresh=True,
            ci_created_at=ci_created_at,
            ci_run_id=ci_run_id,
        )
    if mergeable != "MERGEABLE" or merge_state not in MERGEABLE_STATES:
        reasons.append(f"not cleanly mergeable ({mergeable}/{merge_state})")
        return decide(
            eligible=False,
            high_impact=high_impact,
            action="SKIP",
            converged_by=all_positive,
            ci_created_at=ci_created_at,
            ci_run_id=ci_run_id,
        )

    return decide(
        eligible=True,
        high_impact=high_impact,
        action="MERGE",
        converged_by=all_positive,
        ci_created_at=ci_created_at,
        ci_run_id=ci_run_id,
    )


def rank_candidates(decisions: Sequence[MergeDecision]) -> list[MergeDecision]:
    """Fast-track High-Impact converged PRs first, then oldest-updated FIFO."""
    eligible = [d for d in decisions if d.eligible]
    return sorted(eligible, key=lambda d: (0 if d.high_impact else 1, d.updated_at, d.number))


def _is_pre_screen_candidate(pr: dict[str, Any]) -> bool:
    """Fast Stage-1 pre-filter before fetching full commits/files/threads/checks."""
    if pr.get("state") != "OPEN" or pr.get("isDraft") or pr.get("baseRefName") != "main":
        return False
    author = str((pr.get("author") or {}).get("login") or "")
    head_sha = str(pr.get("headRefOid") or "")
    if not author or not rsi._AUDIT_HEAD_SHA.fullmatch(head_sha):
        return False
    labels_conn = pr.get("labels") or {}
    if (labels_conn.get("pageInfo") or {}).get("hasNextPage") is not False:
        return False
    labels = {str(item.get("name") or "") for item in labels_conn.get("nodes") or []}
    if labels & BLOCKING_LABELS:
        return False
    reviews_conn = pr.get("reviews") or {}
    trusted = _filter_trusted_reviews(reviews_conn.get("nodes") or [], frozenset({author.casefold()}))
    if (reviews_conn.get("pageInfo") or {}).get("hasPreviousPage") is True:
        return bool(trusted)
    for rev in trusted:
        if (rev.get("commit") or {}).get("oid") != head_sha:
            continue
        st = str(rev.get("state") or "")
        if st in {"COMMENTED", "APPROVED"}:
            verdict, _, _ = rsi._audit_details(str(rev.get("body") or ""), head_sha)
            if verdict == "CONVERGED" or st == "APPROVED":
                return True
    return False


def _gh_graphql(query: str, variables: dict[str, Any], *, retries: int = 3) -> dict[str, Any]:
    cmd = ["gh", "api", "graphql", "-f", f"query={query}"]
    for k, v in variables.items():
        if v is None:
            continue
        if isinstance(v, int):
            cmd += ["-F", f"{k}={v}"]
        else:
            cmd += ["-f", f"{k}={v}"]
    last_exc: Exception | None = None
    for attempt in range(retries):
        try:
            raw = subprocess.check_output(cmd, text=True, encoding="utf-8", stderr=subprocess.PIPE)
            payload = json.loads(raw)
            if payload.get("errors"):
                raise RuntimeError(f"GraphQL error: {payload['errors']}")
            return payload
        except (subprocess.CalledProcessError, json.JSONDecodeError, RuntimeError) as exc:
            last_exc = exc
            if attempt + 1 < retries:
                time.sleep(1.5 * (attempt + 1))
    assert last_exc is not None
    raise last_exc


def fetch_open_prs(repo: str, max_pages: int = 20) -> list[dict[str, Any]]:
    owner, name = repo.split("/", 1)
    prs: list[dict[str, Any]] = []
    cursor: str | None = None
    for _ in range(max_pages):
        data = _gh_graphql(LIST_OPEN_PRS_QUERY, {"owner": owner, "name": name, "cursor": cursor})
        conn = data["data"]["repository"]["pullRequests"]
        prs.extend(conn["nodes"])
        if not conn["pageInfo"]["hasNextPage"]:
            break
        cursor = conn["pageInfo"]["endCursor"]
    return prs


def fetch_single_pr(repo: str, number: int) -> dict[str, Any]:
    owner, name = repo.split("/", 1)
    data = _gh_graphql(SINGLE_PR_QUERY, {"owner": owner, "name": name, "number": number})
    pr = data["data"]["repository"]["pullRequest"]
    if not pr:
        raise ValueError(f"PR #{number} not found in {repo}")
    return pr


def fetch_all_pr_file_paths(repo: str, number: int) -> list[str]:
    raw = subprocess.check_output(
        ["gh", "api", "--paginate", f"repos/{repo}/pulls/{number}/files", "--jq", ".[].filename"],
        text=True,
        encoding="utf-8",
    )
    return [line.strip() for line in raw.splitlines() if line.strip()]


def fetch_all_pr_commits(repo: str, number: int) -> list[dict[str, Any]] | None:
    raw = subprocess.check_output(
        ["gh", "api", "--paginate", "--slurp", f"repos/{repo}/pulls/{number}/commits"],
        text=True,
        encoding="utf-8",
    )
    pages = json.loads(raw)
    commits: list[dict[str, Any]] = []
    for page in pages:
        if isinstance(page, list):
            commits.extend(page)
    # GitHub REST pulls/{number}/commits is hard-capped at 250 commits; fail closed at cap.
    if len(commits) >= 250:
        return None
    return commits


def fetch_all_head_check_contexts(repo: str, head_sha: str, max_pages: int = 10) -> list[dict[str, Any]] | None:
    """Paginate all statusCheckRollup contexts for a commit via GraphQL; None if truncated."""
    owner, name = repo.split("/", 1)
    contexts: list[dict[str, Any]] = []
    cursor: str | None = None
    for _ in range(max_pages):
        data = _gh_graphql(
            COMMIT_CHECK_CONTEXTS_QUERY,
            {"owner": owner, "name": name, "oid": head_sha, "cursor": cursor},
        )
        obj = data["data"]["repository"]["object"]
        if not obj or obj.get("oid") != head_sha:
            return None
        rollup = obj.get("statusCheckRollup") or {}
        conn = rollup.get("contexts") or {}
        contexts.extend(conn.get("nodes") or [])
        if not (conn.get("pageInfo") or {}).get("hasNextPage"):
            return contexts
        cursor = (conn.get("pageInfo") or {}).get("endCursor")
    return None


def fetch_stacked_child_prs(repo: str, base_ref: str) -> list[int]:
    """Live targeted check for open PRs targeting `base_ref` right before merge."""
    owner, name = repo.split("/", 1)
    data = _gh_graphql(
        CHECK_STACKED_CHILD_PRS_QUERY,
        {"owner": owner, "name": name, "baseRef": base_ref},
    )
    conn = data["data"]["repository"]["pullRequests"]
    nums = [int(n["number"]) for n in (conn.get("nodes") or []) if isinstance(n, dict) and n.get("number")]
    if int(conn.get("totalCount") or 0) > len(nums):
        nums.append(-1)
    return nums


def fetch_main_drift(repo: str, ci_created_at: str | None) -> dict[str, Any]:
    """Fetch commits & changed files landed on `main` since `ci_created_at` (fail-closed)."""
    ci_dt = _parse_iso(ci_created_at)
    if ci_dt is None:
        return {"complete": False, "reason": "missing CI workflowRun createdAt timestamp", "commits": [], "files": []}
    cutoff = ci_dt - timedelta(seconds=MAIN_DRIFT_SAFETY_WINDOW_SECONDS)

    owner, name = repo.split("/", 1)
    try:
        data = _gh_graphql(MAIN_HISTORY_QUERY, {"owner": owner, "name": name})
        target = (data["data"]["repository"].get("defaultBranchRef") or {}).get("target") or {}
        main_oid = str(target.get("oid") or "")
        history = target.get("history") or {}
        nodes = list(history.get("nodes") or [])
    except Exception as exc:
        return {"complete": False, "reason": f"failed to query main history: {exc}", "commits": [], "files": []}

    if not main_oid or not nodes:
        return {"complete": False, "reason": "empty main history response", "commits": [], "files": []}

    drift_commits: list[dict[str, Any]] = []
    reached_before_cutoff = False
    for node in nodes:
        dt = _parse_iso(node.get("committedDate"))
        if dt is None:
            return {"complete": False, "reason": "main commit missing committedDate", "commits": [], "files": []}
        if dt >= cutoff:
            drift_commits.append(node)
        else:
            reached_before_cutoff = True
            break

    if not drift_commits:
        return {"complete": True, "commits": [], "files": [], "main_oid": main_oid}

    if not reached_before_cutoff or len(drift_commits) > MAX_MAIN_DRIFT_COMMITS:
        return {
            "complete": False,
            "reason": f"main advanced by >{MAX_MAIN_DRIFT_COMMITS} commits since CI",
            "commits": drift_commits,
            "files": [],
            "main_oid": main_oid,
        }

    oldest = drift_commits[-1]
    parents = ((oldest.get("parents") or {}).get("nodes")) or []
    base_oid = str((parents[0] or {}).get("oid") or "") if parents else ""
    if not base_oid:
        return {"complete": False, "reason": "oldest main drift commit has no parent", "commits": drift_commits, "files": []}

    try:
        raw = subprocess.check_output(
            ["gh", "api", f"repos/{repo}/compare/{base_oid}...{main_oid}"],
            text=True,
            encoding="utf-8",
            stderr=subprocess.PIPE,
        )
        cmp_data = json.loads(raw)
    except Exception as exc:
        return {"complete": False, "reason": f"compare API failed for main drift: {exc}", "commits": drift_commits, "files": []}

    files_list = cmp_data.get("files")
    if not isinstance(files_list, list) or len(files_list) >= COMPARE_FILES_LIMIT:
        return {
            "complete": False,
            "reason": f"main drift compare file list missing or hit {COMPARE_FILES_LIMIT}-file cap",
            "commits": drift_commits,
            "files": [],
            "main_oid": main_oid,
        }

    file_set: set[str] = set()
    for item in files_list:
        if not isinstance(item, dict):
            continue
        if item.get("filename"):
            file_set.add(str(item["filename"]))
        if item.get("previous_filename"):
            file_set.add(str(item["previous_filename"]))

    return {
        "complete": True,
        "commits": [
            {"oid": str(c.get("oid") or ""), "committedDate": str(c.get("committedDate") or "")}
            for c in drift_commits
        ],
        "files": sorted(file_set),
        "main_oid": main_oid,
    }


def _hydrate_and_evaluate(
    repo: str,
    pr: dict[str, Any],
    *,
    open_non_main_bases: set[str] | frozenset[str],
    repo_owner: str,
    allow_high_impact: bool,
    live_child_check: bool = False,
    drift_cache: dict[str, dict[str, Any]] | None = None,
) -> MergeDecision:
    """Hydrate paginated files/commits/checks, live child PRs, and main drift, then evaluate."""
    number = int(pr.get("number") or 0)
    head_sha = str(pr.get("headRefOid") or "")

    files_conn = pr.get("files") or {}
    extra_paths = (
        fetch_all_pr_file_paths(repo, number)
        if (files_conn.get("pageInfo") or {}).get("hasNextPage")
        else None
    )

    commits_conn = pr.get("commits") or {}
    extra_commits = (
        fetch_all_pr_commits(repo, number)
        if (commits_conn.get("pageInfo") or {}).get("hasNextPage")
        else None
    )

    extra_checks: list[dict[str, Any]] | None = None
    head_nodes = (pr.get("headCommit") or {}).get("nodes") or []
    if head_nodes:
        rollup = (head_nodes[-1].get("commit") or {}).get("statusCheckRollup") or {}
        if ((rollup.get("contexts") or {}).get("pageInfo") or {}).get("hasNextPage"):
            extra_checks = fetch_all_head_check_contexts(repo, head_sha)

    has_live_child: bool | None = None
    if live_child_check:
        head_owner = str((pr.get("headRepositoryOwner") or {}).get("login") or "")
        head_ref = str(pr.get("headRefName") or "")
        if head_owner.casefold() == repo_owner.casefold() and head_ref:
            try:
                child_nums = fetch_stacked_child_prs(repo, head_ref)
                has_live_child = bool(child_nums)
            except Exception:
                # Fail closed if we cannot verify stacked child PRs live.
                has_live_child = True

    ci_ok, _, ci_created_at, _ = _evaluate_required_checks(
        pr,
        head_sha,
        all_check_contexts=extra_checks,
    )
    main_drift: dict[str, Any] | None = None
    if ci_ok and ci_created_at:
        if drift_cache is not None and ci_created_at in drift_cache:
            main_drift = drift_cache[ci_created_at]
        else:
            main_drift = fetch_main_drift(repo, ci_created_at)
            if drift_cache is not None:
                drift_cache[ci_created_at] = main_drift

    return evaluate_pr(
        pr,
        open_non_main_bases=open_non_main_bases,
        has_live_child_prs=has_live_child,
        repo_owner=repo_owner,
        allow_high_impact=allow_high_impact,
        all_file_paths=extra_paths,
        all_commits=extra_commits,
        all_check_contexts=extra_checks,
        main_drift=main_drift,
    )


def _refresh_fresh_decision(
    repo: str,
    number: int,
    *,
    open_non_main_bases: set[str] | frozenset[str],
    repo_owner: str,
    allow_high_impact: bool,
    attempts: int = 4,
    sleep_fn: Any = None,
) -> MergeDecision:
    """Re-fetch PR, live child PRs, and live main drift right before merge/retry."""
    decision: MergeDecision | None = None
    sleeper = sleep_fn or time.sleep
    for attempt in range(attempts):
        fresh_pr = fetch_single_pr(repo, number)
        decision = _hydrate_and_evaluate(
            repo,
            fresh_pr,
            open_non_main_bases=open_non_main_bases,
            repo_owner=repo_owner,
            allow_high_impact=allow_high_impact,
            live_child_check=True,
            drift_cache=None,  # Never reuse cached main drift right before a write.
        )
        if not (decision.eligible and decision.needs_mergeability_refresh):
            return decision
        if attempt + 1 < attempts:
            sleeper(1.5 + attempt)
    assert decision is not None
    return decision


def _is_transient_merge_error(msg: str) -> bool:
    low = msg.casefold()
    return any(tok in low for tok in TRANSIENT_MERGE_ERRORS)


def execute_squash_merge(repo: str, number: int, head_sha: str) -> tuple[bool, str]:
    proc = subprocess.run(
        [
            "gh",
            "pr",
            "merge",
            str(number),
            "-R",
            repo,
            "--squash",
            "--match-head-commit",
            head_sha,
        ],
        capture_output=True,
        text=True,
        encoding="utf-8",
    )
    msg = (proc.stdout + "\n" + proc.stderr).strip()
    return proc.returncode == 0, msg


def render_markdown_summary(
    *,
    repo: str,
    dry_run: bool,
    scanned: int,
    decisions: Sequence[MergeDecision],
    merged: Sequence[tuple[int, str]],
    failed: Sequence[tuple[int, str]],
) -> str:
    ranked = rank_candidates(decisions)
    held_ci = [d for d in decisions if d.action == "HOLD_CI"]
    held_drift = [d for d in decisions if d.action == "HOLD_MAIN_DRIFT"]
    held_audit = [d for d in decisions if d.action == "HOLD_NEEDS_AUDIT"]
    held_part = [d for d in decisions if d.action == "HOLD_PARTICIPANT_UNKNOWN"]
    held_cross = [d for d in decisions if d.action == "HOLD_STALE_CROSS_CR"]
    held_hi = [d for d in decisions if d.action == "HOLD_HIGH_IMPACT"]
    held_stack = [d for d in decisions if d.action == "HOLD_STACKED"]

    lines = [
        f"## Converged PR Auto-Merge Summary ({repo})",
        "",
        f"- Mode: **{'DRY-RUN' if dry_run else 'APPLY'}**",
        f"- Open PRs scanned: **{scanned}**",
        f"- Eligible converged PRs (fast-track first): **{len(ranked)}**",
        f"- Merged this run: **{len(merged)}** (failed/skipped on live re-check: {len(failed)})",
        (
            f"- Held — CI: {len(held_ci)} | main drift: {len(held_drift)} | "
            f"needs parsed audit: {len(held_audit)} | participant identity: {len(held_part)} | "
            f"cross-reviewer stale CR: {len(held_cross)} | high-impact: {len(held_hi)} | stacked: {len(held_stack)}"
        ),
        "",
    ]
    if merged:
        lines.append("### Merged PRs")
        for num, sha in merged:
            lines.append(f"- #{num} (`{sha[:10]}`)")
        lines.append("")
    if failed:
        lines.append("### Merge Failures / Re-check Holds")
        for num, err in failed:
            lines.append(f"- #{num}: {err[:220]}")
        lines.append("")
    if ranked and dry_run:
        lines.append("### Eligible Queue (Top 25)")
        for d in ranked[:25]:
            tag = "[FAST-TRACK HIGH-IMPACT]" if d.high_impact else "[STANDARD]"
            lines.append(
                f"- {tag} #{d.number} (`{d.head_sha[:8]}`) by `@{d.author}`, converged by {', '.join(d.converged_by)} — {d.title}"
            )
        lines.append("")
    for heading, bucket in (
        ("Held for High-Impact Maintainer Merge", held_hi),
        ("Held for Main-Branch Drift Re-Verification", held_drift),
        ("Held for Structured Independent Audit", held_audit),
        ("Held for Incomplete Participant Identity", held_part),
        ("Held for Cross-Reviewer Stale CR Verification", held_cross),
    ):
        if bucket:
            lines.append(f"### {heading}")
            for d in bucket[:20]:
                reason = "; ".join(d.reasons)
                lines.append(f"- #{d.number} (`{d.head_sha[:8]}`): {reason}")
            lines.append("")
    return "\n".join(lines)


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", default=DEFAULT_REPO, help=f"Target owner/repo (default: {DEFAULT_REPO})")
    parser.add_argument("--pr", type=int, default=None, help="Inspect or merge one specific PR number")
    parser.add_argument("--apply", action="store_true", help="Actually execute squash merges (default is read-only dry-run)")
    parser.add_argument("--max-merges", type=int, default=10, help="Maximum PRs to merge per run (default: 10)")
    parser.add_argument("--no-high-impact", action="store_true", help="Hold High-Impact PRs instead of auto-merging them")
    parser.add_argument("--json-out", type=Path, default=None, help="Optional JSON report path")
    parser.add_argument("--summary-md", type=Path, default=None, help="Optional Markdown summary path")
    parser.add_argument("--github-output", type=Path, default=None, help="Optional GITHUB_OUTPUT path to emit merged_count")
    args = parser.parse_args(argv)

    repo_owner = args.repo.split("/", 1)[0]
    all_open = fetch_open_prs(args.repo)
    open_non_main_bases = _collect_open_same_repo_bases(all_open, repo_owner)

    if args.pr is not None:
        candidate_nums = [args.pr]
        scanned_count = 1
    else:
        candidate_nums = [int(pr["number"]) for pr in all_open if _is_pre_screen_candidate(pr)]
        scanned_count = len(all_open)

    drift_cache: dict[str, dict[str, Any]] = {}
    decisions: list[MergeDecision] = []
    for num in candidate_nums:
        pr = fetch_single_pr(args.repo, num)
        decisions.append(
            _hydrate_and_evaluate(
                args.repo,
                pr,
                open_non_main_bases=open_non_main_bases,
                repo_owner=repo_owner,
                allow_high_impact=not args.no_high_impact,
                live_child_check=False,
                drift_cache=drift_cache,
            )
        )

    ranked = rank_candidates(decisions)
    merged: list[tuple[int, str]] = []
    failed: list[tuple[int, str]] = []

    if args.apply:
        for cand in ranked:
            if len(merged) >= args.max_merges:
                break
            fresh_dec = _refresh_fresh_decision(
                args.repo,
                cand.number,
                open_non_main_bases=open_non_main_bases,
                repo_owner=repo_owner,
                allow_high_impact=not args.no_high_impact,
            )
            if not fresh_dec.eligible or fresh_dec.needs_mergeability_refresh:
                failed.append((cand.number, f"skipped on live re-check ({fresh_dec.action}): {', '.join(fresh_dec.reasons)}"))
                continue
            ok, msg = execute_squash_merge(args.repo, fresh_dec.number, fresh_dec.head_sha)
            if not ok and _is_transient_merge_error(msg):
                time.sleep(2.0)
                fresh_dec = _refresh_fresh_decision(
                    args.repo,
                    cand.number,
                    open_non_main_bases=open_non_main_bases,
                    repo_owner=repo_owner,
                    allow_high_impact=not args.no_high_impact,
                )
                if fresh_dec.eligible and not fresh_dec.needs_mergeability_refresh:
                    ok, msg = execute_squash_merge(args.repo, fresh_dec.number, fresh_dec.head_sha)
                else:
                    ok = False
                    msg = f"aborted on retry re-check ({fresh_dec.action}): {', '.join(fresh_dec.reasons)}"
            if ok:
                merged.append((fresh_dec.number, fresh_dec.head_sha))
            else:
                failed.append((fresh_dec.number, msg))

    md = render_markdown_summary(
        repo=args.repo,
        dry_run=not args.apply,
        scanned=scanned_count,
        decisions=decisions,
        merged=merged,
        failed=failed,
    )
    print(md)
    if args.summary_md:
        args.summary_md.parent.mkdir(parents=True, exist_ok=True)
        args.summary_md.write_text(md + "\n", encoding="utf-8", newline="\n")
    if args.github_output:
        args.github_output.parent.mkdir(parents=True, exist_ok=True)
        with args.github_output.open("a", encoding="utf-8", newline="\n") as fh:
            fh.write(f"merged_count={len(merged)}\n")
    if args.json_out:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        payload = {
            "repo": args.repo,
            "dry_run": not args.apply,
            "scanned": scanned_count,
            "prescreened": len(candidate_nums),
            "merged": [{"number": n, "head_sha": s} for n, s in merged],
            "failed": [{"number": n, "error": e} for n, e in failed],
            "eligible": [dataclasses.asdict(d) for d in ranked],
            "held": [dataclasses.asdict(d) for d in decisions if d.action.startswith("HOLD_")],
        }
        args.json_out.write_text(json.dumps(payload, ensure_ascii=False, indent=2) + "\n", encoding="utf-8", newline="\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
