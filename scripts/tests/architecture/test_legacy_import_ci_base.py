"""Actual local Git object/strategy checks; never contact the public network."""
import json
import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from legacy_import_baseline import (MAIN, PIN, ENV, context_for_run, prepare_ci,
                                    set_context, trusted_context, verify_context)
from verification.verify_all import dispatched_comparison_ref
from generated_hotspots import collect_topic_git_paths, check_generated_hotspot_isolation

OFFICIAL = "https://github.com/lean-cn-law/lean-cn-law.git"

class ProtectedBase(unittest.TestCase):
    def git(self, root, *args):
        return subprocess.check_output(["git", "-C", str(root), *args],
                                       text=True, stderr=subprocess.PIPE).strip()

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.path = Path(self.tmp.name)
        self.origin = self.path / "origin"
        self.origin.mkdir()
        self.git(self.origin, "init", "-q", "-b", "main")
        self.git(self.origin, "config", "user.name", "Fixture")
        self.git(self.origin, "config", "user.email", "fixture@example.invalid")
        self.git(self.origin, "commit", "--allow-empty", "-qm", "protected main")
        self.base = self.git(self.origin, "rev-parse", "HEAD")
        self.git(self.origin, "checkout", "-qb", "draft")
        for i in range(7):
            self.git(self.origin, "commit", "--allow-empty", "-qm", f"draft {i}")
        self.draft = self.git(self.origin, "rev-parse", "HEAD")
        self.git(self.origin, "checkout", "-qb", "merge", "main")
        self.git(self.origin, "merge", "--no-ff", "-qm", "synthetic PR merge", "draft")
        self.merge = self.git(self.origin, "rev-parse", "HEAD")
        self.git(self.origin, "checkout", "-q", "main")

    def clone(self, branch):
        dest = self.path / branch
        self.git(self.path, "clone", "-q", "--depth", "2", "-b", branch, self.origin.as_uri(), str(dest))
        self.git(dest, "remote", "set-url", "origin", OFFICIAL)
        # This test substitutes a local transport, never opens a network
        # connection. The stored origin URL is still checked by the resolver.
        self.git(dest, "config", f"url.{self.origin.as_uri()}.insteadOf", OFFICIAL)
        return dest

    def env(self, branch, head, event):
        return dict(GITHUB_ACTIONS="true", GITHUB_REPOSITORY="lean-cn-law/lean-cn-law",
                    GITHUB_REF=f"refs/heads/{branch}", GITHUB_SHA=head, GITHUB_EVENT_NAME=event,
                    GITHUB_WORKSPACE=str(self.path / branch),
                    CNLAW_EVENT_BASE_SHA=self.base, CNLAW_EVENT_BASE_REPO="lean-cn-law/lean-cn-law",
                    CNLAW_EVENT_BASE_REF="main")

    def test_both_workflow_lanes_prepare_pin_before_workers(self):
        workflow = (Path(__file__).resolve().parents[3] / ".github/workflows/ci.yml").read_text(encoding="utf8")
        # The ordinary gates and every exact-SHA National qualification job
        # independently establish the protected base in their own checkout.
        jobs = dict(re.findall(r"^  ([\w-]+):\n(.*?)(?=^  [\w-]+:\n|\Z)",
                               workflow.split("\njobs:\n", 1)[1], re.M | re.S))
        ordinary = {"verify": "run_ci_workers.py core ",
                    "verify-national": "run_ci_workers.py national "}
        experimental = {f"national_trial_{name}": f"national_trial.py {command} "
                        for name, command in (("seed", "seed"), ("primary", "primary"),
                                              ("normverify", "primary"),
                                              ("workers", "worker"), ("aggregate", "aggregate"))}
        experimental.update({f"core_trial_{name}": f"national_trial.py {command} "
                             for name, command in (("seed", "seed"), ("primary", "primary"),
                                                   ("workers", "worker"), ("aggregate", "aggregate"))})
        experimental["history_qualification"] = "history_qualification.py"
        prepare = "scripts/legacy_import_baseline.py --prepare-ci"
        self.assertEqual({name for name, body in jobs.items() if prepare in body},
                         ordinary.keys() | experimental.keys())
        for name, command in (ordinary | experimental).items():
            with self.subTest(job=name):
                body = jobs[name]
                self.assertEqual(body.count(prepare), 1)
                self.assertLess(body.index(prepare), body.index(command))
                if name in ordinary:
                    for field in ("sha", "repo.full_name", "ref"):
                        self.assertIn(f"github.event.pull_request.base.{field}", body)
                    self.assertLess(body.index("github.event.pull_request.base.sha"),
                                    body.index(prepare))
                else:
                    self.assertIn("github.event_name == 'workflow_dispatch'", body)
                    self.assertIn("inputs.history_audit_sha" if name == "history_qualification" else
                                  "inputs.core_matrix_ab_sha" if name.startswith("core_trial_") else
                                  "inputs.national_matrix_ab_sha", body)
                    self.assertLess(body.index('test "$(git rev-parse HEAD)" = "$GITHUB_SHA"'),
                                    body.index(prepare))

    def test_pr_exact_event_base(self):
        repo = self.clone("merge")
        env = self.env("merge", self.merge, "pull_request")
        result = prepare_ci(repo, env)
        self.assertEqual(result["base"], self.base)
        self.assertEqual(result["trustedRef"], MAIN)
        self.assertEqual(self.git(repo, "rev-parse", MAIN), self.base)
        self.assertIsNone(context_for_run(repo, env))
        env[PIN] = self.base
        self.assertEqual(context_for_run(repo, env), result)
        self.assertIsNone(context_for_run(repo, {**env, "GITHUB_WORKSPACE": str(self.origin)}))
        self.assertIsNone(verify_context(result, {**env, "GITHUB_WORKSPACE": str(self.origin)}))
        self.assertEqual(verify_context(result, env), result)
        self.assertIsNone(verify_context({**result, "base": self.merge}, env))
        self.assertIsNone(verify_context({**result, "candidate": self.base}, env))
        self.assertEqual(json.loads(set_context({**env, ENV:"stale"}, repo)[ENV]), result)
        env[PIN] = self.draft
        self.assertIsNone(context_for_run(repo, env))
        self.assertNotIn(ENV, set_context({**env, ENV:"stale"}, repo))

    def test_manual_deepen_proves_actual_protected_tip(self):
        repo = self.clone("draft")
        env = self.env("draft", self.draft, "workflow_dispatch")
        # PR metadata from arbitrary inputs is irrelevant in manual dispatch.
        env["CNLAW_EVENT_BASE_SHA"] = self.draft
        self.assertEqual(self.git(repo, "rev-parse", "--is-shallow-repository"), "true")
        result = prepare_ci(repo, env)
        self.assertEqual(result["base"], self.base)
        self.assertEqual(self.git(repo, "merge-base", MAIN, self.draft), self.base)

    def test_manual_topic_base_follows_actual_second_parent_and_rejects_topic_hotspots(self):
        # Official main independently changes a generated hotspot. Draft merges
        # main second, exactly as a manual draft workflow would be dispatched.
        (self.origin / "CnLaw.lean").write_text("-- official generated content\n", encoding="utf8")
        self.git(self.origin, "add", "CnLaw.lean")
        self.git(self.origin, "commit", "-qm", "official generated content")
        official = self.git(self.origin, "rev-parse", "HEAD")
        self.git(self.origin, "checkout", "-q", "draft")
        self.git(self.origin, "merge", "--no-ff", "-qm", "merge official main", "main")
        merged = self.git(self.origin, "rev-parse", "HEAD")
        repo = self.clone("draft")
        env = self.env("draft", merged, "workflow_dispatch")
        result = prepare_ci(repo, env)
        self.assertEqual(result["base"], official)
        env[PIN] = official
        self.assertEqual(self.git(repo, "rev-parse", "HEAD^1"), self.draft)
        self.assertEqual(dispatched_comparison_ref(repo, env), official)
        old_paths = collect_topic_git_paths(repo, self.draft)["all"]
        self.assertIn("CnLaw.lean", old_paths)
        self.assertTrue(check_generated_hotspot_isolation(repo, self.draft, old_paths))
        paths = collect_topic_git_paths(repo, official)["all"]
        self.assertNotIn("CnLaw.lean", paths)
        self.assertEqual(check_generated_hotspot_isolation(repo, official, paths), [])
        # A genuine topic change must still be rejected, including on a merge.
        (repo / "CnLaw.lean").write_text("-- topic tampering\n", encoding="utf8")
        paths = collect_topic_git_paths(repo, official)["all"]
        self.assertTrue(check_generated_hotspot_isolation(repo, official, paths))
        for changes in ({PIN: self.draft}, {PIN: self.base}, {PIN: ""},
                        {"GITHUB_SHA": ""}, {"GITHUB_SHA": self.draft},
                        {"GITHUB_WORKSPACE": str(self.origin)},
                        {"GITHUB_REPOSITORY": "fork/repo"}):
            with self.assertRaises(ValueError):
                dispatched_comparison_ref(repo, {**env, **changes})

    def test_manual_ahead_main_uses_only_complete_unique_merge_base(self):
        self.git(self.origin, "commit", "--allow-empty", "-qm", "main moved")
        tip = self.git(self.origin, "rev-parse", "HEAD")
        repo = self.clone("draft")
        env = self.env("draft", self.draft, "workflow_dispatch")
        result = prepare_ci(repo, env)
        self.assertEqual(result["base"], self.base)
        self.assertEqual(self.git(repo, "rev-parse", MAIN), tip)
        self.assertEqual(self.git(repo, "rev-parse", "--is-shallow-repository"), "false")
        env[PIN] = self.base
        self.assertEqual(context_for_run(repo, env), result)
        self.assertIsNone(context_for_run(repo, {**env, PIN:tip}))
        self.assertIsNone(context_for_run(repo, {**env, PIN:self.draft}))
        self.assertIsNone(context_for_run(repo, {**env, "GITHUB_EVENT_NAME":"pull_request"}))
        self.assertIsNone(verify_context({**result, "base":tip}, env))
        for ref in ("refs/heads/main", "refs/heads/bot/sync-status", "refs/tags/foo"):
            self.assertIsNone(prepare_ci(repo, {**env, "GITHUB_REF":ref}))

    def test_manual_non_tip_incomplete_graph_and_missing_ref_rejected(self):
        self.git(self.origin, "commit", "--allow-empty", "-qm", "main moved")
        repo = self.clone("draft")
        env = {**self.env("draft", self.draft, "workflow_dispatch"), PIN:self.base}
        self.git(repo, "fetch", "-q", "--depth=2", "origin", f"+refs/heads/main:{MAIN}")
        # Even a caller-pinned base cannot make an incomplete, non-tip
        # common ancestor authoritative.
        self.assertIsNone(context_for_run(repo, env))
        with self.assertRaises(ValueError):
            dispatched_comparison_ref(repo, env)
        self.git(repo, "update-ref", "-d", MAIN)
        self.assertIsNone(context_for_run(repo, env))

    def test_manual_criss_cross_merge_bases_rejected(self):
        # Two independent commits and two distinct merges of both parents.
        # Both independent commits are maximal common ancestors.
        tree = self.git(self.origin, "rev-parse", self.base + "^{tree}")
        a = self.git(self.origin, "commit-tree", tree, "-p", self.base, "-m", "left")
        b = self.git(self.origin, "commit-tree", tree, "-p", self.base, "-m", "right")
        left = self.git(self.origin, "commit-tree", tree, "-p", a, "-p", b, "-m", "left merge")
        right = self.git(self.origin, "commit-tree", tree, "-p", b, "-p", a, "-m", "right merge")
        self.git(self.origin, "update-ref", "refs/heads/main", left)
        self.git(self.origin, "update-ref", "refs/heads/draft", right)
        repo = self.clone("draft")
        env = self.env("draft", right, "workflow_dispatch")
        self.assertIsNone(prepare_ci(repo, env))
        self.assertEqual(set(self.git(repo, "merge-base", "--all", MAIN, right).splitlines()), {a,b})
        for value in (a,b,self.base):
            self.assertIsNone(context_for_run(repo, {**env,PIN:value}))
            with self.assertRaises(ValueError):
                dispatched_comparison_ref(repo, {**env,PIN:value})

    def test_pr_bad_event_or_unofficial_source_rejected(self):
        repo = self.clone("merge")
        env = self.env("merge", self.merge, "pull_request")
        self.assertIsNone(prepare_ci(repo, {**env,"CNLAW_EVENT_BASE_SHA":self.merge}))
        self.assertIsNone(prepare_ci(repo, {**env,"CNLAW_EVENT_BASE_SHA":self.draft}))
        self.assertIsNone(prepare_ci(repo, {**env,"CNLAW_EVENT_BASE_REPO":"fork/repo"}))
        self.assertIsNone(prepare_ci(repo, {**env,"GITHUB_SHA":self.base}))
        self.assertIsNone(prepare_ci(repo, {**env,"GITHUB_WORKSPACE":str(self.origin)}))
        self.git(repo, "remote", "set-url", "origin", "https://example.invalid/fork.git")
        self.assertIsNone(prepare_ci(repo, env))
        self.assertIsNone(trusted_context(repo))

if __name__ == "__main__":
    unittest.main()
