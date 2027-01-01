"""Offline regression for the reviewed workflow layout, not a YAML security scanner."""

from pathlib import Path
import re
import unittest


WORKFLOWS = Path(__file__).resolve().parents[2] / ".github" / "workflows"


def split_jobs(text):
    """Keep checks local to each job. Fail on layout changes instead of skipping a job."""
    header, jobs = text.split("\njobs:\n")
    parts = re.split(r"^  ([\w-]+): *$", jobs, flags=re.MULTILINE)
    names = parts[1::2]
    if len(set(names)) != len(names):
        raise ValueError("duplicate job")
    return header, dict(zip(names, parts[2::2]))


def workflow_permissions(header):
    """Blank lines and comments do not terminate a workflow permission block."""
    compact = "\n".join(line for line in header.splitlines()
                        if line.strip() and not line.lstrip().startswith("#"))
    return re.findall(r"^permissions:.*(?:\n[ \t].*)*", compact, re.M)


class ForkIsolationTests(unittest.TestCase):
    ci = (WORKFLOWS / "ci.yml").read_text(encoding="utf-8")
    triage = (WORKFLOWS / "triage-and-label.yml").read_text(encoding="utf-8")

    governance_path = WORKFLOWS / "pr-governance.yml"
    governance = governance_path.read_text(encoding="utf-8") if governance_path.exists() else None

    def test_independent_history_advisory_is_exact_manual_read_only_runner(self):
        advisory = (WORKFLOWS / "semantics-inventory.yml").read_text(encoding="utf8")
        header, jobs = split_jobs(advisory)
        self.assertEqual(set(jobs), {"inventory", "history_qualification", "semantic_qualification", "resident_smoke"})
        self.assertIn('cron: "23 19 * * *"', header)
        self.assertIn("history_audit_sha:", header)
        self.assertRegex(header, r"history_resident:\n(?:        .+\n){2}        default: false\n        type: boolean")
        self.assertRegex(header, r"history_full_ab:\n(?:        .+\n){2}        default: false\n        type: boolean")
        self.assertRegex(header, r"history_shared_seal:\n(?:        .+\n){2}        default: false\n        type: boolean")
        self.assertRegex(header, r"history_profile:\n(?:        .+\n){2}        default: false\n        type: boolean")
        self.assertRegex(header, r"history_native_command_profile:\n(?:        .+\n){2}        default: false\n        type: boolean")
        self.assertEqual(workflow_permissions(header), ["permissions:\n  contents: read"])
        self.assertNotRegex(header, r"(?m)^  (pull_request|pull_request_target|push):")
        concurrency = header.split("\nconcurrency:\n", 1)[1].strip()
        self.assertEqual(" ".join(concurrency.split()),
            "group: >- ${{ github.event_name == 'workflow_dispatch' && "
            "github.repository == 'lean-cn-law/lean-cn-law' && "
            "(inputs.history_audit_sha != '' || inputs.semantic_audit_sha != '' || inputs.resident_smoke_sha != '') && "
            "(inputs.history_audit_sha == '' || inputs.history_audit_sha == github.sha) && "
            "(inputs.semantic_audit_sha == '' || inputs.semantic_audit_sha == github.sha) && "
            "(inputs.resident_smoke_sha == '' || inputs.resident_smoke_sha == github.sha) && "
            "format('semantics-inventory-reviewed-{0}', github.run_id) || 'semantics-inventory' }} "
            "cancel-in-progress: false")
        self.assertIn("resident_smoke_sha:", header)
        self.assertNotRegex(jobs["inventory"], r"(?m)^    needs:")
        # Only sole exact official smoke/profile modes run independently;
        # schedules and ordinary manual/history/semantic requests retain inventory.
        condition = jobs["inventory"].split("    if: >-", 1)[1].split("    runs-on:", 1)[0]
        self.assertEqual(" ".join(condition.split()),
            "${{ !(github.event_name == 'workflow_dispatch' && "
            "github.repository == 'lean-cn-law/lean-cn-law' && "
            "((inputs.resident_smoke_sha != '' && inputs.resident_smoke_sha == github.sha && "
            "inputs.history_audit_sha == '' && inputs.semantic_audit_sha == '') || "
            "(inputs.history_profile && inputs.history_resident && "
            "!inputs.history_full_ab && !inputs.history_shared_seal && "
            "inputs.history_audit_sha != '' && inputs.history_audit_sha == github.sha && "
            "inputs.resident_smoke_sha == '' && inputs.semantic_audit_sha == ''))) }}")
        self.assertIn("scripts/check_semantics_conformance.py --inventory", jobs["inventory"])
        actual = jobs["history_qualification"].strip()
        expected = split_jobs(self.ci)[1]["history_qualification"].strip()
        expected = expected.replace("Native constitution history qualification",
                                    "Independent native constitution history qualification")
        expected = expected.replace("github.event_name == 'workflow_dispatch' &&",
                                    "github.event_name == 'workflow_dispatch' && github.repository == 'lean-cn-law/lean-cn-law' &&", 1)
        self.assertEqual(actual, expected.replace("    steps:",
            "      CNLAW_HISTORY_FULL_AB: ${{ inputs.history_full_ab }}\n"
             "      CNLAW_HISTORY_SHARED_SEAL: ${{ inputs.history_shared_seal }}\n"
            "      CNLAW_HISTORY_PROFILE: ${{ inputs.history_profile }}\n"
            "      CNLAW_HISTORY_NATIVE_COMMAND_PROFILE: ${{ inputs.history_native_command_profile }}\n    steps:", 1))
        self.assertNotRegex(actual, r"(?i)\bsecrets\b|github\s*(?:\.\s*token|\[)|pull_request_target")
        self.assertNotIn("continue-on-error", actual)
        self.assertNotRegex(actual, r"(?m)^    (needs|environment):")
        self.assertIn("semantic_audit_sha:", header)
        self.assertIn("semantic_audit_tags:", header)
        self.assertIn("semantic_audit_sources:", header)
        self.assertIn("semantic_audit_ordinary:", header)
        self.assertIn("semantic_audit_external:", header)
        semantic = jobs["semantic_qualification"].strip()
        # Same strict gate/setup, with tag input confined to an environment value.
        expected_semantic = actual.replace(
            "Independent native constitution history qualification",
            "Independent registered Lean audit qualification").replace(
            "inputs.history_audit_sha", "inputs.semantic_audit_sha").replace(
            "APPROVED_HISTORY_SHA", "APPROVED_SEMANTIC_SHA").replace(
            "      CNLAW_HISTORY_RESIDENT: ${{ inputs.history_resident }}\n", "").replace(
            "      CNLAW_HISTORY_FULL_AB: ${{ inputs.history_full_ab }}\n", "").replace(
            "      CNLAW_HISTORY_SHARED_SEAL: ${{ inputs.history_shared_seal }}\n", "").replace(
            "      CNLAW_HISTORY_PROFILE: ${{ inputs.history_profile }}\n", "").replace(
            "      CNLAW_HISTORY_NATIVE_COMMAND_PROFILE: ${{ inputs.history_native_command_profile }}\n", "").replace(
            "    steps:", "      REGISTERED_SEMANTIC_TAGS: ${{ inputs.semantic_audit_tags }}\n"
            "      REGISTERED_SEMANTIC_SOURCES: ${{ inputs.semantic_audit_sources }}\n"
            "      REGISTERED_SEMANTIC_ORDINARY: ${{ inputs.semantic_audit_ordinary }}\n"
            "      REGISTERED_SEMANTIC_EXTERNAL: ${{ inputs.semantic_audit_external }}\n"
            "      LEAN_NUM_THREADS: 2\n    steps:").replace(
            "Build actual history dependency scope and run unchanged corpus audit",
            "Run original selected registered Lean audits").replace(
            "scripts/verification/history_qualification.py",
            "scripts/verification/registered_qualification.py")
        self.assertEqual(semantic, expected_semantic)

        smoke = jobs["resident_smoke"]
        self.assertEqual(re.findall(r"(?m)^    if: (.+)$", smoke), [
            "github.event_name == 'workflow_dispatch' && github.repository == 'lean-cn-law/lean-cn-law' && inputs.resident_smoke_sha != ''"])
        self.assertIn("APPROVED_STATIC_HEADER_SHA: ${{ inputs.resident_smoke_sha }}", smoke)
        self.assertIn("HISTORY_REQUEST: ${{ inputs.history_audit_sha }}", smoke)
        self.assertIn("SEMANTIC_REQUEST: ${{ inputs.semantic_audit_sha }}", smoke)
        self.assertIn('test -z "$HISTORY_REQUEST"', smoke)
        self.assertIn('test -z "$SEMANTIC_REQUEST"', smoke)
        self.assertIn('test "$APPROVED_STATIC_HEADER_SHA" = "$GITHUB_SHA"', smoke)
        self.assertIn('test "$(git rev-parse HEAD)" = "$GITHUB_SHA"', smoke)
        self.assertRegex(smoke, r"uses: actions/checkout@\S+\n        with:\n          persist-credentials: false\n          fetch-depth: 2\n          ref: \$\{\{ github.sha \}\}")
        self.assertEqual(re.findall(r"(?m)^    permissions:.*(?:\n      .*)*", smoke), ["    permissions:\n      contents: read"])
        self.assertNotRegex(smoke, r"(?i)\bsecrets\b|github\s*(?:\.\s*token|\[)|pull_request_target")
        self.assertNotRegex(smoke, r"(?m)^    (needs|environment|continue-on-error):")
        self.assertLess(smoke.index('test "$(git rev-parse HEAD)" = "$GITHUB_SHA"'), smoke.index("scripts/legacy_import_baseline.py --prepare-ci"))
        self.assertLess(smoke.index("scripts/legacy_import_baseline.py --prepare-ci"), smoke.index("scripts/verification/static_header/resident_smoke.py"))


    def check_ci(self, text):
        header, jobs = split_jobs(text)
        self.assertIn("\n  pull_request:\n", header)
        self.assertNotIn("pull_request_target", header)
        self.assertEqual(workflow_permissions(header),
                         ["permissions:\n  contents: read"])
        partition_jobs = {"partition_producer", "partition_left", "partition_right"}
        national_jobs = {"national_trial_seed", "national_trial_primary", "national_trial_workers",
                         "national_trial_aggregate", "national_trial_normverify"}
        core_jobs = {"core_trial_seed", "core_trial_primary", "core_trial_workers", "core_trial_aggregate"}
        self.assertEqual(set(jobs), {"verify", "verify-national", "report-sync-results", "history_qualification"} | partition_jobs | national_jobs | core_jobs)
        history = jobs["history_qualification"]
        self.assertEqual(re.findall(r"(?m)^    if: (.+)$", history),
                         ["github.event_name == 'workflow_dispatch' && inputs.history_audit_sha != ''"])
        self.assertEqual(re.findall(r"(?m)^    permissions:.*(?:\n      .*)*", history),
                         ["    permissions:\n      contents: read"])
        self.assertNotRegex(history, r"(?m)^    (needs|environment):")
        self.assertIn("APPROVED_HISTORY_SHA: ${{ inputs.history_audit_sha }}", history)
        self.assertIn("CNLAW_HISTORY_RESIDENT: ${{ inputs.history_resident }}", history)
        self.assertIn('test "$GITHUB_REPOSITORY" = lean-cn-law/lean-cn-law', history)
        self.assertIn('test "$APPROVED_HISTORY_SHA" = "$GITHUB_SHA"', history)
        self.assertIn('test "$(git rev-parse HEAD)" = "$GITHUB_SHA"', history)
        self.assertEqual(history.count("actions/checkout@"), 1)
        self.assertRegex(history, r"uses: actions/checkout@\S+\n        with:\n          persist-credentials: false\n          fetch-depth: 2\n          ref: \$\{\{ github.sha \}\}")
        self.assertEqual(history.count("persist-credentials:"), 1)
        self.assertNotIn("continue-on-error", history)
        self.assertNotRegex(history, r"(?i)\bsecrets\b|github\s*(?:\.\s*token|\[)|pull_request_target")
        prepare = "scripts/legacy_import_baseline.py --prepare-ci"
        self.assertEqual(history.count(prepare), 1)
        self.assertLess(history.index('test "$(git rev-parse HEAD)" = "$GITHUB_SHA"'), history.index(prepare))
        self.assertLess(history.index(prepare), history.index("scripts/verification/history_qualification.py"))
        for name in sorted(national_jobs | core_jobs):
            body = jobs[name]
            lane = "core" if name in core_jobs else "national"
            gate = f"github.event_name == 'workflow_dispatch' && inputs.{lane}_matrix_ab_sha != ''"
            if name.endswith("_aggregate"):
                gate = "always() && " + gate
            if name == "core_trial_primary":
                gate += " && inputs.partition_ab_sha == inputs.core_matrix_ab_sha"
            if name == "national_trial_normverify":
                gate = "always() && !cancelled() && " + gate + " && needs.national_trial_seed.result == 'success'"
            self.assertEqual(re.findall(r"(?m)^    if: (.+)$", body), [gate])
            self.assertIn("\n    permissions:\n      contents: read\n      actions: read\n", body)
            self.assertIn('test "$APPROVED_PARTITION_SHA" = "$GITHUB_SHA"', body)
            self.assertIn('test "$GITHUB_REPOSITORY" = lean-cn-law/lean-cn-law', body)
            self.assertIn('test "$(git rev-parse HEAD)" = "$GITHUB_SHA"', body)
            self.assertIn("persist-credentials: false", body)
            self.assertEqual(body.count("actions/checkout@"), 1)
            self.assertIn("ref: ${{ github.sha }}", body)
            self.assertIn("scripts/search-requirements.txt", body)
            self.assertNotIn("continue-on-error", body)
            self.assertNotIn("actions/cache", body)
            # All tokens confined to immutable read/download or aggregate receipts.
            for step in body.split("\n      - name: ")[1:]:
                if "github.token" in step:
                    self.assertTrue(step.startswith("Download exact same-run ") or
                                    step.startswith("Verify official exact disjoint test receipts"))
            sanitized = body.replace("          GH_TOKEN: ${{ github.token }}\n", "")
            self.assertNotRegex(sanitized, r"(?i)\bsecrets\b|pull_request_target|github\s*(?:\.\s*token|\[)")
        for job in core_jobs:
            self.assertIn("--lane core", jobs[job])
            self.assertIn("APPROVED_PARTITION_SHA: ${{ inputs.core_matrix_ab_sha }}", jobs[job])
            self.assertNotIn("national-trial-", jobs[job])
        core = jobs["core_trial_primary"]
        self.assertIn("needs: [core_trial_seed, partition_producer, partition_left, partition_right]", core)
        self.assertIn("--primary-stage core --lane core --partition", core)
        self.assertNotIn("core-trial-seed-", core)
        self.assertNotIn("--optional-core-seed", core)
        for owner in ("producer", "left", "right"):
            self.assertIn(f"needs.partition_{owner}.outputs.artifact_id", core)
            self.assertIn(f"needs.partition_{owner}.outputs.artifact_digest", core)
            self.assertIn(f'"partition-{owner}-$GITHUB_RUN_ATTEMPT"', core)
        for owner in ("left", "right"):
            self.assertIn(f"needs.partition_{owner}.outputs.replacement_id", core)
            self.assertIn(f"needs.partition_{owner}.outputs.replacement_digest", core)
            self.assertIn(f'"partition-{owner}-common-$GITHUB_RUN_ATTEMPT"', core)
            self.assertIn(f"--{owner}-common", core)
        # Both consumers must use the identical original same-run immutable
        # download body; only the ordinary job's optional fallback policy differs.
        ordinary_download = next(step for step in jobs["verify"].split("\n      - name: ")
                                 if step.startswith("Download exact same-run partition artifacts (optional build acceleration)\n"))
        primary_download = next(step for step in core.split("\n      - name: ")
                                if step.startswith("Download exact same-run partition artifacts\n"))
        self.assertEqual(primary_download.split("        env:\n",1)[1].strip(),
                         ordinary_download.split("        env:\n",1)[1].strip())
        primary_step = next(step for step in core.split("\n      - name: ")
                            if step.startswith("Actual unchanged ordinary Core primary proof and gates\n"))
        ordinary_step = next(step for step in jobs["verify"].split("\n      - name: ")
                             if step.startswith("Stock Lake verify and seed complete partition artifacts\n"))
        parent_start = "          parents=()\n"
        self.assertEqual(primary_step.split(parent_start,1)[1].split("          python3 ",1)[0],
                         ordinary_step.split(parent_start,1)[1].split("          python3 ",1)[0])
        self.assertIn('"$RUNNER_TEMP/partition-right.zip" "${parents[@]}"', primary_step)
        # The workers still depend only on their small regression seed.
        self.assertIn("needs: [core_trial_seed]", jobs["core_trial_workers"])
        self.assertNotIn("partition_left", jobs["core_trial_workers"])
        aggregate = jobs["core_trial_aggregate"]
        self.assertIn("needs: [core_trial_seed, core_trial_primary, core_trial_workers]", aggregate)
        for key in ("SEED_RESULT", "PRIMARY_RESULT", "WORKER_RESULT"):
            self.assertIn(f'test "${key}" = success', aggregate)
        self.assertIn("fromJSON(needs.core_trial_seed.outputs.matrix)", jobs["core_trial_workers"])
        self.assertIn("CORE_PACKET", jobs["core_trial_workers"])
        # The original required jobs do not depend on or opt into this trial.
        for gate in ("verify", "verify-national"):
            self.assertNotRegex(jobs[gate].replace(
                "          CORE_RESIDENT_CONFLICT: ${{ inputs.partition_ab_sha != '' || inputs.core_matrix_ab_sha != '' || inputs.national_matrix_ab_sha != '' || inputs.history_audit_sha != '' }}\n", ""), r"core_trial_|core_matrix_ab_sha")
        worker = jobs["national_trial_workers"]
        self.assertIn("fail-fast: false", worker)
        self.assertIn("fromJSON(needs.national_trial_seed.outputs.matrix)", worker)
        aggregate = jobs["national_trial_aggregate"]
        self.assertIn("needs: [national_trial_seed, national_trial_primary, national_trial_normverify, national_trial_workers]", aggregate)
        for variable in ("SEED_RESULT", "PRIMARY_RESULT", "NORMVERIFY_RESULT", "WORKER_RESULT"):
            self.assertIn(f'test "${variable}" = success', aggregate)
        primary = jobs["national_trial_primary"]
        norm = jobs["national_trial_normverify"]
        self.assertIn("needs: [national_trial_seed]", primary)
        self.assertNotIn("partition_left", primary)
        self.assertIn("--primary-stage national", primary)
        # Standalone NormVerify must not wait for or install unrelated full
        # law partitions; the same exact independently validated seed runner
        # invokes the real proof/axiom stage. Aggregate still requires success.
        self.assertIn("needs: [national_trial_seed]", norm)
        self.assertNotRegex(norm, r"needs\.partition_(producer|left|right)")
        self.assertNotIn("--partition", norm)
        self.assertIn("needs.national_trial_seed.outputs.plan_id", norm)
        self.assertIn("needs.national_trial_seed.outputs.plan_digest", norm)
        self.assertIn("needs.national_trial_seed.outputs.seed_id", norm)
        self.assertIn("needs.national_trial_seed.outputs.seed_digest", norm)
        self.assertIn('"national-trial-plan-$GITHUB_RUN_ATTEMPT"', norm)
        self.assertIn('"national-trial-seed-$GITHUB_RUN_ATTEMPT"', norm)
        self.assertIn('run: python3 scripts/verification/national_trial.py primary "$RUNNER_TEMP/national-plan.zip" "$RUNNER_TEMP/national-seed.zip" --primary-stage norm-verify', norm)
        # The optional experiment is manually dispatched on an exact reviewed SHA,
        # not runnable on a fork PR. All three jobs have read-only permissions.
        manual = "if: github.event_name == 'workflow_dispatch' && inputs.partition_ab_sha != ''"
        token = "          GH_TOKEN: ${{ github.token }}\n"
        for name in sorted(partition_jobs):
            job = jobs[name]
            self.assertEqual(re.findall(r"(?m)^    if: (.+)$", job), [manual.removeprefix("if: ")])
            self.assertIn("\n    runs-on: ubuntu-latest\n", job)
            permission = "\n    permissions:\n      contents: read\n      actions: read\n"
            self.assertEqual(job.count(permission), 1)
            job = job.replace(permission, "\n", 1)
            self.assertIn("APPROVED_PARTITION_SHA: ${{ inputs.partition_ab_sha }}", job)
            self.assertIn('test "$GITHUB_REPOSITORY" = lean-cn-law/lean-cn-law', job)
            self.assertIn('test "$APPROVED_PARTITION_SHA" = "$GITHUB_SHA"', job)
            self.assertIn('test "$(git rev-parse HEAD)" = "$GITHUB_SHA"', job)
            self.assertEqual(job.count("actions/checkout@"), 1)
            self.assertRegex(job, r"uses: actions/checkout@\S+\n        with:\n          persist-credentials: false\n          ref: \$\{\{ github.sha \}\}")
            self.assertEqual(job.count("persist-credentials:"), 1)
            if name == "partition_producer":
                self.assertNotRegex(job, r"(?m)^    needs:")
                self.assertNotIn(token, job)
            else:
                self.assertIn("\n    needs: [partition_producer]\n", job)
                download = [step for step in job.split("\n      - name: ")
                            if step.startswith("Verify and download exact same-run archive(s)\n")]
                self.assertEqual(len(download), 1)
                self.assertEqual(download[0].count(token), 1)
                self.assertIn('bash scripts/verification/partition_download.sh "$PRODUCER_ID" "$PRODUCER_DIGEST"', download[0])
                # A fallback common artifact is produced by this exact same
                # reviewed child, not a user-supplied artifact or sibling alias.
                phase = name.removeprefix("partition_")
                self.assertIn(
                    "      replacement_id: ${{ steps.replacement.outputs.artifact-id }}\n"
                    "      replacement_digest: ${{ steps.replacement.outputs.artifact-digest }}\n",
                    job)
                build = [step for step in job.split("\n      - name: ")
                         if step.startswith("Actual ordinary Lake partition build\n")]
                self.assertEqual(len(build), 1)
                self.assertEqual(build[0].strip(),
                    "Actual ordinary Lake partition build\n"
                    "        id: build\n"
                    "        run: |\n"
                    "          set -euo pipefail\n"
                    '          mkdir -p "$RUNNER_TEMP/partition-output/replacement"\n'
                    f'          python3 scripts/verification/partition_trial.py {phase} "$RUNNER_TEMP/partition-producer.zip" "$RUNNER_TEMP/partition-output/packet.zip" --replacement-common "$RUNNER_TEMP/partition-output/replacement/packet.zip"\n'
                    '          if [[ -f "$RUNNER_TEMP/partition-output/replacement/packet.zip" ]]; then\n'
                    '            echo "replacement=true" >> "$GITHUB_OUTPUT"\n'
                    "          fi")
                upload = [step for step in job.split("\n      - name: ")
                          if step.startswith("Upload actual rebuilt common parent when required\n")]
                self.assertEqual(len(upload), 1)
                self.assertRegex(upload[0].strip(),
                    r"^Upload actual rebuilt common parent when required\n"
                    r"        if: steps.build.outputs.replacement == 'true'\n"
                    r"        id: replacement\n"
                    r"        uses: actions/upload-artifact@\S+\n"
                    r"        with:\n"
                    rf"          name: partition-{phase}-common-\$\{{\{{ github.run_attempt \}}\}}\n"
                    r"          path: \$\{\{ runner.temp \}\}/partition-output/replacement/packet.zip\n"
                    r"          if-no-files-found: error\n"
                    r"          retention-days: 1\n"
                    r"          overwrite: false\n"
                    r"          compression-level: 0$")
                job = job.replace(token, "", 1)
            self.assertNotRegex(job, r"(?m)^    (permissions|environment):")
            self.assertNotRegex(header + job, r"(?i)\bsecrets\b|github\s*(?:\.\s*token|\[)|toJSON\(\s*github\s*\)")
        for name in ("verify", "verify-national"):
            job = jobs[name]
            self.assertIn("\n    runs-on: ubuntu-latest\n", job)
            # The terminology baseline is a read-only artifact from a successful
            # main run. Only verify can read Actions; its one token is confined
            # to the retrieval step and removed for all checked-out Python code.
            if name == "verify":
                permission = "\n    permissions:\n      contents: read\n      actions: read\n"
                self.assertEqual(job.count(permission), 1)
                job = job.replace(permission, "\n", 1)
                steps = job.split("\n      - name: ")
                baseline = [step for step in steps if step.startswith("Generate and verify the terminology catalogue\n")]
                self.assertEqual(len(baseline), 1)
                baseline = baseline[0]
                token = "          GH_TOKEN: ${{ github.token }}\n"
                self.assertEqual(baseline.count(token), 1)
                self.assertIn("gh run list --repo", baseline)
                self.assertIn("gh run download", baseline)
                scripts = [line.strip() for line in baseline.splitlines() if "python3 scripts/" in line]
                self.assertTrue(scripts)
                self.assertTrue(all(line.startswith("env -u GH_TOKEN python3 scripts/") for line in scripts))
                job = job.replace(baseline, baseline.replace(token, "", 1), 1)
                partition = [step for step in job.split("\n      - name: ")
                             if step.startswith("Download exact same-run partition artifacts (optional build acceleration)\n")]
                self.assertEqual(len(partition), 1)
                self.assertEqual(re.findall(r"(?m)^    needs: (.+)$", job),
                                 ["[partition_producer, partition_left, partition_right]"])
                self.assertEqual(re.findall(r"(?m)^    if: (.+)$", job),
                                 ["${{ always() && !cancelled() && !(github.event_name == 'pull_request' && (github.event.pull_request.draft == true || github.event.action == 'closed')) }}"])
                self.assertEqual(partition[0].strip(),
                    'Download exact same-run partition artifacts (optional build acceleration)\n'
                    '        id: partition-fetch\n'
                    "        if: github.event_name == 'workflow_dispatch' && inputs.partition_ab_sha != '' && needs.partition_producer.result == 'success' && needs.partition_left.result == 'success' && needs.partition_right.result == 'success'\n"
                    '        continue-on-error: true\n'
                    '        env:\n'
                    '          APPROVED_PARTITION_SHA: ${{ inputs.partition_ab_sha }}\n'
                    '          GH_TOKEN: ${{ github.token }}\n'
                    '          PRODUCER_ID: ${{ needs.partition_producer.outputs.artifact_id }}\n'
                    '          PRODUCER_DIGEST: ${{ needs.partition_producer.outputs.artifact_digest }}\n'
                    '          LEFT_ID: ${{ needs.partition_left.outputs.artifact_id }}\n'
                    '          LEFT_DIGEST: ${{ needs.partition_left.outputs.artifact_digest }}\n'
                    '          RIGHT_ID: ${{ needs.partition_right.outputs.artifact_id }}\n'
                    '          RIGHT_DIGEST: ${{ needs.partition_right.outputs.artifact_digest }}\n'
                    '          LEFT_COMMON_ID: ${{ needs.partition_left.outputs.replacement_id }}\n'
                    '          LEFT_COMMON_DIGEST: ${{ needs.partition_left.outputs.replacement_digest }}\n'
                    '          RIGHT_COMMON_ID: ${{ needs.partition_right.outputs.replacement_id }}\n'
                    '          RIGHT_COMMON_DIGEST: ${{ needs.partition_right.outputs.replacement_digest }}\n'
                    '        run: |\n'
                    '          set -euo pipefail\n'
                    '          test "$APPROVED_PARTITION_SHA" = "$GITHUB_SHA"\n'
                    '          bash scripts/verification/partition_download.sh "$PRODUCER_ID" "$PRODUCER_DIGEST" "partition-producer-$GITHUB_RUN_ATTEMPT" "$RUNNER_TEMP/partition-producer.zip"\n'
                    '          bash scripts/verification/partition_download.sh "$LEFT_ID" "$LEFT_DIGEST" "partition-left-$GITHUB_RUN_ATTEMPT" "$RUNNER_TEMP/partition-left.zip"\n'
                    '          bash scripts/verification/partition_download.sh "$RIGHT_ID" "$RIGHT_DIGEST" "partition-right-$GITHUB_RUN_ATTEMPT" "$RUNNER_TEMP/partition-right.zip"\n'
                    '          if [[ -n "$LEFT_COMMON_ID" || -n "$LEFT_COMMON_DIGEST" ]]; then\n'
                    '            bash scripts/verification/partition_download.sh "$LEFT_COMMON_ID" "$LEFT_COMMON_DIGEST" "partition-left-common-$GITHUB_RUN_ATTEMPT" "$RUNNER_TEMP/partition-left-common.zip"\n'
                    '          fi\n'
                    '          if [[ -n "$RIGHT_COMMON_ID" || -n "$RIGHT_COMMON_DIGEST" ]]; then\n'
                    '            bash scripts/verification/partition_download.sh "$RIGHT_COMMON_ID" "$RIGHT_COMMON_DIGEST" "partition-right-common-$GITHUB_RUN_ATTEMPT" "$RUNNER_TEMP/partition-right-common.zip"\n'
                    '          fi'
                )
                self.assertEqual(partition[0].count(token), 1)
                seed = [step for step in job.split("\n      - name: ")
                        if step.startswith("Stock Lake verify and seed complete partition artifacts\n")]
                self.assertEqual(len(seed), 1)
                self.assertIn("        if: steps.partition-fetch.outcome == 'success'\n", seed[0])
                # Both downloaded, exact parent paths enter the real assembler.
                # A missing optional file is not replaced by another artifact.
                self.assertIn('          parents=()\n'
                              '          if [[ -f "$RUNNER_TEMP/partition-left-common.zip" ]]; then\n'
                              '            parents+=(--left-common "$RUNNER_TEMP/partition-left-common.zip")\n'
                              '          fi\n'
                              '          if [[ -f "$RUNNER_TEMP/partition-right-common.zip" ]]; then\n'
                              '            parents+=(--right-common "$RUNNER_TEMP/partition-right-common.zip")\n'
                              '          fi\n'
                              '          python3 scripts/verification/partition_trial.py assemble "$RUNNER_TEMP/partition-producer.zip" "$RUNNER_TEMP/partition-left.zip" "$RUNNER_TEMP/partition-right.zip" --optional-core-seed "${parents[@]}"\n'
                              '          echo "seeded=true" >> "$GITHUB_OUTPUT"\n', seed[0])
                job = job.replace(token, "", 1)
            self.assertNotRegex(job, r"(?m)^    (permissions|environment):")
            self.assertNotRegex(header + job, r"(?i)\bsecrets\b|github\s*(?:\.\s*token|\[)|toJSON\(\s*github\s*\)")
            self.assertEqual(job.count("actions/checkout@"), 1)
            self.assertRegex(job, r"uses: actions/checkout@\S+\n        with:\n          persist-credentials: false\n")
            self.assertEqual(job.count("persist-credentials:"), 1)

        self.assertIn("options: [ab, group, resident-ab, resident-core]", header)
        core_step = jobs["verify"].split("\n      - name: Core proofs, PR gates and regression shards 0 and 2\n")[1].split("\n      - name:",1)[0]
        self.assertIn("id: core_proofs", core_step)
        self.assertNotIn("continue-on-error", core_step)
        self.assertIn("CNLAW_CORE_RESIDENT_REQUEST: ${{ github.event_name == 'workflow_dispatch' && inputs.static_header_mode == 'resident-core' }}", core_step)
        self.assertIn("APPROVED_CORE_RESIDENT_SHA: ${{ inputs.static_header_mode == 'resident-core' && inputs.static_header_ab_sha || '' }}", core_step)
        for gate in ('test "$GITHUB_REPOSITORY" = lean-cn-law/lean-cn-law',
                     'test "$APPROVED_CORE_RESIDENT_SHA" = "$GITHUB_SHA"',
                     'test "$(git rev-parse HEAD)" = "$GITHUB_SHA"',
                     'test "$CORE_RESIDENT_CONFLICT" = false'):
            self.assertIn(gate, core_step)
        self.assertIn("CORE_RESIDENT_CONFLICT: ${{ inputs.partition_ab_sha != '' || inputs.core_matrix_ab_sha != '' || inputs.national_matrix_ab_sha != '' || inputs.history_audit_sha != '' }}",core_step)
        self.assertIn("python3 scripts/verification/run_ci_workers.py core", core_step)
        required_core = jobs["verify"].split("\n      - name: Require reviewed Core resident qualification\n")[1].split("\n      - name:",1)[0]
        self.assertIn("if: always() && github.event_name == 'workflow_dispatch' && inputs.static_header_mode == 'resident-core'", required_core)
        self.assertIn('run: test "$CORE_OUTCOME" = success', required_core)
        self.assertNotIn("continue-on-error", required_core)

        # The reviewed experiment is manual-dispatch only and its actual
        # (not continue-on-error normalized) outcome remains a required gate.
        # Keep this exact step local; the report below has a separate guard.
        step = jobs["verify"].split("\n      - name: Require reviewed static header A/B result\n")
        self.assertEqual(len(step), 2)
        static_gate, partition_gate = step[1].split("\n      - name: Require reviewed real partition seed result\n")
        self.assertEqual(static_gate.split("\n      #", 1)[0].strip(),
                         "if: always() && github.event_name == 'workflow_dispatch' && inputs.static_header_ab_sha != '' && inputs.static_header_mode != 'resident-core'\n"
                         "        env:\n"
                         "          TRIAL_OUTCOME: ${{ steps.static_header_ab.outcome }}\n"
                         '        run: test "$TRIAL_OUTCOME" = success')
        self.assertEqual(partition_gate.strip(),
                         "if: always() && github.event_name == 'workflow_dispatch' && inputs.partition_ab_sha != ''\n"
                         "        env:\n"
                         "          SEED_OUTCOME: ${{ steps.partition-seed.outcome }}\n"
                         '        run: test "$SEED_OUTCOME" = success')

        report = jobs["report-sync-results"]
        guard = report.split("\n    if: >-\n")[1].split("\n    runs-on:")[0]
        self.assertEqual(" ".join(guard.split()),
                         "always() && github.event_name == 'workflow_dispatch' && "
                         "(github.ref == 'refs/heads/bot/sync-contributors' || "
                         "github.ref == 'refs/heads/bot/sync-status')")
        self.assertNotRegex(report, r"\buses:")
        self.assertIn("\n    permissions:\n      statuses: write\n    steps:", report)

    def check_label_job(self, job):
        self.assertEqual(re.findall(r"uses: (\S+)@", job), ["actions/checkout", "actions/setup-python"])
        checkout = job.split("uses: actions/checkout@")[1].split("\n      - ")[0]
        self.assertEqual(re.findall(r"^          (ref|repository|persist-credentials): (.+)$", checkout, re.M),
                         [("ref", "main"), ("persist-credentials", "false")])
        self.assertNotRegex(job, r"(?i)\b(?:git checkout|git fetch|gh pr checkout)\b")
        self.assertNotRegex(job, r"(?m)^    (permissions|environment):")

    def check_label_workflows(self, text, governance):
        header, jobs = split_jobs(text)
        self.assertIn("\n  issues:\n", header)
        self.assertIn("\n  schedule:\n", header)
        self.assertNotIn("\n  pull_request:\n", header)
        self.assertNotIn("pull_request_target", header)
        self.assertEqual(set(jobs), {"triage", "nudge-stale-drafts", "archive-done"})
        # The triage job inherits this block in both workflow layouts.
        self.assertEqual(workflow_permissions(header), [
            "permissions:\n  contents: read\n  issues: write\n  pull-requests: write"
        ])
        for name in ("nudge-stale-drafts", "archive-done"):
            self.assertIn("\n    if: github.event_name == 'schedule' && "
                          "github.repository == 'lean-cn-law/lean-cn-law'\n", jobs[name])
        self.check_label_job(jobs["triage"])
        self.assertIn('--triage-event "$GITHUB_EVENT_PATH"', jobs["triage"])
        self.assertNotIn("${{ github.event.workflow_run", jobs["triage"])
        callback = "\n  workflow_run:\n" in header
        self.assertEqual(callback, governance is None, "expected exactly one PR label handler")
        if callback:
            self.assertIn('workflows: ["Verify Lean 4 Formalization & Corpus Sync"]', header)
            return

        header, jobs = split_jobs(governance)
        self.assertEqual(set(jobs), {"resolve", "govern"})
        self.assertIn("\n  pull_request_target:\n", header)
        self.assertNotRegex(header, r"(?m)^  (pull_request|workflow_run):")
        self.assertEqual(workflow_permissions(header), [
            "permissions:\n  contents: read\n  issues: write\n  pull-requests: write\n  statuses: write"
        ])
        resolve = jobs["resolve"]
        self.assertNotRegex(resolve, r"\buses:")
        self.assertNotRegex(resolve, r"(?i)\bsecrets\b|github\s*(?:\.\s*token|\[)|toJSON\(\s*github\s*\)")
        self.assertNotRegex(resolve, r"(?i)\b(?:git checkout|git fetch|gh pr checkout)\b")
        self.assertNotRegex(resolve, r"\$\{\{\s*github\.event\.pull_request\b")
        self.assertIn("permissions: {}", resolve)
        job = jobs["govern"]
        self.assertIn("needs: resolve", job)
        conc_start = job.index("\n    concurrency:\n")
        conc_end = job.index("\n    runs-on:", conc_start)
        concurrency = job[conc_start:conc_end]
        self.assertIn("pr-governance-${{", concurrency)
        self.assertIn("github.event.pull_request.number ||", concurrency)
        self.assertIn("needs.resolve.outputs.scope ||", concurrency)
        self.assertIn("format('dispatch-{0}', github.run_id)", concurrency)
        self.assertNotRegex(concurrency, r"(?m)^[ \t]*queue:")
        self.assertIn("cancel-in-progress: false", concurrency)
        self.assertNotIn("github.event.pull_request.head", concurrency)
        job = job[:conc_start] + job[conc_end:]
        self.check_label_job(job)
        checkout = job.split("uses: actions/checkout@")[1].split("\n      - ")[0]
        self.assertEqual(re.findall(r"^            (.+)$", checkout, re.M),
                         ["/scripts/repo_rsi_digest.py", "/reports/national_300_skeleton_index.json"])
        self.assertIn("          sparse-checkout: |\n", checkout)
        self.assertIn("          sparse-checkout-cone-mode: false\n", checkout)
        self.assertEqual(re.findall(r"secrets\.(\w+)", job), ["GITHUB_TOKEN"])
        self.assertIn("\n    runs-on: ubuntu-latest\n", job)
        self.assertIn("github.event.pull_request.draft == false", job)
        self.assertIn('--governance-event "$GITHUB_EVENT_PATH"', job)
        self.assertNotRegex(job, r"\$\{\{\s*github\.event\.pull_request\b")

    def test_repository_workflows(self):
        self.check_ci(self.ci)
        self.assertIsNotNone(self.governance)
        self.assertNotIn("\n  workflow_run:\n", self.triage)
        self.check_label_workflows(self.triage, self.governance)

    def test_missing_or_duplicate_pr_handler(self):
        marker = "\n  workflow_run:\n"
        without = self.triage.replace(marker, "\n")
        with self.assertRaisesRegex(AssertionError, "exactly one"):
            self.check_label_workflows(without, None)
        with self.assertRaisesRegex(AssertionError, "exactly one"):
            self.check_label_workflows(without.replace("\non:\n", "\non:" + marker, 1), "duplicate")

    def test_in_memory_regressions(self):
        def check_triage(text):
            self.check_label_workflows(text, self.governance)

        def check_governance(text):
            self.check_label_workflows(self.triage, text)

        cases = [
            (self.ci, self.check_ci, "contents: read", "contents: write"),
            (self.ci, self.check_ci, "actions: read", "actions: write"),
            (self.ci, self.check_ci, "env -u GH_TOKEN python3 scripts/query_terminology.py", "python3 scripts/query_terminology.py"),
            (self.ci, self.check_ci, "contents: read", "contents: read\n\n  actions: write"),
            (self.ci, self.check_ci, "pull_request:", "pull_request_target:"),
            (self.ci, self.check_ci, "persist-credentials: false", "persist-credentials: true"),
            (self.ci, self.check_ci, "  verify-national:\n",
             "  verify-national:\n    permissions: write-all\n"),
            (self.ci, self.check_ci, "    steps:", "    env: {KEY: '${{ github.token }}'}\n    steps:"),
            (self.ci, self.check_ci, "\n      always() && github.event_name == 'workflow_dispatch' &&\n", "\n      always() || github.event_name == 'workflow_dispatch' &&\n"),
            (self.ci, self.check_ci, "if: always() && github.event_name == 'workflow_dispatch' && inputs.static_header_ab_sha != ''",
             "if: always() || github.event_name == 'workflow_dispatch' && inputs.static_header_ab_sha != ''"),
            (self.ci, self.check_ci, 'run: test "$TRIAL_OUTCOME" = success', 'run: true'),
            (self.ci, self.check_ci, "if: github.event_name == 'workflow_dispatch' && inputs.partition_ab_sha != ''",
             "if: github.event_name == 'pull_request'"),
            (self.ci, self.check_ci, 'test "$APPROVED_PARTITION_SHA" = "$GITHUB_SHA"', 'true'),
            (self.ci, self.check_ci, 'test "$GITHUB_REPOSITORY" = lean-cn-law/lean-cn-law', 'true'),
            (self.ci, self.check_ci, 'run: test "$SEED_OUTCOME" = success', 'run: true'),
            (self.ci, self.check_ci, "needs: [partition_producer, partition_left, partition_right]",
             "needs: [partition_producer, partition_right]"),
            (self.ci, self.check_ci, "${{ always() && !cancelled() && !(github.event_name == 'pull_request'",
             "${{ !cancelled() && !(github.event_name == 'pull_request'"),
            (self.ci, self.check_ci, "          LEFT_ID: ${{ needs.partition_left.outputs.artifact_id }}",
             "          LEFT_ID: ${{ needs.partition_right.outputs.artifact_id }}"),
            (self.ci, self.check_ci, "          LEFT_COMMON_ID: ${{ needs.partition_left.outputs.replacement_id }}",
             "          LEFT_COMMON_ID: ${{ needs.partition_right.outputs.replacement_id }}"),
            (self.ci, self.check_ci, "          RIGHT_COMMON_DIGEST: ${{ needs.partition_right.outputs.replacement_digest }}",
             "          RIGHT_COMMON_DIGEST: ${{ needs.partition_right.outputs.artifact_digest }}"),
            (self.ci, self.check_ci, 'if [[ -n "$LEFT_COMMON_ID" || -n "$LEFT_COMMON_DIGEST" ]]; then',
             'if [[ -n "$LEFT_COMMON_ID" && -n "$LEFT_COMMON_DIGEST" ]]; then'),
            (self.ci, self.check_ci, '"$LEFT_COMMON_ID" "$LEFT_COMMON_DIGEST" "partition-left-common-$GITHUB_RUN_ATTEMPT"',
             '"$LEFT_COMMON_ID" "$LEFT_COMMON_DIGEST" "partition-right-common-$GITHUB_RUN_ATTEMPT"'),
            (self.ci, self.check_ci, "replacement_digest: ${{ steps.replacement.outputs.artifact-digest }}",
             "replacement_digest: ${{ steps.artifact.outputs.artifact-digest }}"),
            (self.ci, self.check_ci, '--replacement-common "$RUNNER_TEMP/partition-output/replacement/packet.zip"',
             '--replacement-common "$RUNNER_TEMP/partition-output/packet.zip"'),
            (self.ci, self.check_ci, "          name: partition-left-common-${{ github.run_attempt }}",
             "          name: partition-right-common-${{ github.run_attempt }}"),
            (self.ci, self.check_ci, 'parents+=(--left-common "$RUNNER_TEMP/partition-left-common.zip")',
             'parents+=(--left-common "$RUNNER_TEMP/partition-right-common.zip")'),
            (self.ci, self.check_ci, '--optional-core-seed "${parents[@]}"', '--optional-core-seed'),
            (self.triage, check_triage, "contents: read", "contents: write"),
            (self.triage, check_triage, "pull-requests: write", "pull-requests: write\n\n  actions: write"),
            (self.triage, check_triage, "        run: |", "        run: |\n          gh pr checkout 1"),
            (self.triage, check_triage, "ref: main", "ref: ${{ github.event.workflow_run.head_sha }}"),
        ]
        cases.append((self.triage, check_triage, "  issues:\n", "  pull_request:\n  issues:\n"))
        if self.governance is not None:
            cases.extend([
                (self.governance, check_governance, "ref: main", "ref: other"),
                (self.governance, check_governance, "persist-credentials: false", "persist-credentials: true"),
                (self.governance, check_governance, "contents: read", "contents: write"),
                (self.governance, check_governance, "statuses: write", "statuses: write\n\n  actions: write"),
                (self.governance, check_governance, "pull_request_target:", "pull_request:"),
                (self.governance, check_governance, "ref: main",
                 "ref: ${{ github.event.pull_request.head.sha }}"),
                (self.governance, check_governance, "statuses: write", "statuses: read"),
                (self.governance, check_governance, "issues: write", "issues: write\n  contents: write"),
                (self.governance, check_governance, "            /reports/national_300_skeleton_index.json\n",
                 "            /**\n"),
                (self.governance, check_governance, "secrets.GITHUB_TOKEN", "secrets.PAT"),
                (self.governance, check_governance, "        run: |", "        run: |\n          gh pr checkout 1"),
                (self.governance, check_governance, "github.event.pull_request.number ||",
                 "github.run_id ||"),
                (self.governance, check_governance, "needs.resolve.outputs.scope ||",
                 "github.run_id ||"),
                (self.governance, check_governance, "cancel-in-progress: false",
                 "queue: max\n      cancel-in-progress: false"),
                (self.governance, check_governance, "permissions: {}", "permissions: write-all"),
                (self.governance, check_governance, "needs: resolve", "needs: other"),
            ])
        for text, check, before, after in cases:
            with self.subTest(change=before):
                self.assertIn(before, text)
                with self.assertRaises(AssertionError):
                    check(text.replace(before, after, 1))
