import sys
import os
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verification import constitution_history_audit as audit


class HistoryQualificationTests(unittest.TestCase):
    def test_single_discovery_scope(self):
        owners = ["CnLaw.Semantics.Constitution.Example", "CnLaw.Semantics.Other.Example",
                  "CnLaw.Semantics.Constitution.NewOwner"]
        with patch.object(audit, "formalized_modules", return_value=owners):
            expected = [owners[0], owners[2]]
            self.assertEqual(audit.history_modules(), expected)
            self.assertEqual(audit.build_targets(), [*expected, *audit.HISTORY_SUPPORT])
            rendered = audit.render_repository()
            self.assertFalse("import " + owners[1] in rendered)
            self.assertTrue(all("import " + name in rendered for name in audit.build_targets()))

    def test_malformed_or_empty_roster_fails_closed(self):
        for owners in ([], ["CnLaw.Semantics.Constitution.Example"] * 2):
            with patch.object(audit, "formalized_modules", return_value=owners):
                with self.assertRaises(ValueError):
                    audit.build_targets()
                with self.assertRaises(ValueError):
                    audit.render_repository()

    def test_diagnostic_keeps_original_failed_exit(self):
        rendered = audit.render(["CnLaw.Semantics.Constitution.Example"])
        self.assertIn("article.auditHistory db", rendered)
        self.assertIn("diagnoseArticle article db", rendered)
        self.assertIn("wholeCorpusEditions={complete} failed={failed}", rendered)
        self.assertIn('if failed != 0 then throw (IO.userError "incomplete history audit")', rendered)

    def test_repository_requires_complete_instrument_not_only_present_documents(self):
        owners = ["CnLaw.Semantics.Constitution.First"]
        with patch.object(audit, "formalized_modules", return_value=owners):
            full = audit.render_repository()
        partial = audit.render(owners)
        explicit = audit.render(owners, require_complete=True)
        self.assertEqual(full, explicit)
        for gate in (
            "unless !supportedEditions.isEmpty && decide supportedEditions.Nodup do",
            "unless complete == supportedEditions.length do",
            'throw (IO.userError "incomplete authenticated whole-instrument coverage")',
        ):
            self.assertIn(gate, full)
            self.assertNotIn(gate, partial)
        # Source authentication and failure diagnostics are unchanged in both modes.
        for gate in ("Corpus.coversRegistered archive articles e",
                     "Corpus.coversEdition archive articles e", "article.auditHistory db",
                     'if failed != 0 then throw (IO.userError "incomplete history audit")'):
            self.assertIn(gate, full)
            self.assertIn(gate, partial)

    def test_actual_compiler_phase_has_no_prewarmed_article_and_preserves_all_checks(self):
        import tempfile
        from verification import history_qualification as runner
        from verification.partition_trial import allowed
        authors = ["CnLaw.Semantics.Example.One", "CnLaw.Semantics.Example.Two"]
        support = list(audit.HISTORY_SUPPORT)
        dep = "CnLaw.Kernel.Example"
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            paths = [runner.source_path_for_module(m).as_posix() for m in [*authors, dep]]
            for path in paths:
                src = root / path
                src.parent.mkdir(parents=True, exist_ok=True)
                src.write_text("-- actual synthetic source\n")
            artifact = root / ".lake/build" / sorted(allowed(authors[0]))[0]
            def prewarm(*args, **kwargs):
                if kwargs.get("label") == "history-author-dependencies" and not kwargs.get("stock"):
                    artifact.parent.mkdir(parents=True, exist_ok=True)
                    artifact.write_bytes(b"unexpected warm actual author")
            with patch.object(runner.subprocess, "check_output", return_value="\0".join(paths)), \
                 patch.object(runner, "header_imports", return_value=[{dep}, {dep, authors[0]}]) as header, \
                 patch.object(runner, "package_targets", return_value=[]), \
                 patch.object(runner, "build") as build, \
                 patch.object(runner, "project_rows", return_value={"dummy": root / paths[0]}) as rows:
                artifact.parent.mkdir(parents=True, exist_ok=True)
                artifact.write_bytes(b"warm artifact")
                with self.assertRaisesRegex(ValueError, "already built"):
                    runner.measure_history_compilation([*authors, *support], root=root)
                build.assert_not_called()
                artifact.unlink()
                build.side_effect = prewarm
                with self.assertRaisesRegex(ValueError, "already built"):
                    runner.measure_history_compilation([*authors, *support], root=root)
                self.assertEqual([c.args[0] for c in build.call_args_list], [[dep], [dep]])
                artifact.unlink()
                build.reset_mock()
                build.side_effect = None
                receipt = runner.measure_history_compilation([*authors, *support], root=root)
                self.assertEqual(receipt["authors"], 2)
                self.assertEqual(receipt["dependency_targets"], [dep])
                self.assertEqual([c.args[0] for c in build.call_args_list],
                                 [[dep], [dep], authors, authors, support, [*authors, *support]])
                self.assertEqual([c.kwargs.get("stock", False) for c in build.call_args_list],
                                 [False, True, False, True, False, True])
                rows.assert_called_once_with(authors)
                header.assert_called_with(root, paths[:2])
                build.reset_mock()
                build.side_effect = RuntimeError("real build error")
                with self.assertRaisesRegex(RuntimeError, "real build error"):
                    runner.measure_history_compilation([*authors, *support], root=root)
                build.assert_called_once()

    def test_resident_cold_keeps_exact_original_stock_support_and_failure(self):
        import tempfile
        from verification import history_qualification as runner
        from verification.static_header import job as frontend
        authors=["CnLaw.Semantics.Example.One","CnLaw.Semantics.Example.Legacy"]
        support=list(audit.HISTORY_SUPPORT);dep="CnLaw.Kernel.Example"
        with tempfile.TemporaryDirectory() as td:
            root=Path(td).resolve();paths=[runner.source_path_for_module(m).as_posix() for m in [*authors,dep]]
            for path in paths:
                p=root/path;p.parent.mkdir(parents=True,exist_ok=True);p.write_text("-- test source\n")
            artifact=root/".lake/build"/sorted(runner.allowed(authors[0]))[0]
            report={"requested":2,"eligible":1,"resident":1,"ordinary_fallback":1}
            with patch.object(runner.subprocess,"check_output",return_value="\0".join(paths)), \
                 patch.object(runner,"header_imports",return_value=[{dep},{dep,authors[0]}]), \
                 patch.object(runner,"package_targets",return_value=[]), \
                 patch.object(frontend,"root",root),patch.object(frontend,"trusted_trial_context") as gate, \
                 patch.object(frontend,"resident_cpu_limit",return_value=3), \
                 patch.object(frontend,"cold_resident_build",return_value=report) as cold, \
                 patch.object(runner,"run") as tools,patch.object(runner,"build") as build, \
                 patch.object(runner,"project_rows",return_value={"dummy":root/paths[0]}):
                receipt=runner.measure_history_compilation([*authors,*support],root=root,resident=True)
                gate.assert_called_once_with(os.environ,approval="APPROVED_HISTORY_SHA")
                self.assertEqual(cold.call_args.args[0],paths[:2]);self.assertEqual(cold.call_args.kwargs,{"approval":"APPROVED_HISTORY_SHA","workers":3,"trim_header":True})
                self.assertEqual(receipt["resident"],report)
                self.assertEqual([c.args[0] for c in build.call_args_list],[[dep],[dep],authors,support,[*authors,*support]])
                self.assertEqual([c.kwargs.get("stock",False) for c in build.call_args_list],[False,True,True,False,True])
                self.assertEqual([c.kwargs["label"] for c in tools.call_args_list],["history-resident-tools","history-resident-controls"])
                build.reset_mock();cold.reset_mock();tools.reset_mock()
                def prewarm(*args,**kwargs):
                    artifact.parent.mkdir(parents=True,exist_ok=True);artifact.write_bytes(b"unexpected actual author")
                tools.side_effect=prewarm
                with self.assertRaisesRegex(ValueError,"already built"):
                    runner.measure_history_compilation([*authors,*support],root=root,resident=True)
                cold.assert_not_called();self.assertEqual([c.args[0] for c in build.call_args_list],[[dep],[dep]])
                artifact.unlink();tools.side_effect=None;build.reset_mock();cold.side_effect=RuntimeError("real resident failure")
                with self.assertRaisesRegex(RuntimeError,"real resident failure"):
                    runner.measure_history_compilation([*authors,*support],root=root,resident=True)
                self.assertEqual([c.args[0] for c in build.call_args_list],[[dep],[dep]])

    def test_full_ab_actual_output_inventory_and_parity(self):
        import tempfile
        import json
        from verification import history_qualification as runner
        authors = ["CnLaw.Semantics.Example.One", "CnLaw.Semantics.Example.Two"]
        with tempfile.TemporaryDirectory() as td:
            root = Path(td).resolve()
            def populate(synthetic=False):
                for module in authors:
                    stem = runner.source_path_for_module(module).with_suffix('').as_posix()
                    for tree, suffix in (("lib/lean", ".olean"), ("lib/lean", ".ilean"),
                                         ("lib/lean", ".trace"), ("ir", ".c"), ("ir", ".setup.json"),
                                         ("ir", ".bc.hash"), ("lib/lean", ".ltar")):
                        path = root / ".lake/build" / (tree+"/"+stem+suffix)
                        path.parent.mkdir(parents=True, exist_ok=True)
                        path.write_text(json.dumps({"synthetic":synthetic,"outputs":{"o":"actual"},"log":[
                            {"level":"trace","message":".> LEAN_PATH=/sealed lean "+str(root/runner.source_path_for_module(module))+" --json"},
                            {"level":"warning","message":"actual semantic warning"}]})
                                        if suffix==".trace" else module+suffix)
            populate(synthetic=True)
            with self.assertRaisesRegex(ValueError, "compiler trace"):
                runner.actual_author_outputs(authors, root=root)
            populate()
            ordinary = runner.actual_author_outputs(authors, root=root)
            self.assertEqual(len(ordinary["artifacts"]), 6)
            self.assertEqual(len(ordinary["traces"]), 2)
            self.assertEqual(len(ordinary["inventory"]), 14)
            backup = root/".lake"/"private"
            backup.mkdir()
            runner.preserve_author_outputs(authors, ordinary, backup, root=root)
            self.assertEqual(sum(p.is_file() for p in backup.rglob("*")),14)
            self.assertFalse(any(p.is_file() for p in (root/".lake/build").rglob("*")))
            with self.assertRaisesRegex(ValueError, "missing actual author"):
                runner.actual_author_outputs(authors, root=root)
            populate()
            actual = runner.actual_author_outputs(authors, root=root)
            runner.require_ab_parity(ordinary, actual)
            first = root/".lake/build"/next(iter(actual["artifacts"]))
            first.write_bytes(b"changed compiler byte")
            with self.assertRaisesRegex(ValueError, "artifacts differ"):
                runner.require_ab_parity(ordinary, runner.actual_author_outputs(authors, root=root))
            populate()
            setup = next((root/".lake/build").rglob("*.setup.json"))
            setup.write_bytes(b"wrong setup")
            with self.assertRaisesRegex(ValueError, "setups differ"):
                runner.require_ab_parity(ordinary, runner.actual_author_outputs(authors, root=root))
            populate()
            trace = next((root/".lake/build").rglob("*.trace"))
            altered = json.loads(trace.read_bytes())
            altered["log"][0]["message"] = altered["log"][0]["message"].replace(" lean ", " shim ")
            trace.write_text(json.dumps(altered))
            runner.require_ab_parity(ordinary, runner.actual_author_outputs(authors, root=root))
            altered["log"][1]["message"] = "changed real warning"
            trace.write_text(json.dumps(altered))
            with self.assertRaisesRegex(ValueError, "diagnostics differ"):
                runner.require_ab_parity(ordinary, runner.actual_author_outputs(authors, root=root))
            populate()
            first.unlink()
            first.symlink_to(backup/next(iter(actual["artifacts"])))
            with self.assertRaisesRegex(ValueError, "linked"):
                runner.actual_author_outputs(authors, root=root)

    def test_trimmed_header_stays_in_reviewed_linux_history_lane(self):
        from verification.static_header import job
        for approval, platform, env in (
                ("APPROVED_STATIC_HEADER_SHA", "linux", {"CNLAW_DISPOSABLE_TRUSTED_JOB":"1"}),
                ("APPROVED_HISTORY_SHA", "darwin", {"CNLAW_HISTORY_RESIDENT":"true"})):
            with patch.dict(os.environ, env, clear=True), patch.object(job.sys, "platform", platform), \
                 patch.object(job, "trusted_trial_context") as gate:
                with self.assertRaisesRegex(RuntimeError, "reviewed Linux resident history"):
                    job.cold_resident_build(["Example.lean"],lambda *args: None,approval=approval,trim_header=True)
                gate.assert_not_called()
        with patch.dict(os.environ, {"CNLAW_HISTORY_RESIDENT":"true"}, clear=True), \
             patch.object(job.sys, "platform", "linux"), \
             patch.object(job, "trusted_trial_context", side_effect=RuntimeError("must verify protected exact SHA")):
            with self.assertRaisesRegex(RuntimeError, "must verify protected exact SHA"):
                job.cold_resident_build(["Example.lean"],lambda *args: None,approval="APPROVED_HISTORY_SHA",trim_header=True)

    def test_shared_scope_is_distinct_opt_in_not_full_history_success(self):
        from verification import history_qualification as runner
        from verification.static_header import shared_qualification
        env = {"APPROVED_HISTORY_SHA":"a"*40, "CNLAW_HISTORY_SHARED_SEAL":"true", "CNLAW_HISTORY_RESIDENT":"true"}
        with patch.dict(os.environ,env,clear=True), patch.object(runner,"require_reviewed_source") as gate, \
             patch.object(shared_qualification,"main") as qualify, patch.object(runner,"measure_history_compilation") as full:
            runner.main()
            gate.assert_called_once();qualify.assert_called_once();full.assert_not_called()
        for overrides in ({"CNLAW_HISTORY_RESIDENT":"false"}, {"CNLAW_HISTORY_FULL_AB":"true"},
                          {"CNLAW_HISTORY_SHARED_SEAL":"unknown"}):
            with patch.dict(os.environ,{**env,**overrides},clear=True), patch.object(runner,"require_reviewed_source"), \
                 patch.object(shared_qualification,"main") as qualify:
                with self.assertRaisesRegex(ValueError,"shared"):
                    runner.main()
                qualify.assert_not_called()

    def test_native_command_profile_is_explicit_and_never_replaces_history(self):
        from verification import history_qualification as runner, history_frontend_profile
        env={"APPROVED_HISTORY_SHA":"a"*40,"CNLAW_HISTORY_PROFILE":"true",
             "CNLAW_HISTORY_RESIDENT":"true","CNLAW_HISTORY_NATIVE_COMMAND_PROFILE":"true"}
        with patch.dict(os.environ,env,clear=True), patch.object(runner,"require_reviewed_source") as gate, \
             patch.object(history_frontend_profile,"main") as qualify, patch.object(runner,"measure_history_compilation") as full:
            runner.main();gate.assert_called_once();qualify.assert_called_once();full.assert_not_called()
        for overrides in ({"CNLAW_HISTORY_PROFILE":"false"},{"CNLAW_HISTORY_NATIVE_COMMAND_PROFILE":"unknown"},
                          {"CNLAW_HISTORY_RESIDENT":"false"},{"CNLAW_HISTORY_FULL_AB":"true"},
                          {"CNLAW_HISTORY_SHARED_SEAL":"true"}):
            with patch.dict(os.environ,{**env,**overrides},clear=True),patch.object(runner,"require_reviewed_source"), \
                 patch.object(history_frontend_profile,"main") as qualify,patch.object(runner,"measure_history_compilation") as full:
                with self.assertRaisesRegex(ValueError,"profile"):
                    runner.main()
                qualify.assert_not_called();full.assert_not_called()

    def test_profile_requires_separate_reviewed_mode(self):
        from verification import history_qualification as runner, history_frontend_profile
        env={"APPROVED_HISTORY_SHA":"a"*40,"CNLAW_HISTORY_PROFILE":"true","CNLAW_HISTORY_RESIDENT":"true"}
        with patch.dict(os.environ,env,clear=True), patch.object(runner,"require_reviewed_source") as gate, \
             patch.object(history_frontend_profile,"main") as qualify, patch.object(runner,"measure_history_compilation") as full:
            runner.main();gate.assert_called_once();qualify.assert_called_once();full.assert_not_called()
        for overrides in ({"CNLAW_HISTORY_RESIDENT":"false"},{"CNLAW_HISTORY_FULL_AB":"true"},
                          {"CNLAW_HISTORY_SHARED_SEAL":"true"},{"CNLAW_HISTORY_PROFILE":"unknown"}):
            with patch.dict(os.environ,{**env,**overrides},clear=True), patch.object(runner,"require_reviewed_source"), \
                 patch.object(history_frontend_profile,"main") as qualify:
                with self.assertRaisesRegex(ValueError,"profile"):
                    runner.main()
                qualify.assert_not_called()

    def test_profile_cumulative_categories_and_actual_args(self):
        from verification.history_frontend_profile import parse_exclusive_profile, profile_options
        raw=b"cumulative profiling times:\n\tparsing 12.5ms\n\telaboration 0.5s\n\tlinting 1.25e-3s\n"
        self.assertEqual(parse_exclusive_profile(raw),{"parsing":.0125,"elaboration":.5,"linting":.00125})
        for bad in (b"parsing took 12ms",raw+raw,raw+b"\tparsing 1ms\n",
                    b"cumulative profiling times:\n\tparsing 3ms\n",
                    raw+b"unrecognized timing\n"):
            with self.assertRaises(ValueError):
                parse_exclusive_profile(bad)
        self.assertEqual(profile_options(["-DmaxRecDepth=1000","/src.lean","-o","/out.olean"]),
                         ["maxRecDepth=1000","profiler=true","profiler.threshold=1000000"])
        for args in (["--plugin","/src.lean","-o","/out.olean"],
                     ["-Dprofiler=false","/src.lean","-o","/out.olean"]):
            with self.assertRaises(ValueError):
                profile_options(args)

    def test_full_ab_requires_explicit_mode(self):
        from verification import history_qualification as runner
        for env, resident in (({}, False), ({}, True),
                              ({"CNLAW_HISTORY_FULL_AB":"true"}, False)):
            with patch.dict(os.environ, env, clear=True), patch.object(runner, "build") as build:
                with self.assertRaisesRegex(ValueError, "explicit reviewed"):
                    runner.measure_history_compilation(["Example.Article"], resident=resident, full_ab=True)
                build.assert_not_called()

    def test_exact_official_dispatch_and_dirty_source_gate(self):
        from verification import history_qualification as runner
        sha = "a" * 40
        good = {"GITHUB_REPOSITORY": "lean-cn-law/lean-cn-law", "GITHUB_EVENT_NAME": "workflow_dispatch",
                "GITHUB_SHA": sha, "APPROVED_HISTORY_SHA": sha}
        with patch.dict(os.environ, good, clear=True), \
             patch.object(runner.subprocess, "check_output", side_effect=[sha + "\n", "", sha + "\n", ""]), \
             patch.object(runner.subprocess, "run") as generate, \
             patch.object(runner, "resolve_packages") as packages, \
             patch.object(runner, "build_targets", return_value=["CnLaw.Semantics.Constitution.Example"]) as targets, \
             patch.object(runner, "measure_history_compilation") as measured, \
             patch.object(runner, "verify_constitution_history") as audit_history, \
             patch.object(runner, "registered_audits", return_value=["registered fixture"]) as registered, \
             patch.object(runner, "run_audits") as audit_runner:
            runner.main()
            generate.assert_called_once()
            packages.assert_called_once()
            targets.assert_called_once()
            measured.assert_called_once_with(["CnLaw.Semantics.Constitution.Example"], root=runner.ROOT)
            audit_history.assert_called_once()
            registered.assert_called_once_with("supervisory-source-geometry", root=runner.ROOT)
            audit_runner.assert_called_once_with(["registered fixture"], root=runner.ROOT)
        for overrides in ({"GITHUB_REPOSITORY": "fork/lean-cn-law"},
                          {"GITHUB_EVENT_NAME": "pull_request"},
                          {"APPROVED_HISTORY_SHA": "b" * 40},
                          {"GITHUB_SHA": "branch", "APPROVED_HISTORY_SHA": "branch"}, {}):
            with patch.dict(os.environ, {**good, **overrides}, clear=True), \
                 patch.object(runner.subprocess, "check_output", side_effect=[sha + "\n", "M source\n"]), \
                 patch.object(runner, "build") as build:
                with self.assertRaises(ValueError):
                    runner.main()
                build.assert_not_called()


if __name__ == "__main__":
    unittest.main()
