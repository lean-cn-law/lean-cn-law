"""Local affected validation planner: exact parser and persisted graph."""
from pathlib import Path
import subprocess
import sqlite3
import random
from contextlib import closing
import tempfile
import unittest
from unittest.mock import patch

from verification.affected_plan import plan_affected, changed_paths, ImportGraph, Node, ScopeTooBroad

TOOLCHAIN=Path(__file__).resolve().parents[3]/"lean-toolchain"


def write(root,path,text):
    target=root/path
    target.parent.mkdir(parents=True,exist_ok=True)
    target.write_text(text,encoding="utf-8")


def git(root,*args):
    return subprocess.check_output(["git",*args],cwd=root,stderr=subprocess.STDOUT,text=True).strip()


class AffectedPlanTests(unittest.TestCase):
    def setUp(self):
        self.temp=tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root=Path(self.temp.name)/"repo"
        self.root.mkdir()
        self.cache=Path(self.temp.name)/"graph.sqlite"
        git(self.root,"init","-q")
        git(self.root,"config","user.name","Test")
        git(self.root,"config","user.email","test@example.invalid")
        write(self.root,"lean-toolchain",TOOLCHAIN.read_text(encoding="utf-8"))
        write(self.root,"lakefile.toml",'name = "Tiny"\n')
        write(self.root,"lake-manifest.json","{}")
        write(self.root,"scripts/verification/audit_cases.json",'{"standalone":[]}')
        write(self.root,"CnLaw/Core.lean","def core := 1\n")
        write(self.root,"CnLaw/TestDep.lean","def t := 1\n")
        write(self.root,"CnLaw/Other.lean","def o := 1\n")
        write(self.root,"CnLaw/Semantics/A.lean",
              "import CnLaw.Core\ndef a := core\n"
              "/- CNLAW-EMBEDDED-TESTS\nimport CnLaw.Semantics.A\n"
              "import CnLaw.TestDep\n#guard true\nCNLAW-END-TESTS -/\n")
        write(self.root,"CnLaw/Semantics/B.lean","import CnLaw.Semantics.A\ndef b := a\n")
        self.base=self.commit()

    def commit(self):
        git(self.root,"add","-A")
        git(self.root,"commit","-qm","fixture")
        return git(self.root,"rev-parse","HEAD")

    def plan(self,*p,base=None):
        return plan_affected(self.root,set(p),self.cache,base=base)

    def test_local_and_core_scope(self):
        p=self.plan("CnLaw/Semantics/B.lean")
        self.assertEqual(p.status,"focused-advisory")
        self.assertEqual(p.targets,["CnLaw.Semantics.B"])
        self.assertEqual(p.affected_production,1)
        self.assertFalse(p.graph_reused)
        q=self.plan("CnLaw/Core.lean")
        self.assertTrue(q.graph_reused)
        self.assertEqual(q.updated_paths,0)
        self.assertEqual(q.affected_production,3)
        self.assertEqual(q.targets,["CnLaw.Semantics.A","CnLaw.Semantics.B","CnLaw.TestDep"])
        self.assertEqual([t.path for t in q.tests],["CnLaw/Semantics/A.lean"])
        self.assertEqual(p.graph_key,q.graph_key)

    def test_embedded_test_only_dependency_and_dirty_rollback(self):
        self.plan("CnLaw/Core.lean")
        p=self.plan("CnLaw/TestDep.lean")
        self.assertEqual(p.affected_production,1)
        self.assertEqual([t.kind for t in p.tests],["embedded"])
        article=self.root/"CnLaw/Semantics/A.lean"
        original=article.read_text(encoding="utf-8")
        article.write_text(original.replace("CnLaw.TestDep","CnLaw.Other"),encoding="utf-8")
        old=self.plan("CnLaw/TestDep.lean")
        self.assertTrue(old.graph_reused)
        self.assertEqual(old.tests,[])
        new=self.plan("CnLaw/Other.lean")
        self.assertEqual([t.path for t in new.tests],["CnLaw/Semantics/A.lean"])
        self.assertEqual(new.graph_key,"dirty-local")
        article.write_text(original,encoding="utf-8")
        self.assertEqual(len(self.plan("CnLaw/TestDep.lean").tests),1)

    def test_committed_incremental_update(self):
        first=self.plan("CnLaw/Core.lean")
        write(self.root,"CnLaw/Semantics/B.lean","import CnLaw.Semantics.A\ndef b := a + 1\n")
        self.commit()
        p=self.plan("CnLaw/Semantics/B.lean",base=self.base)
        self.assertTrue(p.graph_reused)
        self.assertEqual(p.updated_paths,1)
        self.assertEqual(p.header_hits,0)
        self.assertNotEqual(p.graph_key,first.graph_key)
        self.assertEqual(self.plan("CnLaw/Core.lean").updated_paths,0)

    def test_delete_and_rename_fail_closed(self):
        self.plan("CnLaw/Core.lean")
        (self.root/"CnLaw/TestDep.lean").rename(self.root/"CnLaw/Renamed.lean")
        change=changed_paths(self.root,self.base)
        self.assertEqual(change,{"CnLaw/TestDep.lean","CnLaw/Renamed.lean"})
        q=self.plan("CnLaw/Renamed.lean",base=self.base)
        self.assertEqual(q.status,"full-required")
        self.assertIn("CnLaw/TestDep.lean",q.reasons)

    def test_registry_change_invalidates_graph(self):
        self.plan("CnLaw/Core.lean")
        write(self.root,"scripts/verification/audit_cases.json",'{"standalone":[]}\n')
        self.commit()
        q=self.plan("CnLaw/Core.lean")
        self.assertFalse(q.graph_reused)
        self.assertEqual(q.affected_production,3)

    def test_shared_scope_cap_does_not_materialize_all_consumers(self):
        with closing(sqlite3.connect(":memory:")) as db:
            graph=ImportGraph(db)
            for i in range(30):
                graph.replace(Node(f"CnLaw.N{i}",f"node{i}.lean","production"),
                              {"CnLaw.N0"} if i else set(),str(i))
            with self.assertRaises(ScopeTooBroad):
                graph.closure({"CnLaw.N0"},limit=5)
            self.assertEqual(graph.closure({"CnLaw.N29"},limit=5),{"CnLaw.N29"})

    def test_indexed_closure_and_maximal_targets_match_reference(self):
        rng=random.Random(2342)
        with closing(sqlite3.connect(":memory:")) as db:
            graph=ImportGraph(db)
            nodes=[f"CnLaw.N{i}" for i in range(60)]
            edges={(a,b) for i,a in enumerate(nodes) for b in nodes[i+1:] if rng.random()<.08}
            for node in nodes:
                graph.replace(Node(node,node+".lean","production"),
                              {a for a,b in edges if b==node},node)
            for seed in nodes[::4]:
                expected={seed}
                while True:
                    updated=expected|{b for a,b in edges if a in expected}
                    if updated==expected:break
                    expected=updated
                self.assertEqual(graph.closure({seed}),expected)
                targets,tests,count,reasons=graph.plan({seed+".lean"})
                self.assertFalse(reasons)
                self.assertFalse(tests)
                self.assertEqual(count,len(expected))
                self.assertTrue(expected<=graph.closure(targets,False))

    def test_chunked_cold_scan_matches_single_batch_and_counts_paths(self):
        from verification import affected_plan as planner
        with patch.object(planner, "REFRESH_PATH_BATCH", 1), patch.object(
                planner, "REFRESH_BYTE_BUDGET", 32):
            small = self.plan("CnLaw/Core.lean")
        separate = self.cache.with_name("comparison.sqlite")
        full = plan_affected(self.root, {"CnLaw/Core.lean"}, separate)
        self.assertEqual((small.targets,small.tests,small.affected_production,
                          small.updated_paths,small.header_hits),
                         (full.targets,full.tests,full.affected_production,
                          full.updated_paths,full.header_hits))
        self.assertGreater(small.updated_paths,1)
        self.assertTrue(self.plan("CnLaw/Core.lean").graph_reused)

    def test_dirty_file_change_during_plan_fails_closed_and_rolls_back(self):
        self.plan("CnLaw/Core.lean")
        article=self.root/"CnLaw/Semantics/A.lean"
        original=article.read_text(encoding="utf-8")
        article.write_text(original.replace("CnLaw.TestDep","CnLaw.Other"),encoding="utf-8")
        actual=ImportGraph.plan
        def mutate(graph,requested):
            result=actual(graph,requested)
            article.write_text(article.read_text(encoding="utf8")+"\n-- concurrent change\n",encoding="utf8")
            return result
        with patch.object(ImportGraph,"plan",mutate), self.assertRaisesRegex(ValueError,"source changed"):
            self.plan("CnLaw/Other.lean")
        article.write_text(original,encoding="utf8")
        self.assertEqual(len(self.plan("CnLaw/TestDep.lean").tests),1)

    def test_changed_path_cap_stops_stream_early(self):
        from verification import affected_plan as planner
        visited=[]
        def fake(*args):
            for i in range(100):
                visited.append(i)
                yield f"CnLaw/N{i}.lean"
        with patch.object(planner,"MAX_FOCUSED_NODES",3), patch.object(planner,"git_paths",fake):
            with self.assertRaises(ScopeTooBroad):
                planner.changed_paths(self.root,self.base)
        self.assertEqual(visited,list(range(4)))
        visited.clear()
        already={"CnLaw/X.lean","CnLaw/Y.lean","CnLaw/Z.lean"}
        with patch.object(planner,"MAX_FOCUSED_NODES",3), patch.object(planner,"git_paths",fake):
            with self.assertRaises(ScopeTooBroad):
                planner.changed_paths(self.root,self.base,into=already)
        self.assertEqual(visited,[0])

    def test_no_cache_uses_temporary_disk_database(self):
        from verification import affected_plan as planner
        actual=sqlite3.connect
        seen=[]
        def connect(path,*args,**kwargs):
            seen.append(Path(path))
            self.assertNotEqual(path,":memory:")
            return actual(path,*args,**kwargs)
        with patch.object(planner.sqlite3,"connect",connect):
            result=plan_affected(self.root,{"CnLaw/Core.lean"},None)
        self.assertEqual(result.status,"focused-advisory")
        self.assertEqual(len(seen),1)
        self.assertFalse(seen[0].exists())

    def test_large_committed_delta_can_rebuild_cold_without_large_set(self):
        from verification import affected_plan as planner
        self.plan("CnLaw/Core.lean")
        for name in ("Core","TestDep","Other"):
            with (self.root/f"CnLaw/{name}.lean").open("a",encoding="utf8") as handle:
                handle.write("-- changed\n")
        self.commit()
        with patch.object(planner,"MAX_FOCUSED_NODES",2):
            result=self.plan("CnLaw/Other.lean")
        self.assertEqual(result.status,"focused-advisory")
        self.assertFalse(result.graph_reused)
        self.assertEqual(result.updated_paths,5)

    def test_header_receipt_corruption_fails_closed_on_cold_refresh(self):
        self.plan("CnLaw/Core.lean")
        with closing(sqlite3.connect(self.cache)) as db, db:
            db.execute("DELETE FROM affected_snapshot")
            db.execute("UPDATE affected_headers SET receipt='corrupt'")
        with self.assertRaisesRegex(ValueError,"corrupt cached Lean header"):
            self.plan("CnLaw/Core.lean")
        # Reset and repair were in one transaction, including all node/edge writes.
        with closing(sqlite3.connect(self.cache)) as db:
            self.assertEqual(db.execute("SELECT count(*) FROM affected_nodes").fetchone()[0],6)

    def test_environment_change_during_cold_scan_never_commits(self):
        from verification import affected_plan as planner
        with patch.object(planner.PersistentHeaderCache,"environment_key",
                          side_effect=["before","after"]):
            with self.assertRaisesRegex(ValueError,"toolchain changed"):
                self.plan("CnLaw/Core.lean")
        with closing(sqlite3.connect(self.cache)) as db:
            self.assertEqual(db.execute("SELECT count(*) FROM affected_nodes").fetchone()[0],0)
            self.assertIsNone(db.execute("SELECT revision FROM affected_snapshot").fetchone())

    def test_support_marker_preserves_exact_first_line_contract(self):
        from verification.affected_plan import file_nodes
        path = "CnLaw/Semantics/Tests/Support.lean"
        write(self.root, path, "-- @audit-support\n")
        self.assertEqual(len(file_nodes(self.root, path, {})), 1)
        for invalid in (" -- @audit-support", "-- @audit-support "):
            with self.subTest(invalid=invalid):
                write(self.root, path, invalid + "\n")
                with self.assertRaisesRegex(ValueError, "Missing audit registration"):
                    file_nodes(self.root, path, {})

    def test_missing_provider_fails_closed(self):
        self.plan("CnLaw/Core.lean")
        write(self.root,"CnLaw/Semantics/B.lean","import CnLaw.DoesNotExist\n")
        q=self.plan("CnLaw/Semantics/B.lean")
        self.assertEqual(q.status,"full-required")
        self.assertIn("unresolved project import",q.reasons)

class PreflightScope(unittest.TestCase):
    def test_author_preflight_keeps_full_ci_and_runs_registered_replay(self):
        from verification import author_preflight as preflight
        from verification.affected_plan import Plan
        case="CnLaw/Local.lean"
        with tempfile.TemporaryDirectory() as temp:
            root=Path(temp)
            write(root,case,"def local := 1")
            replay="tests/semantics/Replay.lean"
            write(root,replay,"import CnLaw.Local")
            result=Plan("focused-advisory",[],["CnLaw.Downstream"],
                        [Node("test:"+replay,replay,"test",True)],2,"clean",True,4,1)
            with patch.object(preflight,"ROOT",root), patch.object(preflight,"baseline_sha",return_value="base"), \
                    patch("verification.affected_plan.plan_affected",return_value=result), \
                    patch.object(preflight,"test_imports",return_value=["CnLaw.Local"]), \
                    patch.object(preflight,"run") as run:
                self.assertEqual(preflight.main(["--affected",case]),0)
                self.assertIn(("lake","build","CnLaw.Local","CnLaw.Downstream"),
                              [call.args for call in run.call_args_list])
                self.assertIn(("lake","env","lean","--run",replay),
                              [call.args for call in run.call_args_list])

if __name__=="__main__":unittest.main()
