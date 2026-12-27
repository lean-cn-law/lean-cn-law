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
