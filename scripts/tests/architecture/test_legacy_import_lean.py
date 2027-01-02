"""Regression for actual Lean local Git baseline verification (requires compiled Conformance)."""
import json,os,sys,tempfile,subprocess,unittest
from pathlib import Path
ROOT=Path(__file__).resolve().parents[3]
sys.path.insert(0,str(ROOT/"scripts"))
from legacy_import_baseline import trusted_context

class LegacyImportProof(unittest.TestCase):
    def test_actual_lean_baseline_binding(self):
        with tempfile.TemporaryDirectory() as folder:
            root=Path(folder)
            def git(*args):
                return subprocess.check_output(["git","-C",str(root),*args],text=True).strip()
            git("init","-q");git("config","user.name","Fixture");git("config","user.email","fixture@example.invalid")
            for path,text in {
                "CnLaw/Semantics/Old.lean":"import CnLaw.Kernel.X\nimport CnLaw.Kernel.Y\n",
                "CnLaw/Semantics/Changed.lean":"import CnLaw.Kernel.X\n",
                "CnLaw/Kernel/X.lean":"import Lean\n",
                "CnLaw/Kernel/Y.lean":"deprecated_module \"already deprecated\"\n",
                "CnLaw/Kernel/Z.lean":"import Lean\n",
                "CnLaw/Semantics/ExistingFamily.lean":"import Lean\n",
            }.items():
                file=root/path;file.parent.mkdir(parents=True,exist_ok=True);file.write_bytes(text.encode())
            git("add",".");git("commit","-qm","base")
            base=git("rev-parse","HEAD")
            git("remote","add","origin","https://github.com/lean-cn-law/lean-cn-law.git")
            git("update-ref","refs/remotes/origin/main",base)
            (root/"CnLaw/Kernel/X.lean").write_bytes(b'deprecated_module "new transition"\n')
            (root/"CnLaw/Semantics/New.lean").write_bytes(b'import CnLaw.Kernel.X\n')
            (root/"CnLaw/Semantics/Changed.lean").write_bytes(b'import CnLaw.Kernel.X\n-- changed commit\n')
            (root/"CnLaw/Semantics/NewFamily.lean").write_bytes(b'import Lean\n')
            git("add",".");git("commit","-qm","candidate")
            # Even restoring the old bytes in a regression checkout must not
            # hide the committed candidate's modified importer.
            (root/"CnLaw/Semantics/Changed.lean").write_bytes(b'import CnLaw.Kernel.X\n')
            ctx=trusted_context(root)
            self.assertIsNotNone(ctx)
            q=lambda x:json.dumps(x,ensure_ascii=False)
            fields=", ".join(f"{k} := {q(v)}" for k,v in ctx.items())
            source=f"""import CnLawNormVerify.Conformance
def baselineTest : LegacyImportBaseline := {{ {fields} }}
#eval do
  let source := {q(root.as_posix())}
  let check (b : LegacyImportBaseline) (owner dep : Lean.Name) (expected : Bool) := do
    let r ← b.verifiedImport source owner dep
    unless r.isSome == expected do throw (IO.userError s!"unexpected baseline result: {{owner}} / {{dep}} expected {{expected}}, got {{r}}")
  check baselineTest `CnLaw.Semantics.Old `CnLaw.Kernel.X true
  check baselineTest `CnLaw.Semantics.Old `CnLaw.Kernel.Y false
  check baselineTest `CnLaw.Semantics.Old `CnLaw.Kernel.Z false
  check baselineTest `CnLaw.Semantics.New `CnLaw.Kernel.X false
  check baselineTest `CnLaw.Semantics.Changed `CnLaw.Kernel.X false
  check {{ baselineTest with base := baselineTest.candidate }} `CnLaw.Semantics.Old `CnLaw.Kernel.X false
  check {{ baselineTest with base := {q("0"*40)} }} `CnLaw.Semantics.Old `CnLaw.Kernel.X false
  let checkSource (b : LegacyImportBaseline) (owner family : Lean.Name) (expected : Bool) := do
    let r ← b.verifiedPreFamilySource source owner family
    unless r.isSome == expected do throw (IO.userError s!"unexpected source transition: {{owner}} / {{family}} expected {{expected}}, got {{r}}")
  checkSource baselineTest `CnLaw.Semantics.Old `CnLaw.Semantics.NewFamily true
  checkSource baselineTest `CnLaw.Semantics.Old `CnLaw.Semantics.ExistingFamily false
  checkSource baselineTest `CnLaw.Semantics.Old `CnLaw.Semantics.MissingFamily false
  checkSource baselineTest `CnLaw.Semantics.Old `CnLaw.Semantics.Old false
  checkSource baselineTest `CnLaw.Semantics.New `CnLaw.Semantics.NewFamily false
  checkSource baselineTest `CnLaw.Semantics.Changed `CnLaw.Semantics.NewFamily false
  checkSource {{ baselineTest with base := baselineTest.candidate }} `CnLaw.Semantics.Old `CnLaw.Semantics.NewFamily false
  checkSource {{ baselineTest with base := {q("0"*40)} }} `CnLaw.Semantics.Old `CnLaw.Semantics.NewFamily false
  IO.FS.writeFile (System.FilePath.mk source / "CnLaw/Semantics/NewFamily.lean") "-- changed\\n"
  checkSource baselineTest `CnLaw.Semantics.Old `CnLaw.Semantics.NewFamily false
  IO.FS.writeFile (System.FilePath.mk source / "CnLaw/Semantics/NewFamily.lean") "import Lean\\n"
  IO.FS.writeFile (System.FilePath.mk source / "CnLaw/Semantics/Old.lean") "import CnLaw.Kernel.X\\n-- modified\\n"
  check baselineTest `CnLaw.Semantics.Old `CnLaw.Kernel.X false
  checkSource baselineTest `CnLaw.Semantics.Old `CnLaw.Semantics.NewFamily false
"""
            # The local Git fixture exercises the actual CI pin checks too.
            # No real production environment values are modified.
            env = {**os.environ, "GITHUB_ACTIONS": "true",
                   "GITHUB_REPOSITORY": "lean-cn-law/lean-cn-law",
                   "GITHUB_WORKSPACE": root.as_posix(),
                   "GITHUB_SHA": ctx["candidate"],
                   "CNLAW_CI_TRUSTED_BASE_SHA": ctx["base"]}
            subprocess.run(["lake","env","lean","--stdin"],cwd=ROOT,input=source,
                           encoding="utf-8",check=True,env=env)
            # Keep the exact same candidate and old importer, but advance
            # the protected official ref independently. The selected base
            # remains the unique real common ancestor, not the new tip.
            (root/"CnLaw/Semantics/Old.lean").write_bytes(b"import CnLaw.Kernel.X\nimport CnLaw.Kernel.Y\n")
            tip=git("commit-tree",git("rev-parse",base+"^{tree}"),"-p",base,"-m","main advanced")
            git("update-ref","refs/remotes/origin/main",tip)
            self.assertEqual(git("merge-base","--all","refs/remotes/origin/main",ctx["candidate"]),base)
            self.assertEqual(git("rev-parse","--is-shallow-repository"),"false")
            manual={**env,"GITHUB_EVENT_NAME":"workflow_dispatch","GITHUB_REF":"refs/heads/draft"}
            subprocess.run(["lake","env","lean","--stdin"],cwd=ROOT,input=source,
                           encoding="utf-8",check=True,env=manual)
if __name__=="__main__":unittest.main()
