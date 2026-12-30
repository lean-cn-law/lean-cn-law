"""Emit a Lean --run driver for one cross-article, all-edition registry audit.

Run after compiling the discovered source declarations and independent source archive. Write stdout
to a temporary .lean file and use the project's normal Lean environment.
No source commands are parsed, copied or re-elaborated by this driver.
"""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from lean_module_path import valid_module_name
from verification.check_architecture_imports import formalized_modules


def render(modules: list[str]) -> str:
    if not modules or len(set(modules)) != len(modules) or not all(map(valid_module_name, modules)):
        raise ValueError("expected distinct compiled source modules")
    imports = "".join(f"import {m}\n" for m in modules)
    names = ",\n    ".join("`" + m for m in modules)
    return imports + """import CnLaw.Generated.Corpus.Constitution
import CnLaw.Kernel.Syntax.Tree.Corpus
import CnLaw.Kernel.Syntax.Tree.Audit
import CnLaw.Kernel.Syntax.Compiler.StaticRoster

open CnLaw CnLaw.Syntax.Static CnLaw.Semantics.Constitution
open CnLaw.Generated.Corpus.Constitution

elab "historyArticles%" : term => do
  let modules : List Lean.Name := [
    """ + names + """]
  let type := Lean.mkApp3 (Lean.mkConst ``Article) (Lean.mkConst ``Edition)
    (Lean.mkConst ``Label) (Lean.mkConst ``Bindings)
  Lower.StaticRoster.expression type (some modules)

def main : IO Unit := do
  let articles : List (Article Edition Label Bindings) := historyArticles%
  let supportedEditions := archive.editions
  unless supportedEditions.all (articleOrdinals.editions.contains ·) do
    throw (IO.userError "archive references unregistered editions")
  for article in articles do
    if article.sentences.isEmpty || article.domain.editions != articleOrdinals.editions then
      throw (IO.userError s!"{article.name}: empty article or incomplete edition domain")
  let .ok db := Corpus.registryFor archive articlePreparedWindows.referenceFor? articles
    | throw (IO.userError "invalid joint registry")
  let mut complete := 0
  for e in supportedEditions do
    unless Corpus.coversRegistered archive articles e do
      throw (IO.userError "incomplete or duplicate authenticated physical document coverage")
    if Corpus.coversEdition archive articles e then complete := complete + 1
  let mut failed := 0
  for article in articles do
    if let .error reason := article.auditHistory db then
      IO.println s!"{article.name}: {repr reason}"
      failed := failed + 1
  IO.println s!"articles={articles.length} editions={supportedEditions.length} wholeCorpusEditions={complete} failed={failed}"
  if failed != 0 then throw (IO.userError "incomplete history audit")
"""


def render_repository() -> str:
    # The existing source inspection detects author declarations; the compiled
    # tagged values determine actual law, edition, document and paragraph.
    # Physical numeric filenames are not legal article identities.
    modules = [m for m in formalized_modules(ROOT)
               if m.startswith("CnLaw.Semantics.Constitution.")]
    return render(modules)


if __name__ == "__main__":
    sys.stdout.buffer.write(render_repository().encode())
