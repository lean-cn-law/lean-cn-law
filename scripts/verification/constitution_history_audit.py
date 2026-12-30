"""Emit a Lean --run driver for one cross-article, all-edition registry audit.

Run after compiling the numbered modules and Constitution.History. Write stdout
to a temporary .lean file and use the project's normal Lean environment.
No source commands are parsed, copied or re-elaborated by this driver.
"""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from lean_module_path import module_name_for_path, valid_module_name


def render(modules: list[str]) -> str:
    if not modules or len(set(modules)) != len(modules) or not all(map(valid_module_name, modules)):
        raise ValueError("expected distinct numbered article modules")
    imports = "".join(f"import {m}\n" for m in modules)
    names = ",\n    ".join("`" + m for m in modules)
    return imports + """import CnLaw.Semantics.Constitution.History

open CnLaw CnLaw.Syntax.Static CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.History

elab "historyArticles%" : term => do
  let env ← Lean.getEnv
  let modules : List Lean.Name := [
    """ + names + """]
  let mut articles := #[]
  for m in modules do
    let some i := env.getModuleIdx? m | throwError "Missing module {m}"
    let #[decl] := Lower.staticArticleTag.ext.getModuleEntries env i
      | throwError "Expected exactly one compiled article in {m}"
    articles := articles.push (Lean.mkConst decl)
  let some first := articles[0]? | throwError "Empty history registry"
  let type ← Lean.Meta.inferType first
  Lean.Meta.mkListLit type articles.toList

def main : IO Unit := do
  let articles : List (Article Edition Label Bindings) := historyArticles%
  unless supportedEditions.all (articleOrdinals.editions.contains ·) do
    throw (IO.userError "archive references unregistered editions")
  for article in articles do
    if article.sentences.isEmpty || article.domain.editions != articleOrdinals.editions then
      throw (IO.userError s!"{article.name}: empty article or incomplete edition domain")
  let .ok db := registryFor articles | throw (IO.userError "invalid joint registry")
  let mut failed := 0
  for article in articles do
    if let .error reason := article.auditHistory db then
      IO.println s!"{article.name}: {repr reason}"
      failed := failed + 1
  IO.println s!"articles={articles.length} editions={supportedEditions.length} failed={failed}"
  if failed != 0 then throw (IO.userError "incomplete history audit")
"""


def render_repository() -> str:
    base = ROOT / "CnLaw/Semantics/Constitution"
    paths = sorted(base.rglob("[0-9][0-9][0-9]-*.lean"))
    if len({p.name[:3] for p in paths}) != len(paths):
        raise ValueError("duplicate authored article number")
    # The preamble is a single unnumbered author, never article 000.
    preamble = base / "Preamble.lean"
    if preamble.is_file():
        paths.insert(0, preamble)
    return render([module_name_for_path(p.relative_to(ROOT)) for p in paths])


if __name__ == "__main__":
    sys.stdout.buffer.write(render_repository().encode())
