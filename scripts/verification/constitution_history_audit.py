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


HISTORY_SUPPORT = ("CnLaw.Generated.Corpus.Constitution", "CnLaw.Kernel.Syntax.Tree.Corpus",
                   "CnLaw.Kernel.Syntax.Tree.Audit", "CnLaw.Kernel.Syntax.Compiler.StaticRoster")


def render(modules: list[str], *, require_complete: bool = False) -> str:
    if not modules or len(set(modules)) != len(modules) or not all(map(valid_module_name, modules)):
        raise ValueError("expected distinct compiled source modules")
    imports = "".join(f"import {m}\n" for m in dict.fromkeys([*modules, *HISTORY_SUPPORT]))
    names = ",\n    ".join("`" + m for m in modules)
    # Focused diagnostics may deliberately select a subcorpus. The actual
    # repository-wide verifier must reject a missing whole document or edition.
    complete_gate = """
  unless !supportedEditions.isEmpty && decide supportedEditions.Nodup do
    throw (IO.userError "empty or duplicate authenticated edition roster")
  unless complete == supportedEditions.length do
    throw (IO.userError "incomplete authenticated whole-instrument coverage")
""" if require_complete else ""
    return imports + """
open CnLaw CnLaw.Syntax.Static CnLaw.Semantics.Constitution
open CnLaw.Generated.Corpus.Constitution

elab "historyArticles%" : term => do
  let modules : List Lean.Name := [
    """ + names + """]
  let type := Lean.mkApp3 (Lean.mkConst ``Article) (Lean.mkConst ``Edition)
    (Lean.mkConst ``Label) (Lean.mkConst ``Bindings)
  Lower.StaticRoster.expression type (some modules)

private def noteFailure {A : Type} (whereAt : String) (result : Except Failure A) : IO Unit :=
  match result with
  | .ok _ => pure ()
  | .error reason => IO.println s!"DIAGNOSTIC {whereAt}: {repr reason}"

private def diagnoseSelected {db : Registry Edition} {key : ProvisionId} (s : Selected db key) : IO Unit := do
  let context := s!"{key.key} edition={s.record.site.source.provision.edition}"
  if s.record.tree.index.nodes.any (·.row.grammar.address.isSome) then
    noteFailure (context ++ " locations") s.locations
  if s.record.tree.index.nodes.any (fun n => !n.row.grammar.details.syntaxCandidates.isEmpty) then
    noteFailure (context ++ " attachments") s.attachments
  for i in [:s.record.tree.index.nodes.size] do
    let some c := Cursor.at? s i | continue
    let row := c.node.row
    let token := String.ofList ((s.record.tree.index.text.toList.drop c.node.first).take (c.node.stop - c.node.first))
    let label := s!"{context} node={i} span={c.node.first}:{c.node.stop} names={repr row.names} text={token}"
    for (name,_) in row.grammar.segments do
      noteFailure (label ++ s!" segmented {name}") (s.term name)
    for reading in row.grammar.readings do
      noteFailure (label ++ " referent") (c.referents reading.key)
    for link in row.grammar.references do
      match link with
      | .exported name =>
        if let .error reason := c.resolve name then
          IO.println s!"DIAGNOSTIC {label} exported {name}: {repr reason} targets={repr ((db.targets key s.edition name).map fun (k,n) => (k.key,n.toString))}"
      | .descendant name target => noteFailure (label ++ s!" descendant {name}->{target}") (c.descendant name)
      | .alias name target _ =>
        match db.model key s.edition name with
        | .ok [_] => pure ()
        | .ok values => IO.println s!"DIAGNOSTIC {label} alias {name}->{target}: model count={values.length}"
        | .error issue =>
          IO.println s!"DIAGNOSTIC {label} alias {name}->{target}: model={repr issue}"
          match db.model key s.edition target with
          | .ok values => IO.println s!"DIAGNOSTIC {label} target {target}: model count={values.length} declarations={repr (values.map (·.declaration))}"
          | .error cause => IO.println s!"DIAGNOSTIC {label} target {target}: {repr cause}"
      | .alternatives _ | .inherited _ => noteFailure (label ++ " readingAnchor") c.readingAnchor
      | .temporalConcept name => noteFailure (label ++ s!" conceptIdentity {name}") c.conceptIdentity
      | .termAtType name => noteFailure (label ++ s!" typedTarget {name}") c.typedTarget
      | .term name => noteFailure (label ++ s!" termTarget {name}") c.termTarget
      | _ => pure ()

private def diagnoseArticle (article : Article Edition Label Bindings) (db : Registry Edition) : IO Unit := do
  match article.entries (fun key e => (db.reference e).bind (db.corpus key)) with
  | .error reason => IO.println s!"DIAGNOSTIC {article.name} entries: {repr reason}"
  | .ok entries =>
    for entry in entries do
      match entry.plan.get with
      | .error reason => IO.println s!"DIAGNOSTIC {article.name} key={entry.identity.key} plan: {repr reason}"
      | .ok plan =>
        for (edition,i) in article.domain.editions.zipIdx do
          if (article.activeSentences i).any (fun sentence => article.key sentence.owner == entry.identity) then
            let some ref := db.reference edition | continue
            noteFailure s!"{article.name} key={entry.identity.key} declared" (entry.declared edition)
            noteFailure s!"{article.name} key={entry.identity.key} treeAt" (plan.treeAt edition)
            match select db entry.identity (.unique edition ref) with
            | .error reason => IO.println s!"DIAGNOSTIC {article.name} key={entry.identity.key} select: {repr reason}"
            | .ok selected =>
              if let .error reason := selected.auditLocal then
                IO.println s!"DIAGNOSTIC {article.name} key={entry.identity.key} edition={selected.record.site.source.provision.edition} auditLocal: {repr reason}"
                diagnoseSelected selected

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
    if let .error reason := article.auditHistory db (fun selected => do
      let site := selected.record.site
      let (paragraph,sentence) ← match site.position.path with
        | [p] => pure (p,1)
        | [p,n] => pure (p,n)
        | _ => throw .wrongSource
      let expected := (numberedItemRanges selected.edition site.position.article).filter fun row =>
        match row.1 with
        | .sentence label ordinal _ => label == toString paragraph && ordinal == sentence
        | _ => false
      selected.auditNumberedRanges expected) then
      IO.println s!"{article.name}: {repr reason}"
      diagnoseArticle article db
      failed := failed + 1
  IO.println s!"articles={articles.length} editions={supportedEditions.length} wholeCorpusEditions={complete} failed={failed}"
  if failed != 0 then throw (IO.userError "incomplete history audit")
""" + complete_gate


def history_modules(root: Path = ROOT) -> list[str]:
    # One discovery scope for both the actual renderer and focused build.
    return [m for m in formalized_modules(root) if m.startswith("CnLaw.Semantics.Constitution.")]


def build_targets(root: Path = ROOT) -> list[str]:
    modules = history_modules(root)
    if not modules or len(set(modules)) != len(modules) or not all(map(valid_module_name, modules)):
        raise ValueError("expected distinct compiled source modules")
    return list(dict.fromkeys([*modules, *HISTORY_SUPPORT]))


def render_repository(root: Path = ROOT) -> str:
    return render(history_modules(root), require_complete=True)


if __name__ == "__main__":
    sys.stdout.buffer.write(render_repository().encode())
