import CnLaw.Kernel.Syntax.Compiler.StaticRoster
import CnLawNormVerify.StaticPositions
import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Tree.Powers
import CnLawNormVerify.Comparison
import Lean.Meta.Eval

open Lean CnLaw CnLaw.LawSource CnLaw.LegalModel CnLaw.Syntax

namespace CnLawNormVerify

open CnLaw.Syntax.Static CnLawNormVerify.StaticPositions

/-- The coordinates belong to the typed article expression. They never
serve as legal identities and are not emitted into the author module. -/
private abbrev Slot := Nat × Nat × Nat

private def literalList (e : Expr) : Array Expr := Id.run do
  let mut rest := e.consumeMData
  let mut result := #[]
  while rest.isAppOf ``List.cons do
    result := result.push rest.getAppArgs[1]!
    rest := rest.getAppArgs[2]!.consumeMData
  return if rest.isAppOf ``List.nil then result else #[]

/-- Inspect only the direct argument of a typed encoding in the row's value
list. Do not search arbitrary subexpressions for constructor names. -/
private def candidates (modules : Std.HashSet String) (body : Expr) :
    MetaM (Std.HashMap Slot Name) := do
  let env ← getEnv
  let mut found := {}
  unless body.isAppOf ``Article.mk do return found
  let sentences := literalList body.getAppArgs[7]!
  for si in [:sentences.size] do
    let sentence := sentences[si]!.consumeMData
    unless sentence.isAppOf ``Sentence.mk do continue
    let rows := literalList sentence.getAppArgs[7]!
    for ri in [:rows.size] do
      let timed := rows[ri]!.consumeMData
      let timed ← if timed.isLet then Meta.whnf timed else pure timed
      unless timed.isAppOf ``TimedRow.mk do continue
      let row := timed.getAppArgs[2]!.consumeMData
      unless row.isAppOf ``Row.mk do continue
      let value := row.getAppArgs[5]!.consumeMData
      unless value.isAppOf ``Option.some do continue
      let fields := literalList value.appArg!
      for vi in [:fields.size] do
        let field := fields[vi]!.consumeMData
        unless field.isAppOf ``Encode.encode do continue
        let some typeName := field.getAppArgs[0]!.constName? | continue
        let some idx := env.getModuleIdxFor? typeName | continue
        unless modules.contains env.header.moduleNames[idx]!.toString &&
          (actionTypeTag.hasTag env typeName || nonActionTypeTag.hasTag env typeName) do continue
        let some ctor := (← Meta.whnf field.appArg!).getAppFn.constName? | continue
        let some (.ctorInfo info) := env.find? ctor | continue
        if info.induct == typeName then found := found.insert (si,ri,vi) ctor
  return found

/-- Carry original row indices through exactly the same window and parent
selection. An inactive branch cannot lend a same-spelled terminal to a
different edition. This pass runs only for audited enumeration candidates. -/
private def activeSlots (si ordinal : Nat) (sentence : Sentence Label Bindings)
    (tree : Prepared Label Bindings) : Except Failure (Array Slot) := do
  let indexed : List (TimedRow Label Nat) := sentence.rows.zipIdx.map fun (entry,i) =>
    {entry with row := {entry.row with value := some i}}
  let active ← realize indexed ordinal
  unless active.length == tree.rows.length do throw .invalidTree
  let mut result := #[]
  for (row, marker) in tree.rows.zip active do
    let .token word := row.shape | continue
    let some ri := marker.value | throw .invalidTree
    let some values := row.value | continue
    if word.isEmpty then continue
    for (value,vi) in values.zipIdx do
      let some name := value.declaration | continue
      unless row.names.contains name && (value.identity.isSome ||
          value.referent.isSome || value.meaning.isSome) do continue
      result := result.push (si,ri,vi)
  return result

private def slotPositions {E : Type} (a : Article E Label Bindings)
    (family : CnLaw.Edition.Family E) := collect activeSlots a family

unsafe def checkedRetainedConstructors (typeModules : Std.HashSet String)
    (structures : List NormSemanticsPilot.SourceStructure)
    (sources : List NormSemanticsPilot.CompleteSourceEvidence) : MetaM (Std.HashSet Name) := do
  let env ← getEnv
  let families ← indexedFamilies env
  let mut result := {}
  for i in [:env.header.moduleNames.size] do
    Core.checkSystem "checkedRetainedConstructors"
    for decl in Lower.StaticRoster.moduleArticles env i do
      unless Lower.StaticRoster.canonicalArticle env decl do continue
      let info ← getConstInfo decl
      let some body := info.value? | continue
      let fields ← candidates typeModules body.consumeMData
      if fields.isEmpty then continue
      let some edition := info.type.getAppArgs[0]? | continue
      let #[family] := families.getD edition #[] | continue
      let expr ← Meta.mkAppM ``slotPositions #[mkConst decl,mkConst family]
      let .ok rows ← Meta.evalExpr (Except Failure (Array (Position (Array Slot))))
        (← Meta.inferType expr) expr | continue
      for row in rows do
        let some full := NormSemanticsPilot.verifiedCompleteSource? row.source structures sources
          | continue
        unless !row.source.quotation.isEmpty &&
            (full.quotation == row.source.quotation ||
             full.quotation.replace "\n" "" == row.source.quotation) do continue
        for slot in row.pieces do
          if let some ctor := fields[slot]? then result := result.insert ctor
  return result

/-- A selected enumeration must be the complete pinned paragraph. Require
the original sentence index, contiguous item addresses and their governing
power; callers inspect each action and its arguments through PowerItem.action. -/
def checkedNumberedItems? {E : Type} {db : Registry E} {key : ProvisionId}
    {s : Selected db key} (list : Cursor s)
    (structures : List NormSemanticsPilot.SourceStructure)
    (sources : List NormSemanticsPilot.CompleteSourceEvidence) :
    Option (List (PowerItem s)) := do
  let site := s.record.site
  let .paragraph label := site.address | none
  let paragraph ← label.toNat?
  let ordinal ← match site.position.path with
    | [p,n] => if p == paragraph then some n else none
    | [p] => if p == paragraph then some 1 else none
    | _ => none
  let ref := site.source.provision
  let [outline] := structures.filter fun row =>
    ref.law == .registered row.reference.instrument && ref.edition == row.reference.key
    | none
  -- The selected archive has its own verified pin. The national skeleton
  -- and the history archive can serialize the same provision differently.
  -- Verify the national digest against its own pin, then join on the exact
  -- provision, complete print and ordered item paths.
  let [sec] := outline.statute.sections.filter (·.articleId == ref.article) | none
  let full ← NormSemanticsPilot.verifiedCompleteSource? site.source [outline] sources
  guard (!site.source.quotation.isEmpty && (full.quotation == site.source.quotation ||
    full.quotation.replace "\n" "" == site.source.quotation))
  let children ← list.children
  guard (!children.isEmpty)
  let paths := sec.childPaths.filter fun path => path.head? == some paragraph && path.length == 2
  guard (paths == (List.range children.length).map fun i => [paragraph,i+1])
  children.zipIdx.mapM fun (child,i) => do
    let address := ArticlePosition.sentence label ordinal [i+1]
    guard (child.node.row.grammar.address == some address)
    let power ← (list.powerItem address).toOption
    guard power.subject.isSome
    return power

end CnLawNormVerify
