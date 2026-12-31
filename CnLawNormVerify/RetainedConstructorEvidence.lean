import CnLaw.Kernel.Syntax.Compiler.StaticRoster
import CnLawNormVerify.StaticPositions
import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Tree.Powers
import CnLawNormVerify.Comparison
import Lean.Meta.Eval

open Lean CnLaw CnLaw.LawSource CnLaw.LegalModel CnLaw.Syntax

namespace CnLawNormVerify

open CnLaw.Syntax.Static CnLawNormVerify.StaticPositions

/-- Read a reified list without evaluating its elements. -/
private def literalList (e : Expr) : Array Expr := Id.run do
  let mut rest := e.consumeMData
  let mut result := #[]
  while rest.isAppOf ``List.cons do
    result := result.push rest.getAppArgs[1]!
    rest := rest.getAppArgs[2]!.consumeMData
  return if rest.isAppOf ``List.nil then result else #[]

/-- Only inspect the sparse metadata before preparing the canonical article.
Do not unfold the article or visit historical trees without any origins. -/
private def hasConstructorOrigins (body : Expr) : Bool := Id.run do
  let body := body.consumeMData
  unless body.isAppOfArity ``Artifact.ArticleData.toArticle 3 do return false
  let data := body.getAppArgs[1]!.consumeMData
  unless data.isAppOfArity ``Artifact.ArticleData.mk 5 do return false
  let sentences := literalList data.getAppArgs[3]!
  return sentences.any fun sentence =>
    let s := sentence.consumeMData
    s.isAppOfArity ``Sentence.mk 11 && s.getAppArgs[10]!.consumeMData.isAppOf ``List.cons

private structure SelectedConstructor where
  ctor : Name
  binding : SourcePayloadBinding

/-- Carry raw source row indices through the same selected window and parent
selection. Only an active actual lexical occurrence with the matching named
binding can provide retained constructor evidence. No identity reverse lookup. -/
private def activeConstructors (_si ordinal : Nat) (sentence : Sentence Label Bindings)
    (tree : Prepared Label Bindings) : Except Failure (Array SelectedConstructor) := do
  if sentence.constructorOrigins.isEmpty then return #[]
  let mut origins : Std.HashMap Nat (List ConstructorOrigin) := {}
  for origin in sentence.constructorOrigins do
    unless origin.rowIndex < sentence.rows.length &&
        !origin.field.isAnonymous && !origin.ctor.isAnonymous do throw .invalidTree
    let entries := origins.getD origin.rowIndex []
    if entries.any (·.field == origin.field) then throw .conflict
    origins := origins.insert origin.rowIndex (origin :: entries)
  let indexed : List (TimedRow Label Nat) := sentence.rows.zipIdx.map fun (entry,i) =>
    {entry with row := {entry.row with value := some i}}
  let active ← realize indexed ordinal
  unless active.length == tree.rows.length do throw .invalidTree
  let mut result := #[]
  for (row, marker) in tree.rows.zip active do
    let .token word := row.shape | continue
    let some ri := marker.value | throw .invalidTree
    if word.isEmpty then continue
    for origin in origins.getD ri [] do
      let some values := row.value | throw .wrongSource
      let [binding] := values.filter (·.declaration == some origin.field) | throw .wrongSource
      unless row.names.contains origin.field && binding.identity.isSome do throw .wrongSource
      result := result.push ⟨origin.ctor,binding⟩
  return result

private def slotPositions {E : Type} (a : Article E Label Bindings)
    (family : CnLaw.Edition.Family E) := collect activeConstructors a family

/-- Authenticate the expressly retained constructor against its real inductive
type and the same typed Encode instance used by the closed compiler. -/
private def checkedConstructor (modules : Std.HashSet String) (value : SelectedConstructor) : MetaM Bool := do
  let env ← getEnv
  let some (.ctorInfo info) := env.find? value.ctor | return false
  unless info.numFields == 0 && info.numParams == 0 do return false
  let ty := info.induct
  let some idx := env.getModuleIdxFor? ty | return false
  unless modules.contains env.header.moduleNames[idx]!.toString && modelTag.hasTag env ty &&
      (actionTypeTag.hasTag env ty || nonActionTypeTag.hasTag env ty) do return false
  let some field := value.binding.declaration | return false
  try
    let encoded ← Meta.mkAppM ``Encode.encode #[toExpr field,mkConst value.ctor]
    Meta.isDefEq encoded (toExpr value.binding)
  catch _ => return false

unsafe def checkedRetainedConstructors (typeModules : Std.HashSet String)
    (structures : List NormSemanticsPilot.SourceStructure)
    (sources : List NormSemanticsPilot.CompleteSourceEvidence) : MetaM (Std.HashSet Name) := do
  let env ← getEnv
  let families ← indexedFamilies env
  let mut result := {}
  for i in [:env.header.moduleNames.size] do
    Core.checkSystem "checkedRetainedConstructors"
    for decl in Lower.StaticRoster.moduleArticles env i do
      let info ← getConstInfo decl
      let some body := info.value? | continue
      unless hasConstructorOrigins body && Lower.StaticRoster.canonicalArticle env decl do continue
      let some edition := info.type.getAppArgs[0]? | continue
      let #[family] := families.getD edition #[] | continue
      let expr ← Meta.mkAppM ``slotPositions #[mkConst decl,mkConst family]
      let .ok rows ← Meta.evalExpr (Except Failure (Array (Position (Array SelectedConstructor))))
        (← Meta.inferType expr) expr | continue
      for row in rows do
        let some full := NormSemanticsPilot.verifiedCompleteSource? row.source structures sources
          | continue
        unless !row.source.quotation.isEmpty &&
            (full.quotation == row.source.quotation ||
             full.quotation.replace "\n" "" == row.source.quotation) do continue
        for value in row.pieces do
          if ← checkedConstructor typeModules value then result := result.insert value.ctor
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
