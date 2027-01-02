-- @audit-support
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Kernel.Syntax.Tree.Nominal

open CnLaw.Semantics.Constitution.Tests.Sources

/-! Test inputs are keyed by the selected source occurrences. The condition
    interpreter owns grouping, negation, exceptions and evaluation. -/
namespace CnLaw.Semantics.Constitution.Tests.ScopeEvidence
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Organization CnLaw.Objects

abbrev SourceArticle := Article Edition Label Bindings

/-- Bind one observation per actual plan input. Refuse missing or extra keys,
including a sibling's keys when both observations have the same status. -/
def observe (plan : CompiledCondition Facts) (force : FactStatus)
    (values : List (Lean.Name × FactStatus)) : Option FactStatus := do
  guard (values.map Prod.fst == plan.inputs)
  return force.and (plan.evaluate fun name => (values.lookup name).getD .undetermined)

def conditions (article : SourceArticle) (owner anchor : Lean.Name)
    (epoch : Edition := .amended2018) : Option (CompiledCondition Facts) := do
  let db ← (HistoricalCorpus.registryFor [article]).toOption
  let s ← (db.atEdition (article.key owner) epoch).toOption
  (interpret (← (query s anchor).toOption)).toOption

/-- Read the input identities from this edition before supplying case facts. -/
def assess (article : SourceArticle) (owner anchor : Lean.Name)
    (force : FactStatus) (fact : Lean.Name → ObjectId → FactStatus)
    (others : List SourceArticle := []) (epoch : Edition := .amended2018) :
    Except ConditionError FactStatus := do
  let .ok db := HistoricalCorpus.registryFor (article :: others) | throw .invalidScope
  let .ok s := db.atEdition (article.key owner) epoch | throw .invalidScope
  let .ok h := query s anchor | throw .missingRoot
  let plan ← interpret h
  let entries ← plan.inputs.mapM fun k => do
    let .ok head := query s k | throw (.unresolvedInput k)
    unless h.node.start ≤ head.id && head.id ≤ h.id do throw .invalidScope
    let some id := head.cursor.identity.orElse (fun _ => head.cursor.objectId.toOption)
      | throw (.unresolvedInput k)
    return (k, fact k id)
  let some value := observe plan force entries | throw .invalidScope
  return value

/-- Supply a case observation for each atomic nominal condition using the
actual source head and its local lexical qualifications. No evidence is shared
between neighboring conditions, even when the heads have the same spelling. -/
def qualified {db : Registry Edition} {key : ProvisionId} {s : Selected db key}
    {name : Lean.Name} (h : Hit s name) (force : FactStatus)
    (fact : ObjectId → ObjectId → FactStatus) : Option FactStatus := do
  let plan ← (interpret h).toOption
  let entries ← plan.inputs.mapM fun slot => do
    let head := (← (query s slot).toOption).cursor
    let id ← head.identity
    let [(container,last)] := s.record.tree.index.nodes.toList.zipIdx.filter
      (fun item => item.1.row.input == some slot) | none
    guard (h.node.start ≤ container.start && container.start ≤ head.id && head.id < last && last ≤ h.id)
    let mut seen := []
    for i in [container.start:last] do
      let c ← Cursor.at? s i
      if i == head.id || !c.node.children.isEmpty || c.node.row.names.isEmpty then continue
      let facet ← c.identity
      seen := fact id facet :: seen
    let first :: rest := seen.reverse | none
    return (slot, ConditionGrouping.all.evaluate first rest)
  observe plan force entries

/-- Keep source order when comparing independent National classifications.
Read each sentence only once, including sentences with multiple modalities. -/
def modalities (article : SourceArticle) (epoch : Edition)
    (parts : List (Lean.Name × List Lean.Name)) : Option (List NKind) := do
  let db ← (HistoricalCorpus.registryFor [article]).toOption
  let groups ← parts.mapM fun (owner,names) => do
    let s ← (db.atEdition (article.key owner) epoch).toOption
    names.mapM fun name => do
      let hit ← (query s (owner ++ name)).toOption
      hit.cursor.modality
  return groups.flatten

end CnLaw.Semantics.Constitution.Tests.ScopeEvidence
