-- @audit-support
import CnLaw.Kernel.Syntax.Tree.Relation
import CnLaw.Kernel.Syntax.Tree.Quantity
import CnLaw.Kernel.Entity.RelationEvidence
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

namespace CnLaw.Semantics.Constitution.Tests.InstitutionEvidence
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.Organization CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution.Tests.Sources

variable {db : Registry Edition} {k : ProvisionId} {s : Selected db k}

def loc (source : Selected db k) (name : Lean.Name) : Option (Cursor source) := do
  return (← (query source name).toOption).cursor

def atomAt (c : Cursor s) : Option SourcePayloadBinding := do
  let h ← c.nominalHead.toOption
  let terms := h.node.row.grammar.references.filterMap fun link =>
    match link with | .exported term => some term | _ => none
  match terms with
  | [] => h.binding
  | [term] =>
    let origin ← (h.resolve term).toOption
    let target ← origin.origin.binding
    if let some localValue := h.binding then
      guard (localValue.identity == target.identity && localValue.referent == target.referent)
    return target
  | _ => none

def refAt (c : Cursor s) : Option ObjectRef := do
  (← c.nominalHead.toOption).objectReference.toOption

-- This is the explicit system used by the administrative-division examples,
-- not a general or default classification system in the kernel.
def administrativeDivisionSystem : ObjectId := ⟨"cn.classification.administrative-division"⟩

def categoryAt (system : ObjectId) (c : Cursor s) : Option ObjectId := do
  (← c.nominalHead.toOption).categoryKeyFor system |>.toOption

def idAt (c : Cursor s) : Option ObjectId := do
  let .object id ← refAt c | none
  return id

def pieces (c : Cursor s) := (c.projectedGroup.map (·.members)).getD [c]

def qualifier (c : Cursor s) (r : UD.DepRel) : Option (Cursor s) :=
  (c.nominalModifier r).toOption.join

def several (c : Cursor s) : Bool :=
  c.indefiniteMeasure.toOption.join.any fun m => m.cardinality == .unspecified && m.measure == .count && m.number.id != m.unit.id

def stated (source : Selected db k) : LegalModel.ConceptReading :=
  { source := source.record.site.source, methods := [.literal],
    conclusion := "按所选原文核对机关关系。", scopeNote := "不推定具体机关或行为存在。" }

def changedLabel (c : Cursor s) (alter : Label → Label)
    (check : {db' : Registry Edition} → Selected db' k → Option Bool) : Option Bool := do
  let rows := s.record.tree.rows.zipIdx.map fun (row,i) =>
    if i == c.id then {row with grammar := alter row.grammar} else row
  let tree ← certify rows
  guard (tree.index.text == s.record.tree.index.text && !validate s s.record.site rows)
  let alt (id : ProvisionId) (e : Edition) : Except Failure (CnLaw.Syntax.Static.Record Label Bindings) :=
    if id == k && e == s.edition then .ok ⟨s.record.site,tree⟩ else db.record id e
  let edited : Registry Edition := { db with record := alt }
  let selected ← (edited.atEdition k s.edition).toOption
  return check selected != some true

/-- Shared test projections for explicit selected sources and case-specific observations.
No author/model data or independent expected rows are produced here. -/
def selectedParticipationRows (inputs : List (Article Edition Label Bindings)) (expectedActor : ObjectId)
    (article : Article Edition Label Bindings) (e : Edition) (owner : Lean.Name)
    (actions : List Lean.Name) : Option (List (NKind × ObjectId × ObjectId × List ObjectId)) := do
  let db ← (HistoricalCorpus.registryFor inputs).toOption
  let s ← (db.atEdition (article.key owner) e).toOption
  let rows ← actions.mapM fun name => do
    let hit ← (query s name).toOption
    let frame ← hit.cursor.predication.toOption
    let kind ← frame.modality
    let keys ← (frame.participationDemands (0 : Nat)).toOption
    keys.mapM fun k => do
      let .participation p := k.role | none
      guard (p.subject.identity == .object expectedActor && p.predicate.occurrence == hit.id && k.site == s.record.site)
      return (kind,← p.predicate.identity,p.target.identity,p.qualifiers.map (·.identity))
  return rows.flatten
def observedParticipationRows (inputs : List (Article Edition Label Bindings))
    (article : Article Edition Label Bindings) (e : Edition) (owner : Lean.Name)
    (actions : List Lean.Name) (scope : FactStatus) (actor : ObjectId) (performed : ObjectId → ObjectId → FactStatus)
    (facet : ObjectId → ObjectId → ObjectId → FactStatus) (onlyActor : Bool := false) :
    Option (List (ObjectId × ObjectId × FactStatus)) := do
  let db ← (HistoricalCorpus.registryFor inputs).toOption
  let s ← (db.atEdition (article.key owner) e).toOption
  let groups ← actions.mapM fun name => do
    let frame ← (← (query s name).toOption).cursor.predication.toOption
    let keys ← (frame.participationDemands (0 : Nat)).toOption
    let rows ← keys.mapM fun k => do
      let .participation p := k.role | none
      let verb ← p.predicate.identity
      let qs ← k.participationQualificationDemands
      let details ← qs.mapM fun q => do
        let .participationQualification value := q.role | none
        return (q,facet verb p.target.identity value.edge.member.identity)
      let report ← k.qualifiedParticipationReport scope actor ((k,performed verb p.target.identity) :: details)
      return if onlyActor && .object actor != p.subject.identity then none else some (verb,p.target.identity,report.applicability.and report.observed)
    return rows.filterMap id
  return groups.flatten
def selectedModalityAt (inputs : List (Article Edition Label Bindings))
    (article : Article Edition Label Bindings) (owner field : Lean.Name) (kind : NKind) : Bool :=
  (show Option Bool from do
    let db ← (HistoricalCorpus.registryFor inputs).toOption
    let s ← (db.atEdition (article.key owner) .enacted1982).toOption
    let hit ← (query s field).toOption
    return hit.cursor.modality == some kind).getD false
def selectedPurposeAt (inputs : List (Article Edition Label Bindings))
    (article : Article Edition Label Bindings) (e : Edition) (owner field : Lean.Name)
    (provider item : ObjectId) : Option (PurposeDemand Nat) := do
  let db ← (HistoricalCorpus.registryFor inputs).toOption
  let s ← (db.atEdition (article.key owner) e).toOption
  let p ← (← (query s field).toOption).cursor.purposeFrame.toOption
  (p.demands 0 provider item).toOption

end CnLaw.Semantics.Constitution.Tests.InstitutionEvidence
