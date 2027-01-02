-- @audit-support
import CnLaw.Kernel.Syntax.Tree.Relation
import CnLaw.Kernel.Syntax.Tree.Safeguard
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
      let target ← p.targetObject
      let qualifiers ← p.objectQualifications
      return (kind,← p.predicate.identity,target.identity,qualifiers.map (·.member.identity))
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
      let target ← p.targetObject
      let qs ← k.participationQualificationDemands
      let details ← qs.mapM fun q => do
        let .participationQualification value := q.role | none
        let member ← value.edge.member.objectOnly
        return (q,facet verb target.identity member.identity)
      let report ← k.qualifiedParticipationReport scope actor ((k,performed verb target.identity) :: details)
      return if onlyActor && .object actor != p.subject.identity then none else some (verb,target.identity,report.applicability.and report.observed)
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

/-- Independently expected work and interference identities on the exact selected source. -/
def independenceBindings (inputs : List (Article Edition Label Bindings))
    (article : Article Edition Label Bindings) (owner : Lean.Name) (work : ObjectId) : Option Bool := do
  let db ← (HistoricalCorpus.registryFor inputs).toOption
  for e in HistoricalCorpus.supportedEditions do
    let s0 ← (db.atEdition (article.key owner) e).toOption
    let h0 ← (query s0 (owner ++ `work)).toOption
    guard (h0.cursor.identity == some work)
    guard ((query s0 (owner ++ `notDeclared)).toOption.isNone)
    let h1 ← (query s0 (owner ++ `interference)).toOption
    guard (h1.cursor.identity == some ⟨"cn.action.interfere"⟩)
  return true

/-- The same independent lawful-passive checks run against each distinct institution's
actual selected source. The expected power is supplied by the caller, never decoded
from the tested demand. Synthetic membership evidence remains test-only. -/
def lawfulPassiveControl (inputs : List (Article Edition Label Bindings))
    (article : Article Edition Label Bindings) (owner : Lean.Name) (power : ObjectId) : Option Bool := do
  let db ← (HistoricalCorpus.registryFor inputs).toOption
  for edition in HistoricalCorpus.supportedEditions do
    let selected ← (db.atEdition (article.key owner) edition).toOption
    let exercise ← (query selected (owner ++ `exercise)).toOption
    let receive ← (query selected (owner ++ `affected)).toOption
    let composite ← (query selected (owner ++ `power)).toOption
    let scope ← (exercise.cursor.lawfulPassiveScope receive.cursor).toOption
    let prescription ← (query selected (owner ++ `prescriptionKind)).toOption
    let statuteWord ← (query selected (owner ++ `statute)).toOption
    let (legalMarker,nominal) ← scope.law.adposition .obl
    let head ← nominal.nominalHead.toOption
    guard (prescription.cursor.objectId.toOption == some ⟨"cn.qualifier.statutoryRule"⟩ &&
      prescription.cursor.node.row.grammar.dependency == some .compound &&
      (nominal.children.getD []).any (·.id == prescription.id) && head.id == statuteWord.id &&
      legalMarker.binding.bind (·.meaning) == some (.legalBasis .sourceRequired))
    guard (composite.cursor.identity == some power)
    let window ← articlePreparedWindows.windowForReference? selected.ref
    let event : DatedOccurrenceKey Nat := ⟨⟨"fixture.case"⟩,window.begins⟩
    let holder : ObjectId := ⟨"fixture.holder"⟩
    let actor : ObjectId := ⟨"fixture.actor"⟩
    let statute : LawSource.Provision := ⟨.registered "fixture.law","v1",.ordinary 1,"1"⟩
    let refs : List ObjectRef := [
      .category ⟨"cn.classification.state-organ"⟩ ⟨"prc.state_administrative_organ"⟩,
      .category ⟨"cn.classification.organization"⟩ ⟨"prc.constitution.social_group"⟩,
      .category ⟨"classification.identity"⟩ ⟨"cn.constitution.individual"⟩]
    let demands ← refs.mapM fun ref => (scope.demands event holder actor ref statute).toOption
    let states := [FactStatus.established,.negated,.undetermined]
    let reading : CnLaw.LegalModel.ConceptReading := {
      source := selected.record.site.source
      methods := [.literal]
      conclusion := "synthetic membership evidence"
      scopeNote := "test only" }
    let basis := CnLaw.LegalModel.PropertyBasis.recorded reading.source
    let period : CnLaw.LegalModel.PropertyPeriod Nat := ⟨fun t => t == event.instant⟩
    let life := fun who => CnLaw.Objects.RelationClaims.existenceRecord who who period basis true
    for (ref,demand) in refs.zip demands do
      let .category system kind := ref | none
      let .category holderSystem holderKind := demand.holderClass | none
      let evidence : CnLaw.Syntax.RelationClaims.EvidenceAt Nat := ⟨event.instant,
        [⟨CnLaw.Objects.RelationClaims.classificationKey,[reading],[]⟩],
        [life holder,life actor,
          CnLaw.Objects.RelationClaims.classificationRecord holder holderSystem holder holderKind period basis true,
          CnLaw.Objects.RelationClaims.classificationRecord actor system actor kind period basis true],fun _ _ => true⟩
      let .statutoryPerformance _ _ actualHolder _ actualPower := demand.exercise.performance.role | none
      guard (actualHolder == holder && actualPower == power &&
        demand.infringement.site == selected.record.site)
      let ask := demand.evaluate articlePreparedWindows evidence
      -- All four three-valued inputs preserved: only an established lawful
      -- exercise triggers this particular protection against interference.
      for authority in states do
        for applies in states do
          for performed in states do
            for infringement in states do
              let lawful := [(demand.exercise.authority,authority),(demand.exercise.applicability,applies),
                (demand.exercise.performance,performed)]
              let report ← ask lawful [(demand.infringement,infringement)]
              guard (report.interference == infringement && report.violation ==
                (if authority == .established && applies == .established && performed == .established then
                  infringement else .undetermined))
      let lawful := [(demand.exercise.authority,.established),(demand.exercise.applicability,.established),
        (demand.exercise.performance,.established)]
      let wrongCase := { demand.infringement with
        instanceId := { demand.infringement.instanceId with
          occurrence := { event with event := ⟨"fixture.otherCase"⟩ } } }
      let wrongActor := {demand.infringement with instanceId := {demand.infringement.instanceId with actor := holder}}
      guard ([wrongCase,wrongActor].all (fun key => (ask lawful [(key,.established)]).any
        (fun report => report.violation == .undetermined)))
  return true

end CnLaw.Semantics.Constitution.Tests.InstitutionEvidence
