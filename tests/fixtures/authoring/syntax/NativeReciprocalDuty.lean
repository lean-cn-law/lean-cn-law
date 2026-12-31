import CnLaw.Kernel.Syntax.Tree.Relation
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«060-CongressTerm»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«069-StandingCommitteeAccountability»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«123-SupervisoryIdentity»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«127-SupervisoryPowers»

namespace CheckSupervisoryReciprocal
open CnLaw CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization
open CnLaw.Semantics.Constitution SupervisoryIdentity SupervisoryPowers

private def check : Option Bool := do
  let db ← (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.registryFor [GeneralPrinciple.article1,GeneralPrinciple.article2,
    GeneralPrinciple.article3,RuleOfLaw.article5,CongressStatus.article57,CongressTerm.article60,
    StandingCommitteeAccountability.article69,article123,article127]).toOption
  let s ← (db.atEdition (article127.key `coordination) .amended2018).toOption
  let root ← (query s `coordination).toOption
  let cooperate ← (query s `coordination.cooperate).toOption
  let constrain ← (query s `coordination.constrain).toOption
  -- All three class references use the actual original Article 3 source,
  -- independently of the two actions, the concrete case and its evidence.
  let original ← (db.atEdition (GeneralPrinciple.article3.key `stateOrganAccountability) .amended2018).toOption
  for (name,originName) in [(`coordination.commission,`stateOrganAccountability.supervisionCommission),
      (`coordination.court,`stateOrganAccountability.court),
      (`coordination.procuratorate,`stateOrganAccountability.procuratorate)] do
    let hit ← (query s name).toOption
    let source ← (query original originName).toOption
    let expected ← source.cursor.objectReference.toOption
    let actual ← hit.cursor.objectReference.toOption
    let [trace] ← hit.cursor.semanticPayloadsWithOrigin.toOption | none
    guard (actual == expected && trace.steps.any (fun step =>
      step.owner == GeneralPrinciple.article3.key `stateOrganAccountability &&
      step.evidence == some (evidence source)))
  -- Omission of the real original owner cannot fabricate a role class.
  let missing ← (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.registryFor
    [GeneralPrinciple.article1,GeneralPrinciple.article2,RuleOfLaw.article5,
      CongressStatus.article57,CongressTerm.article60,StandingCommitteeAccountability.article69,
      article123,article127]).toOption
  let absent ← (missing.atEdition (article127.key `coordination) .amended2018).toOption
  let unbound ← (query absent `coordination.cooperate).toOption
  guard unbound.cursor.reciprocalDuty.toOption.isNone
  let c ← cooperate.cursor.reciprocalDuty.toOption
  let r ← constrain.cursor.reciprocalDuty.toOption
  guard (c.pairs.length == 3 && r.pairs == c.pairs)
  let day : Nat := 20201201
  let event : DatedOccurrenceKey Nat := ⟨⟨"fixture.case"⟩,day⟩
  let actor : ObjectId := ⟨"fixture.commission"⟩
  let partner : ObjectId := ⟨"fixture.court"⟩
  let system : ObjectId := ⟨"cn.classification.state-organ"⟩
  let commission : ObjectId := ⟨"prc.supervision_organ"⟩
  let court : ObjectId := ⟨"prc.people_court"⟩
  let request : ReciprocalCase := ⟨actor,partner,.category system commission,.category system court⟩
  let keys ← (c.performanceDemands event request).toOption
  let other ← (r.performanceDemands event request).toOption
  let scope ← (c.conditionDemands root event actor).toOption
  let [(_,violation),(_,crime)] := scope.demands | none
  let located ← root.conditionPlan.toOption
  let [vInput,kInput] := located.inputs | none
  let vParent ← vInput.binding.parent?
  let kParent ← kInput.binding.parent?
  guard (vInput.owner.id == vParent.id && kInput.owner.id == kParent.id &&
    vInput.owner.id != vInput.binding.id && kInput.owner.id != kInput.binding.id &&
    vInput.owner.id != kInput.owner.id && vInput.binding.id != kInput.binding.id &&
    violation.occurrence == vInput.owner.id && crime.occurrence == kInput.owner.id &&
    vInput.binding.spelling == "职务违法" && kInput.binding.spelling == "职务犯罪" &&
    (c.conditionDemands cooperate event actor).toOption.isNone)
  let .qualifiedCondition a handling cases first := violation.role | none
  let .qualifiedCondition b handling' cases' second := crime.role | none
  guard (a == actor && b == actor && decide (handling = handling') &&
    handling.identity == some ⟨"cn.action.handle"⟩ && decide (cases = cases') &&
    cases.identity == ⟨"cn.constitution.case"⟩ &&
    first.map (·.member.identity) == [⟨"cn.constitution.dutyViolationCase"⟩] &&
    second.map (·.member.identity) == [⟨"cn.constitution.dutyCrimeCase"⟩] &&
    first.map (·.member.occurrence) == [vInput.binding.id] &&
    second.map (·.member.occurrence) == [kInput.binding.id] &&
    violation.occurrence != crime.occurrence)
  let reading : CnLaw.LegalModel.ConceptReading := {
    source := s.record.site.source
    methods := [.literal]
    conclusion := "test classification evidence"
    scopeNote := "synthetic objects" }
  let live := fun who => CnLaw.Objects.RelationClaims.existenceRecord ⟨"fixture.life"⟩ who
    ⟨fun (_ : Nat) => true⟩ (.recorded reading.source) true
  let member := fun who kind => CnLaw.Objects.RelationClaims.classificationRecord
    ⟨"fixture.membership"⟩ system who kind ⟨fun (_ : Nat) => true⟩ (.recorded reading.source) true
  let data : CnLaw.Syntax.RelationClaims.EvidenceAt Nat :=
    ⟨day,[⟨CnLaw.Objects.RelationClaims.classificationKey,[reading],[]⟩],
      [live actor,live partner,member actor commission,member partner court],fun _ _ => true⟩
  let values := [FactStatus.established,.negated,.undetermined]
  -- All 81 simultaneous combinations: OR in applicability and independent
  -- AND in fulfillment, with the original legal three-valued semantics.
  for v in values do
    for k in values do
      for f in values do
        for g in values do
          let report ← (c.assess root event request articlePreparedWindows data
            [(violation,v),(crime,k),(keys.forward,f),(keys.reverse,g)]).toOption
          guard (report.applicability == v.or k && report.fulfillment ==
            (if v.or k == .established then f.and g else .undetermined))
  -- The other real branch's lexical qualification cannot be supplied
  -- under this branch's actual condition owner, even with observed actions.
  let wrongAnchor := {crime with occurrence := violation.occurrence}
  let wrongBranch ← (c.assess root event request articlePreparedWindows data
    [(wrongAnchor,.established),(keys.forward,.established),(keys.reverse,.established)]).toOption
  guard (wrongBranch.applicability == .undetermined && wrongBranch.fulfillment == .undetermined)
  let facts := [(violation,FactStatus.established),(keys.forward,.established)]
  let report := fun more => (c.assess root event request articlePreparedWindows data (facts ++ more)).toOption.map (·.fulfillment)
  guard (report [(keys.reverse,.established)] == some .established &&
    report [] == some .undetermined &&
    report [(other.reverse,.established)] == some .undetermined &&
    report [({keys.reverse with instanceId := {event with instant := day+1}},.established)] == some .undetermined &&
    report [({keys.reverse with instanceId := {event with event := ⟨"fixture.otherCase"⟩}},.established)] == some .undetermined &&
    report [({keys.reverse with role := .relation partner ⟨"cn.action.cooperate"⟩ ⟨"fixture.otherActor"⟩},.established)] == some .undetermined)
  guard ((c.performanceDemands event {request with partner := actor}).toOption.isNone &&
    (c.performanceDemands event {request with
      actorClass := .category system court
      partnerClass := .category system commission}).toOption.isNone)
  guard ((c.assess root event request articlePreparedWindows {data with instant := day+1} []).toOption.isNone)
  return true

#guard check == some true
end CheckSupervisoryReciprocal
