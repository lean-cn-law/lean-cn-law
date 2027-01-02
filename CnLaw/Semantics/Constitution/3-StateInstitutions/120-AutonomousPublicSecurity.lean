import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.StateInstitution
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article120
  retained_from .enacted1982
  source 120
  where
  | S securityForce source "1"
    | NOUN .nsubj
      | NOUN .adjunction .nmod
        | NOUN "民族自治地方" => model agencyArea := autonomousAreas.place => { syntaxRef := some `agencyArea }
        | PART "的" .case
      | NOUN "自治机关" => model agency := autonomousComposition.autonomyOrganRole
    | ADP .adjunction .obl
      | ADP "依照"
      | NOUN .obl .all
        | NOUN model militarySystem : ObjectId := ⟨"cn.constitution.art120.militarySystem"⟩
          | NOUN .adjunction .nmod
            | NOUN "国家" => use_term protectionAndRelations.stateActorTerm as militaryState
            | PART "的" .case
          | NOUN "军事制度"
        | CCONJ "和"
        | NOUN .conj model localNeed : ObjectId := ⟨"cn.constitution.art120.localNeed"⟩
          | NOUN .adjunction .nmod
            | NOUN "当地" => model needLocality : ReferentConstraint := (.sameFromSource `agencyArea)
            | PART "的" .case
          | ADJ "实际" .amod => model actualNeedQualifier : ObjectId := ⟨"cn.qualifier.actual"⟩
          | NOUN "需要"
    | PUNCT "，"
    | S .adjunction .advcl condition
      | ADP "经"
      | PROPN "国务院" .nsubj => use_term identity.cabinetTerm as council
      | VERB "批准" => model approval : ObjectId := ⟨"cn.action.approve"⟩
    | PUNCT "，"
    | VERB
      | AUX "可以" .aux => model mode : NKind := .permission
      | VERB "组织" => model organize : ObjectId := ⟨"cn.constitution.art120.organizeForce"⟩
      | NOUN .obj
        | S .adjunction .acl
          | NOUN "本地方" .obl => model ownArea : ReferentConstraint := (.sameFromSource `agencyArea)
          | VERB "维护" => model maintain : ObjectId := ⟨"cn.constitution.art120.maintainOrder"⟩
          | NOUN "社会治安" .obj => model publicSecurity := CnLaw.Semantics.Constitution.PublicOrder.maintainPublicOrder.publicSecurity
          | PART "的"
        | NOUN "公安部队" => model force : ObjectRef := (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.autonomous_area.public_security_force"⟩) => { explanation := "限定地方社会治安，不由此推定已成立或一般军事权限。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StateInstitution

/- CNLAW-EMBEDDED-TESTS
-- @audit-tag autonomous-local-article-sources
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«120-AutonomousPublicSecurity»
import CnLaw.Kernel.Syntax.Tree.Attachments
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«028-PublicOrder»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«112-AutonomousOrganComposition»
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«085-StateCouncilIdentity»
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.AutonomousPublicAdministration
open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax.Static CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.StateInstitution
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
#guard (checkedSites [article120] article120).any fun rows => rows.length == 6 &&
  (rows.map (·.source.provision.edition)).eraseDups.length == 6

private def ownArea120 (e : Edition) : Option Bool := do
  let db ← (registryFor [article120]).toOption
  let selected ← (db.atEdition (article120.key `securityForce) e).toOption
  let hit ← (query selected `securityForce.ownArea).toOption
  let actual ← (query selected `securityForce.agencyArea).toOption
  let target ← (selected.syntaxEndpoint `agencyArea).toOption
  let value ← hit.cursor.bound.toOption
  return hit.cursor.spelling == "本地方" && value.meaning == some (.referentConstraint (.sameFromSource `agencyArea)) &&
    value.identity.isNone && value.referent.isNone && target.id == actual.id &&
    target.id < hit.id && target.spelling == "民族自治地方" &&
    (selected.syntaxEndpoint `agency).toOption.isNone
#guard supportedEditions.all fun e => ownArea120 e == some true

private def conditions120 (e : Edition) : Option Bool := do
  let units := [Preamble.Paragraph05.preamble,GeneralPrinciple.article1,
    EthnicRelations.article4,article120]
  let db ← (registryFor units).toOption
  let selected ← (db.atEdition (article120.key `securityForce) e).toOption
  let military ← (query selected `securityForce.militarySystem).toOption
  let need ← (query selected `securityForce.localNeed).toOption
  let state ← (query selected `securityForce.militaryState).toOption
  let locality ← (query selected `securityForce.needLocality).toOption
  let real ← (query selected `securityForce.actualNeedQualifier).toOption
  let area ← (selected.syntaxEndpoint `agencyArea).toOption
  let cite ← (state.cursor.resolve `protectionAndRelations.stateActorTerm).toOption
  let [militaryOwner,militaryHead] ← military.cursor.children | none
  let [needOwner,actual,needHead] ← need.cursor.children | none
  let [country,stateCase] ← militaryOwner.children | none
  let [place,localCase] ← needOwner.children | none
  guard (military.cursor.spelling == "国家的军事制度" && need.cursor.spelling == "当地的实际需要" &&
    military.cursor.objectId.toOption == some ⟨"cn.constitution.art120.militarySystem"⟩ &&
    need.cursor.objectId.toOption == some ⟨"cn.constitution.art120.localNeed"⟩ &&
    militaryOwner.node.row.grammar.dependency == some .nmod &&
    needOwner.node.row.grammar.dependency == some .nmod &&
    militaryHead.spelling == "军事制度" && needHead.spelling == "需要" &&
    country.id == state.id && place.id == locality.id && actual.id == real.id &&
    stateCase.node.row.grammar.dependency == some .case && localCase.node.row.grammar.dependency == some .case &&
    real.cursor.node.row.grammar.dependency == some .amod &&
    real.cursor.objectId.toOption == some ⟨"cn.qualifier.actual"⟩ &&
    cite.targetKey == EthnicRelations.article4.key `protectionAndRelations &&
    cite.target.edition == e && state.cursor.objectId.toOption == some ⟨"cn-prc"⟩ &&
    (← locality.cursor.bound.toOption).meaning == some (.referentConstraint (.sameFromSource `agencyArea)) &&
    area.id < locality.id)
  let root ← (query selected `securityForce).toOption
  let formula ← (interpretFormula root).toOption
  let militaryInput := `securityForce.militarySystem
  let needInput := `securityForce.localNeed
  let approvalInput := `securityForce.approval
  return formula == (.conjunction (.conjunction (.atom militaryInput) (.atom needInput)) (.atom approvalInput),
    [militaryInput,needInput,approvalInput])
#guard supportedEditions.all fun e => conditions120 e == some true

private def purpose120 (e : Edition) : Option Bool := do
  let db ← (registryFor [GeneralPrinciple.article2,GeneralPrinciple.article30,
    PublicOrder.article28,article112,article120]).toOption
  let source ← (db.atEdition (article120.key `securityForce) e).toOption
  let verb ← (query source `securityForce.organize).toOption
  let force ← (query source `securityForce.force).toOption
  let maintain ← (query source `securityForce.maintain).toOption
  let security ← (query source `securityForce.publicSecurity).toOption
  let site ← (query source `securityForce.ownArea).toOption
  let location ← (source.syntaxEndpoint `agencyArea).toOption
  let qualifier ← maintain.cursor.parent?
  let frame ← (verb.cursor.predicateContentFor none).toOption
  let person : CnLaw.Objects.ObjectId := ⟨"hypothetical:requester"⟩
  let [key] ← (frame.nominalRelativeConditionDemands (0 : Nat) person).toOption | none
  let .nominalPredicateCondition actual governor .acl clause edges := key.role | none
  let [oblique] := clause.obliques | none
  let [member] := oblique.members | none
  let expected ← location.objectReference.toOption
  let .category _ areaCategory := expected | none
  guard (actual == person && key.occurrence == qualifier.id &&
    governor.occurrence == force.id && governor.identity == .category ⟨"cn.classification.state-organ"⟩ ⟨"prc.autonomous_area.public_security_force"⟩ &&
    clause.clause == qualifier.id && clause.predicate.occurrence == maintain.id &&
    clause.subject.isNone && clause.object.any (fun actual => actual.occurrence == security.id &&
      actual.identity == ⟨"cn.constitution.art28.publicSecurity"⟩) &&
    edges.isEmpty && oblique.occurrence == site.id && oblique.adposition.isNone &&
    member.occurrence == site.id && member.identity == expected &&
    oblique.referring == [(site.id,.sameFromSource `agencyArea)])
  let wrongPlace := {oblique with members := [{member with identity := .object areaCategory}]}
  let wrongRole := FactRole.nominalPredicateCondition actual governor .acl
    {clause with obliques := [wrongPlace]} edges
  let wrong : FactKey Nat := {key with role := wrongRole}
  let [other] ← (frame.nominalRelativeConditionDemands (1 : Nat) person).toOption | none
  let [differentActor] ← (frame.nominalRelativeConditionDemands (0 : Nat)
    ⟨"hypothetical:other-requester"⟩).toOption | none
  return key.read [(key,.established)] == .established &&
    key.read [(key,.negated)] == .negated && key.read [] == .undetermined &&
    [wrong,other,differentActor].all (fun observation => key.read [(observation,.established)] == .undetermined)
#guard supportedEditions.all fun e => purpose120 e == some true
namespace TestScoped120Parity
open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution StateInstitution
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
open CnLaw.Semantics.Constitution.LocalOrgans.AutonomousPublicAdministration
open CnLaw.Semantics.OrganizationAuthority
abbrev Area := CnLaw.Semantics.Constitution.LocalOrgans.Unit
private def inputs := [Preamble.Paragraph05.preamble,GeneralPrinciple.article1,
  GeneralPrinciple.article2,EthnicRelations.article4,PublicOrder.article28,GeneralPrinciple.article30,
  article62,StateCouncilIdentity.article85,article112,article120]

-- Actual source-derived actor role and composition roster; these source
-- classes do not by themselves establish a concrete actor's legal locality.
private def sourceScope (e : Edition) : Option Bool := do
  let db ← (registryFor inputs).toOption
  let composition ← (db.atEdition (article112.key `autonomousComposition) e).toOption
  let group ← (query composition `autonomousComposition.memberGroup).toOption
  let members ← group.cursor.projectedGroup
  let rows ← members.members.mapM fun member => do
    let binding ← member.binding
    let reference ← binding.referent.orElse (fun _ => binding.identity.map ObjectRef.object)
    let [modifier] ← members.modifiersFor member | none
    let areas ← modifier.projectedGroup
    return (reference,← areas.members.mapM Cursor.identity)
  let definition ← (query composition `autonomousComposition.autonomyOrganRole).toOption
  let role ← definition.cursor.objectReference.toOption
  let divisions ← (db.atEdition (GeneralPrinciple.article30.key `autonomousAreas) e).toOption
  let place ← (query divisions `autonomousAreas.place).toOption
  let placeReference ← place.cursor.objectReference.toOption
  let s ← (db.atEdition (article120.key `securityForce) e).toOption
  let root ← (query s `securityForce).toOption
  let actor ← (query s `securityForce.agency).toOption
  let area ← (query s `securityForce.agencyArea).toOption
  let subject ← root.cursor.role .nsubj
  let .category placeSystem _ := placeReference | none
  let knownAreas ← [`regionKind,`prefectureKind,`countyKind].mapM fun name => do
    let hit ← (query divisions (`autonomousAreas ++ name)).toOption
    let category ← hit.cursor.objectReference.toOption
    category.categoryKeyFor? placeSystem
  let .category sys _ := role | none
  guard (actor.cursor.objectReference.toOption == some role &&
    area.cursor.objectReference.toOption == some placeReference &&
    subject.node.start ≤ actor.id && actor.id ≤ subject.id &&
    subject.node.start ≤ area.id && area.id ≤ subject.id)
  return rows == [(.category sys ⟨LocalOrgans.localCongressType.key⟩,knownAreas),
    (.category sys ⟨LocalOrgans.localGovernmentType.key⟩,knownAreas)] &&
    !knownAreas.contains ⟨"cn.category.administrative-division.ethnic-township"⟩ &&
    !knownAreas.contains ⟨"cn.category.administrative-division.county"⟩

-- Hypothetical independent observations, not claims about an actual case.
-- This checks the new shared selected-source machinery, not a per-law
-- evaluator. The legacy law's territorial/actor eligibility remains a
-- separate real evidence premise; it cannot be inferred from this roster.
private def scopedChecks (e : Edition) : Option Bool := do
  let db ← (registryFor inputs).toOption
  let s ← (db.atEdition (article120.key `securityForce) e).toOption
  let root ← (query s `securityForce).toOption
  let military ← (query s `securityForce.militarySystem).toOption
  let need ← (query s `securityForce.localNeed).toOption
  let approval ← (query s `securityForce.approval).toOption
  let council ← (query s `securityForce.council).toOption
  let authority ← council.cursor.objectId.toOption
  let area ← (query s `securityForce.agencyArea).toOption
  let locality ← (query s `securityForce.needLocality).toOption
  let ownArea ← (query s `securityForce.ownArea).toOption
  let maintain ← (query s `securityForce.maintain).toOption
  let purpose ← (query s `securityForce.publicSecurity).toOption
  let organize ← (query s `securityForce.organize).toOption
  let frame ← (organize.cursor.predicateContentFor none).toOption
  let mode ← frame.modal
  guard (mode.modality == some .permission && authority == stateCouncilOrgId)
  let plan ← root.conditionPlan.toOption
  let areaId : ObjectId := ⟨"hypothetical:actual-locality"⟩
  let otherArea : ObjectId := ⟨"hypothetical:distinct-locality-of-same-class"⟩
  let holder : ObjectId := ⟨"hypothetical:applicant-institution"⟩
  let otherHolder : ObjectId := ⟨"hypothetical:distinct-institution-of-same-class"⟩
  let assessment : DatedOccurrenceKey Nat := ⟨⟨"hypothetical:assessment"⟩,10⟩
  let approvalEvent : DatedOccurrenceKey Nat := ⟨⟨"hypothetical:approval"⟩,9⟩
  let context : SourceCaseContext Nat := {
    site := s.record.site
    assessment := assessment
    person := holder
    matter := ⟨"hypothetical:proposed-force"⟩
    events := [⟨military.id,assessment⟩,⟨need.id,assessment⟩,⟨approval.id,approvalEvent⟩,
      ⟨maintain.id,assessment⟩]
    participants := [⟨area.id,areaId⟩,⟨locality.id,areaId⟩,⟨ownArea.id,areaId⟩,⟨council.id,authority⟩] }
  let empty ← (plan.prepareScopedOrdinary root.cursor context []).toOption
  let [purposeEmpty] ← (frame.readScopedNominalRelativeConditions context []).toOption | none
  let [purposeKey] := purposeEmpty.observations | none
  let .nominalPredicateCondition _ _ _ purposeClause _ := purposeKey.role | none
  guard (purposeClause.predicate.occurrence == maintain.id &&
    purposeClause.object.any (·.occurrence == purpose.id) &&
    empty.eventSources == [military.id,need.id,approval.id] &&
    (context.checkRoster (empty.eventSources ++ purposeEmpty.eventSources)
      (empty.participantSources ++ purposeEmpty.participantSources)).isOk)
  let observe := fun (m n a p : FactStatus) =>
    empty.reads.flatMap (fun (name,observation) => observation.observations.map fun key =>
      (key,if name == `securityForce.militarySystem then m
        else if name == `securityForce.localNeed then n
        else if name == `securityForce.approval then a else .undetermined)) ++ [(purposeKey,p)]
  let result := fun (ctx : SourceCaseContext Nat) (facts : Observations (ScopedObservationInstance Nat)) =>
    (show Option (FactStatus × FactStatus) from do
      let prepared ← (plan.prepareScopedOrdinary root.cursor ctx facts).toOption
      let [relative] ← (frame.readScopedNominalRelativeConditions ctx facts).toOption | none
      let _ ← (ctx.checkRoster (prepared.eventSources ++ relative.eventSources)
        (prepared.participantSources ++ relative.participantSources)).toOption
      return (prepared.evaluate .established,relative.status))
  let allTrue := observe .established .established .established .established
  let replace := fun occurrence concrete => context.participants.map fun row =>
    if row.occurrence == occurrence then {row with concrete := concrete} else row
  guard (result context allTrue == some (.established,.established) &&
    result context [] == some (.undetermined,.undetermined) &&
    result {context with participants := replace locality.id otherArea} allTrue == some (.negated,.established) &&
    result {context with participants := replace ownArea.id otherArea} allTrue == some (.established,.negated) &&
    result {context with participants := replace council.id (⟨"hypothetical:wrong-authority"⟩ : ObjectId)}
      allTrue == some (.negated,.established) &&
    result {context with participants := context.participants.filter (·.occurrence != council.id)}
      allTrue == some (.undetermined,.established) &&
    result {context with participants := context.participants.filter (·.occurrence != area.id)}
      allTrue == some (.undetermined,.undetermined) &&
    result {context with person := otherHolder} allTrue == some (.undetermined,.undetermined) &&
    result {context with matter := ⟨"hypothetical:another-target"⟩} allTrue == some (.undetermined,.undetermined))
  let alteredTime := {context with events := context.events.map fun row =>
    if row.occurrence == approval.id then {row with event := {row.event with instant := 8}} else row}
  let wrongEvent := {context with events := context.events.map fun row =>
    if row.occurrence == approval.id then {row with event := {row.event with event := ⟨"hypothetical:distinct-approval"⟩}} else row}
  let composition ← (db.atEdition (article112.key `autonomousComposition) e).toOption
  guard (result wrongEvent allTrue == some (.undetermined,.established) &&
    (result {context with events := context.events ++ context.events} allTrue).isNone &&
    result alteredTime allTrue == some (.undetermined,.established) &&
    (result {context with site := composition.record.site} allTrue).isNone)
  let states := [FactStatus.established,.negated,.undetermined]
  return states.all fun m => states.all fun n => states.all fun a => states.all fun p =>
    result context (observe m n a p) == some (FactStatus.all [m,n,a],p) &&
      (result context (observe m n a p)).any (fun (premise,prospectivePurpose) =>
        premise.and prospectivePurpose ==
          publicSecurityAuthorization .autonomousCounty LocalOrgans.localGovernmentType
            m n p (some authority) a)

#guard supportedEditions.all fun e => sourceScope e == some true
#guard supportedEditions.all fun e => scopedChecks e == some true
end TestScoped120Parity
CNLAW-END-TESTS -/
