-- @audit-support
import CnLaw.Semantics.Constitution.Tests.Adapters.Reviewed
import CnLaw.Kernel.Syntax.Tree.Nominal
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Kernel.Syntax.Compiler.StaticRoster
import CnLaw.Semantics.Constitution.«0-Preamble».«001-HistoricalOrigins»
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Semantics.Constitution.«0-Preamble».«006-SocialistTransformation»

open CnLaw.Semantics.Constitution.Tests.Sources

/-! Article 3. Check the typed edges against their lexical roles before
rendering fields. This module has no dependency on the national Norm data. -/
namespace CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionOrganization

open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.Organization CnLaw.LegalModel
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLawNormVerify CnLawNormVerify.ArticleAlignment CnLaw.Syntax.Static

private def id3 (key : String) : ObjectId := ⟨"cn.constitution.art3." ++ key⟩

-- Independent expected identities. Reading the actual nodes here would let a changed ID pass.
private def npcOrgId : ObjectId := ⟨"cn-npc"⟩
private def stateAdministrativeType : ObjectRef := (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.state_administrative_organ"⟩)
private def supervisionType : ObjectRef := (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.supervision_organ"⟩)
private def peopleCourtType : ObjectRef := (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.people_court"⟩)
private def peopleProcuratorateType : ObjectRef := (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.people_procuratorate"⟩)


private def representativeActors : List ObjectRef :=
  [.object npcOrgId, .category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_congress"⟩]

variable {db : Registry Edition} {key : ProvisionId} {s : Selected db key}

def inputs := [CnLaw.Semantics.Constitution.Preamble.Paragraph05.preamble,article1,article2,article3]

private def principal (root : Cursor s) (kind : NKind) : Option Norm := do
  let [subject,predicate,_] ← root.children | none
  let [scope,body] ← subject.children | none
  let [country,_] ← scope.children | none
  let [act,goal] ← predicate.children | none
  let [specific,head] ← goal.children | none
  let [democracy,_] ← specific.children | none
  guard ((← country.objectId.toOption) == ⟨"cn-prc"⟩ &&
    body.identity == some (id3 "stateOrgans") &&
    act.identity == some (id3 "implementDemocraticCentralism") &&
    democracy.identity == some ⟨"cn.constitution.democraticCentralism"⟩ &&
    head.identity == democracy.identity)
  simplePredication root kind

inductive Fields where
  | syntax
  | extraction
  deriving BEq

private def participants (subject : Cursor s) (representative : Bool) : Option Unit := do
  let actors ← subject.coordination
  guard (subject.node.row.grammar.dependency == some .nsubj)
  if representative then
    let [national,localBody] := actors.members | none
    let [modifier,localCongress] ← localBody.children | none
    let [level,levels] ← modifier.children | none
    let [quantifier,scope] ← levels.children | none
    let refs ← [national,localCongress].mapM fun c => c.objectReference.toOption
    guard (refs == representativeActors &&
      modifier.node.row.grammar.dependency == some .nmod &&
      (← level.objectId.toOption) == ⟨"cn.constitution.localLevel"⟩ &&
      (← quantifier.binding).meaning == some (.quantifier .universal) &&
      scope.identity == some ⟨"cn.constitution.art2.organLevel"⟩)
  else
    let actual ← actors.members.mapM fun c => do (← c.binding).referent
    let expected := if s.edition == .amended2018 then
        [stateAdministrativeType,supervisionType,peopleCourtType,peopleProcuratorateType]
      else [stateAdministrativeType,peopleCourtType,peopleProcuratorateType]
    guard (actual == expected)

def procedure (representative : Bool) (fields : Fields)
    (root : Cursor s) (kind : NKind) : Option Norm := do
  let [subject,predicate,stop] ← root.children | none
  let expected := if representative then `representativeOrigin else `stateOrganAccountability
  guard (key == article3.key expected && root.id == (← (query s expected).toOption).id &&
    kind == .procedure && predicate.modality == some kind)
  participants subject representative
  let [marker,formation,comma,responsible,comma',supervised] ← predicate.children | none
  let [each] ← marker.children | none
  guard (stop.spelling == "。" && comma.spelling == "，" && comma'.spelling == "，" &&
    marker.node.row.grammar.dependency == some .advmod &&
    marker.node.row.grammar.distribution == .distributive &&
    (← each.binding).meaning == some (.quantifier .universal) &&
    [responsible,supervised].all (·.node.row.grammar.dependency == some .conj))
  let [basis,formed] ← formation.children | none
  let [authority,duty] ← responsible.children | none
  let [aux,overseer,supervision] ← supervised.children | none
  let origin ← basis.role .obl
  let principal ← authority.role .obl
  let actions := if representative then
      ["formedByDemocraticElection","accountableToPeople","supervisedByPeople"]
    else ["formedByCongress","accountableToCongress","supervisedByCongress"]
  let recipients := if representative then
      [id3 "democraticElection",⟨"cn.constitution.people"⟩,⟨"cn.constitution.people"⟩]
    else List.replicate 3 (id3 "peopleCongress")
  guard ([formed,duty,supervision].mapM Cursor.identity == some (actions.map id3) &&
    [basis,authority,overseer].all (·.node.row.grammar.dependency == some .obl) &&
    aux.node.row.grammar.dependency == some .aux &&
    (← [origin,principal,overseer].mapM (·.objectId.toOption)) == recipients)
  let what := if representative && fields == .extraction then
      String.join ([formation,comma,responsible,comma',supervised].map Cursor.spelling)
    else predicate.spelling
  return { kind, who := subject.spelling, what, quote := root.spelling }

def allocation (fields : Fields) (root : Cursor s) (kind : NKind) : Option Norm := do
  let [topic,comma,predicate,stop] ← root.children | none
  guard (key == article3.key `centralLocalDivision &&
    root.id == (← (query s `centralLocalDivision).toOption).id &&
    predicate.modality == some kind && kind == .purpose)
  let [modifier,division] ← topic.children | none
  let [power,particle] ← modifier.children | none
  let [organs,competence] ← power.children | none
  let [tiers,body] ← organs.children | none
  let [levels,_] ← tiers.children | none
  let [central,_,localLevel] ← levels.children | none
  let [govern,principle] ← predicate.children | none
  let [restriction,head] ← principle.children | none
  let [scope,_] ← restriction.children | none
  let [ground,_,exercise] ← scope.children | none
  let [_,leadership,fixed] ← ground.children | none
  let [possessive,lead] ← leadership.children | none
  let [tier,_] ← possessive.children | none
  let [extent,act,qualities] ← exercise.children | none
  let sides ← qualities.projectedGroup
  let locality ← localLevel.objectId.toOption
  guard (comma.spelling == "，" && stop.spelling == "。" &&
    topic.node.row.grammar.dependency == some .nsubj &&
    principle.node.row.grammar.dependency == some .obj &&
    restriction.node.row.grammar.dependency == some .acl &&
    ground.node.row.grammar.dependency == some .obl &&
    ground.node.row.grammar.category == .lex .ADP &&
    leadership.node.row.grammar.dependency == some .obl &&
    fixed.node.row.grammar.dependency == some .fixed &&
    possessive.node.row.grammar.dependency == some .nmod &&
    extent.node.row.grammar.dependency == some .advmod &&
    qualities.node.row.grammar.dependency == some .obj &&
    (← body.objectId.toOption) == id3 "stateOrgans" &&
    locality == ⟨"cn.constitution.localLevel"⟩ && tier.identity == central.identity &&
    [division,govern,head,organs,competence,central,lead,extent,act].mapM Cursor.identity ==
      some (["divisionOfFunctionsAndPowers","governedByPrinciple","centralLocalDivisionPrinciple",
        "centralAndLocalStateOrgans","institutionalCompetence","centralTier","centralUnifiedLeadership",
        "fullExercise","givePlayToLocalInitiative"].map id3) &&
    sides.members.mapM Cursor.identity == some [id3 "localInitiative",id3 "localEnthusiasm"])
  for member in sides.members do
    let [spec] ← sides.modifiersFor member | none
    let [area,_] ← spec.children | none
    guard (spec.node.row.grammar.dependency == some .nmod && area.identity == some locality)
  if fields == .syntax then
    return { kind, who := topic.spelling, what := predicate.spelling, quote := root.spelling }
  return {
    kind, who := organs.spelling, quote := root.spelling,
    what := competence.spelling ++ particle.spelling ++ division.spelling ++ predicate.spelling }

def reviewInputs : List Author := registered_articles%

def centralism : CheckedSentence.Binding Edition :=
  ⟨article3,reviewed2018 reviewInputs article3 `democraticCentralism [`democraticCentralism.normEffect]
    .purpose principal⟩
def representatives : CheckedSentence.Binding Edition :=
  ⟨article3,reviewed2018 reviewInputs article3 `representativeOrigin [`representativeOrigin.relationMode]
    .procedure (procedure true .extraction)⟩
def accountability : CheckedSentence.Binding Edition :=
  ⟨article3,reviewed2018 reviewInputs article3 `stateOrganAccountability [`stateOrganAccountability.relationMode]
    .procedure (procedure false .extraction)⟩
def division : CheckedSentence.Binding Edition :=
  ⟨article3,reviewed2018 reviewInputs article3 `centralLocalDivision [`centralLocalDivision.normEffect]
    .purpose (allocation .extraction)⟩

-- Separate typed aspects retain exactly the old independent comparisons,
-- each anchored to one real proper selected descendant.
def centralismPrincipleAspect : CheckedSentence.Binding Edition :=
  ⟨article3,reviewedAspect centralism.review [`democraticCentralism.principle] .purpose fun scope =>
    checkedAspectValues scope [`democraticCentralism.principle] Cursor.identity
      [⟨"cn.constitution.democraticCentralism"⟩]⟩

def representativeActorsAspect : CheckedSentence.Binding Edition :=
  ⟨article3,reviewedAspect representatives.review
    [`representativeOrigin.npcOrgans,`representativeOrigin.representativeLocalCongress] .procedure fun scope =>
    checkedAspectValues scope
      [`representativeOrigin.npcOrgans,`representativeOrigin.representativeLocalCongress]
      (·.objectReference.toOption) representativeActors⟩

def representativeModesAspect : CheckedSentence.Binding Edition :=
  ⟨article3,reviewedAspect representatives.review [`representativeOrigin.frames] .procedure fun scope =>
    checkedAspectValues scope
      [`representativeOrigin.elected,`representativeOrigin.accountability,`representativeOrigin.supervision]
      Cursor.identity (["formedByDemocraticElection","accountableToPeople","supervisedByPeople"].map id3)⟩

def accountabilityActorsAspect : CheckedSentence.Binding Edition :=
  ⟨article3,reviewedAspect accountability.review [`stateOrganAccountability.listedOrgans] .procedure fun scope =>
    checkedAspectValues scope [`stateOrganAccountability.administration,`stateOrganAccountability.supervisionCommission,
      `stateOrganAccountability.court,`stateOrganAccountability.procuratorate]
      (·.objectReference.toOption) [stateAdministrativeType,supervisionType,peopleCourtType,peopleProcuratorateType]⟩

def accountabilityRelationsAspect : CheckedSentence.Binding Edition :=
  ⟨article3,reviewedAspect accountability.review [`stateOrganAccountability.relations] .procedure fun scope =>
    checkedAspectValues scope
      [`stateOrganAccountability.formation,`stateOrganAccountability.accountability,`stateOrganAccountability.supervision]
      Cursor.identity (["formedByCongress","accountableToCongress","supervisedByCongress"].map id3)⟩

def divisionPrinciplesAspect : CheckedSentence.Binding Edition :=
  ⟨article3,reviewedAspect division.review [`centralLocalDivision.leadershipScope] .purpose fun scope =>
    checkedAspectValues scope [`centralLocalDivision.centralLeadership,`centralLocalDivision.localInitiative,
      `centralLocalDivision.localEnthusiasm] Cursor.identity
      (["centralUnifiedLeadership","localInitiative","localEnthusiasm"].map id3)⟩

#guard [centralismPrincipleAspect,representativeActorsAspect,representativeModesAspect,
  accountabilityActorsAspect,accountabilityRelationsAspect,divisionPrinciplesAspect].all
  (fun b => b.describe.isSome)

-- Both real accountability scopes exist, but their typed aspects may not be exchanged.
#guard ({ accountabilityRelationsAspect with review := { accountabilityRelationsAspect.review with
  scope := .enumerationAspect none accountability.source [`stateOrganAccountability.listedOrgans] .procedure [] } } :
  CheckedSentence.Binding Edition).describe.isNone

#guard centralism.describe.isSome
#guard representatives.describe.isSome
#guard accountability.describe.isSome
#guard division.describe.isSome

#guard HistoricalCorpus.supportedEditions.all fun e => (show Option Bool from do
  let db ← (HistoricalCorpus.registryFor reviewInputs).toOption
  for (owner,isRepresentative) in [(`stateOrganAccountability,false),(`representativeOrigin,true)] do
    let s ← (db.atEdition (article3.key owner) e).toOption
    let row := (← (query s owner).toOption).cursor
    let _ ← procedure isRepresentative .syntax row .procedure
  return true).getD false

end CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionOrganization
