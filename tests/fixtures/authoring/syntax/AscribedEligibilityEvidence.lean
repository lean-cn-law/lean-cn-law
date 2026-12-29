import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Semantics.Constitution.History
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«014-EconomicDevelopment»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«016-StateEnterprise»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«021-HealthAndSports»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«042-LaborAndEmployment»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«043-RestAndLeave»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«044-RetirementAndSupport»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«045-MaterialAssistance»

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution

private def inputs := [GeneralPrinciple.article1,EthnicRelations.article4,
  PrivateProperty.article13,EconomicDevelopment.article14,StateEnterprise.article16,
  HealthAndSports.article21,LaborAndEmployment.article42,RestAndLeave.article43,
  RetirementAndSupport.article44,MaterialAssistance.article45]
private def states : List FactStatus := [.established,.negated,.undetermined]
private def person : ObjectId := ⟨"fixture.person"⟩
private def event : ObjectId := ⟨"fixture.event"⟩
private def other : ObjectId := ⟨"fixture.other"⟩

private def actual43 (e : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (RestAndLeave.article43.key `rightToRest) e).toOption
  let root ← (query s `rightToRest).toOption
  let verb ← (query s `rightToRest.rest).toOption
  let a ← (root.cursor.ascribedAction verb.cursor).toOption
  let d ← (a.eligibilityDemands root event person).toOption
  let [(input,member)] := d.demands | none
  let conduct ← (a.intransitiveConduct event person).toOption
  guard (a.position.kind == .right && a.subject.isNone && a.object.isNone &&
    d.plan.inputs == [input] && member.occurrence == a.position.holder.id &&
    member.role == .membership person ⟨"cn-prc"⟩ ⟨"cn.constitution.art14.productivityWorkers"⟩ &&
    conduct.occurrence == verb.id &&
    conduct.role == .performance person ⟨"cn.constitution.art43.rest"⟩ (.object person))
  let wrongPerson ← (a.intransitiveConduct event other).toOption
  let wrongEvent ← (a.intransitiveConduct other person).toOption
  let wrongMembership ← (a.qualifiedHolder event other).toOption
  return states.all (fun force => states.all fun eligibility => states.all fun actual =>
    let facts := [(member,eligibility),(conduct,actual)]
    (a.holderEligibility root event person force facts).toOption == some (force.and eligibility) &&
    (a.assessEligibility root event person force facts).toOption.any (fun report =>
      report.status == force.and eligibility && report.observations == [(input,eligibility)] &&
      report.pending == (if force.and eligibility == .undetermined && eligibility == .undetermined then [input] else [])) &&
    conduct.read facts == actual &&
    conduct.read [(wrongPerson,actual),(wrongEvent,actual)] == .undetermined &&
    conduct.read [(conduct,actual),(conduct,actual)] == .undetermined &&
    (a.holderEligibility root event person .established [(wrongMembership,.established)]).toOption ==
      some .undetermined)
  ).getD false
#guard History.supportedEditions.all actual43

private def actual45 (e : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (MaterialAssistance.article45.key `materialAssistance) e).toOption
  let root ← (query s `materialAssistance).toOption
  let verb ← (query s `materialAssistance.receive).toOption
  let a ← (root.cursor.ascribedAction verb.cursor).toOption
  let d ← (a.eligibilityDemands root event person).toOption
  let [(citizen,m),(ageKey,age),(sickKey,sick),(lostKey,lost)] := d.demands | none
  let oldAge ← (query s `materialAssistance.oldAge).toOption
  let illness ← (query s `materialAssistance.illness).toOption
  let loss ← (query s `materialAssistance.lost).toOption
  let ability ← (query s `materialAssistance.ability).toOption
  let labor ← (query s `materialAssistance.labor).toOption
  let conditionRole ← (query s `materialAssistance.providerRole).toOption
  let abilityId ← ability.cursor.objectId.toOption
  let laborId ← labor.cursor.objectId.toOption
  let lossId ← loss.cursor.objectId.toOption
  let [state,society] ← (a.participantConduct event person .source).toOption | none
  let stateNode ← (query s `materialAssistance.providerState).toOption
  let societyNode ← (query s `materialAssistance.providerSociety).toOption
  let target ← (query s `materialAssistance.assistance).toOption
  let qualifier ← (query s `materialAssistance.material).toOption
  let subject ← (query s `materialAssistance.citizen).toOption
  let expected : ParticipationEvidence := {
    predicate := ⟨verb.id,some ⟨"cn.constitution.art45.receive"⟩⟩
    subject := ⟨subject.id,⟨"cn.constitution.citizen"⟩⟩
    role := .thematic .source
    participant := ⟨stateNode.id,⟨"cn-prc"⟩⟩
    target := ⟨target.id,⟨"cn.constitution.art45.assistance"⟩⟩
    qualifiers := [⟨qualifier.id,⟨"cn.constitution.art45.material"⟩⟩]
    beneficiary := some person }
  guard (a.position.kind == .right && a.subject.isNone && d.plan.inputs == [citizen,ageKey,sickKey,lostKey] &&
    m.occurrence == a.position.holder.id && m.role == .membership person ⟨"cn-prc"⟩ ⟨"cn.constitution.citizen"⟩ &&
    age.occurrence == oldAge.id && age.role == .state person ⟨"cn.constitution.art45.oldAge"⟩ &&
    sick.occurrence == illness.id && sick.role == .state person ⟨"cn.constitution.art45.illness"⟩ &&
    lost.occurrence == loss.id && lost.role == .qualifiedRelation person lossId laborId abilityId &&
    state.occurrence == stateNode.id && society.occurrence == societyNode.id &&
    state.role == .participation expected &&
    society.role == .participation {expected with
      participant := ⟨societyNode.id,⟨"cn.constitution.art44.society"⟩⟩} &&
    (a.participantConduct event person .goal).toOption.isNone)
  guard (states.all fun c => states.all fun x => states.all fun y => states.all fun z =>
    let facts := [(m,c),(age,x),(sick,y),(lost,z),(state,.established),(society,.negated)]
    let alternatives := x.or (y.or z)
    let expectedPending := if c.and alternatives == .undetermined then
      (if c == .undetermined then [citizen] else []) ++
        (if alternatives == .undetermined then
          ([(ageKey,x),(sickKey,y),(lostKey,z)].filterMap fun (k,v) =>
            if v == .undetermined then some k else none) else []) else []
    (a.holderEligibility root event person .established facts).toOption == some (c.and alternatives) &&
      (a.assessEligibility root event person .established facts).toOption.any (fun report =>
        report.status == c.and alternatives &&
          report.observations == [(citizen,c),(ageKey,x),(sickKey,y),(lostKey,z)] &&
          report.pending == expectedPending) &&
      state.read facts == .established && society.read facts == .negated &&
    states.all (fun first => states.all fun second =>
      let obs := [(m,c),(age,x),(sick,y),(lost,z),(state,first),(society,second)]
      d.evaluate .established obs == c.and (x.or (y.or z)) &&
        state.read obs == first && society.read obs == second))
  let wrong ← (a.eligibilityDemands root event other).toOption
  let wrongEvent ← (a.eligibilityDemands root other person).toOption
  let facts := (wrong.demands ++ wrongEvent.demands).map (fun (_,k) => (k,FactStatus.established))
  let [wrongState,wrongSociety] ← (a.participantConduct other person .source).toOption | none
  let [wrongPersonState,wrongPersonSociety] ← (a.participantConduct event other .source).toOption | none
  let wrongTarget := {state with role := .participation {expected with target := {expected.target with identity := other}}}
  let wrongQualifier := {state with role := .participation {expected with qualifiers := [⟨qualifier.id,other⟩]}}
  let wrongRole := {state with role := .participation {expected with role := .thematic .goal}}
  let wrongPredicate := {state with role := .participation {expected with predicate :=
    {expected.predicate with occurrence := verb.id+1}}}
  let wrongSubject := {state with role := .participation {expected with subject :=
    {expected.subject with occurrence := subject.id+1}}}
  guard (d.evaluate .established facts == .undetermined &&
    state.read [(wrongState,.established)] == .undetermined &&
    society.read [(wrongSociety,.established)] == .undetermined &&
    state.read [(wrongPersonState,.established),(wrongTarget,.established),
      (wrongQualifier,.established),(wrongRole,.established),(wrongPredicate,.established),
      (wrongSubject,.established)] == .undetermined &&
    society.read [(wrongPersonSociety,.established),(state,.established)] == .undetermined &&
    state.read [(state,.established),(state,.established)] == .undetermined &&
    d.evaluate .established [(m,.established),({age with occurrence := oldAge.id+1},.established)] == .undetermined)
  -- Same-text thematic mutation cannot validate as this selected source.
  let originalBinding ← conditionRole.cursor.binding
  let changedBinding := {originalBinding with meaning := some (.participantRole .goal)}
  let changed := s.record.tree.rows.zipIdx.map fun (row,i) =>
    if i == conditionRole.id then {row with value := some [changedBinding]} else row
  let amended ← certify changed
  let ageBranch ← oldAge.cursor.parent?
  let group ← ageBranch.parent?
  let changedGroup := s.record.tree.rows.zipIdx.map fun (row,i) =>
    if i == group.id then {row with group := some .all} else row
  let wrongGroup ← certify changedGroup
  return group.node.row.group == some .any &&
    amended.index.text == s.record.tree.index.text && changed != s.record.tree.rows &&
    !validate s s.record.site changed &&
    wrongGroup.index.text == s.record.tree.index.text && changedGroup != s.record.tree.rows &&
    !validate s s.record.site changedGroup
  ).getD false
#guard History.supportedEditions.all actual45


-- Actual source-only predicate occurrences do not manufacture global Action IDs.
private def actualSourcePredicates (e : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  let a ← (db.atEdition (RestAndLeave.article43.key `supportRest) e).toOption
  let b ← (db.atEdition (MaterialAssistance.article45.key `developAssistanceSystems) e).toOption
  let health ← (db.atEdition (HealthAndSports.article21.key `promotePublicHealth) e).toOption
  let healthNode ← (query health `promotePublicHealth.healthServices).toOption
  let healthId ← healthNode.cursor.objectId.toOption
  let d43 ← (query a `supportRest.development).toOption
  let r43 ← (query a `supportRest.regulation).toOption
  let d45 ← (query b `developAssistanceSystems.development).toOption
  let facility ← (query a `supportRest.facilities).toOption
  let state ← (query a `supportRest.state).toOption
  let d ← d43.cursor.predicateOccurrence.toOption
  let r ← r43.cursor.predicateOccurrence.toOption
  let k ← d45.cursor.predicateOccurrence.toOption
  let frame ← d43.cursor.predication.toOption
  let frame45 ← d45.cursor.predication.toOption
  let actor ← (← frame.subject.nominalHead.toOption).objectOccurrence.toOption
  let actor45 ← (← frame45.subject.nominalHead.toOption).objectOccurrence.toOption
  let targets ← frame45.targets.toOption
  let ids ← targets.mapM fun target => (target.member.nominalHead.toOption.bind
    (fun h => h.objectOccurrence.toOption))
  return d.occurrence == d43.id && d.identity.isNone && r.occurrence == r43.id &&
    r.identity.isNone && k.occurrence == d45.id && k.identity.isNone &&
    d43.cursor.objectId.toOption.isNone && r43.cursor.objectId.toOption.isNone &&
    d45.cursor.objectId.toOption.isNone &&
    frame.modality == some .duty && frame45.modality == some .duty &&
    actor.occurrence == state.id && actor.identity == actor45.identity &&
    (frame.object.nominalHead.toOption.map (·.id)) == some facility.id &&
    ids.map (·.identity) == [⟨"cn.constitution.art45.insurance"⟩,⟨"cn.constitution.art45.relief"⟩,
      healthId] &&
    (ids.map (·.occurrence)).eraseDups.length == 3 &&
    facility.cursor.predicateOccurrence.toOption.isNone &&
    state.cursor.predicateOccurrence.toOption.isNone
  ).getD false
#guard History.supportedEditions.all actualSourcePredicates
