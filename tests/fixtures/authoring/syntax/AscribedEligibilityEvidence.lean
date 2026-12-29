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


-- Append to AscribedEligibilityEvidence.lean after existing passing guards.
private def evidenceOf (k : FactKey ObjectId) : Option ParticipationEvidence :=
  match k.role with | .participation evidence => some evidence | _ => none

private def actualRelative43 (e : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (RestAndLeave.article43.key `supportRest) e).toOption
  let dev ← (query s `supportRest.development).toOption
  let reg ← (query s `supportRest.regulation).toOption
  let fac ← (query s `supportRest.facilities).toOption
  let worker ← (query s `supportRest.beneficiary).toOption
  let rest ← (query s `supportRest.resting).toOption
  let recup ← (query s `supportRest.recuperation).toOption
  let state ← (query s `supportRest.state).toOption
  let work ← (query s `supportRest.work).toOption
  let leave ← (query s `supportRest.leave).toOption
  let employee ← (query s `supportRest.employee).toOption
  let workingTime ← (query s `supportRest.workingTime).toOption
  let leaveSystem ← (query s `supportRest.leaveSystem).toOption
  let d ← dev.cursor.predication.toOption
  let r ← reg.cursor.predication.toOption
  let [d1,d2] ← (d.participationDemands event).toOption | none
  let [r1,r2] ← (r.participationDemands event).toOption | none
  let [d1Other,d2Other] ← (d.participationDemands other).toOption | none
  let [r1Other,r2Other] ← (r.participationDemands other).toOption | none
  let ds ← [d1,d2].mapM evidenceOf
  let rs ← [r1,r2].mapM evidenceOf
  let [dr,dc] := ds | none
  let [rw,rl] := rs | none
  let [rq] := dr.relative | none
  let [cq] := dc.relative | none
  guard (d.modality == some .duty && r.modality == some .duty &&
    dr.subject.occurrence == state.id && dc.subject == dr.subject &&
    rw.subject == dr.subject && rl.subject == dr.subject &&
    dr.role == .grammaticalSubject && dr.predicate.identity.isNone &&
    dc.predicate == dr.predicate && rw.predicate.identity.isNone &&
    dr.target.occurrence == fac.id && dc.target == dr.target &&
    rq.actual.predicate.occurrence == rest.id && cq.actual.predicate.occurrence == recup.id &&
    rq.actual.subject.any (·.occurrence == worker.id) && rq.actual.subject == cq.actual.subject &&
    rq.actual.object.isNone && cq.actual.object.isNone &&
    rq.clausalModifiers.isEmpty && cq.clausalModifiers.isEmpty &&
    rw.target.occurrence == workingTime.id && rl.target.occurrence == leaveSystem.id &&
    (rw.qualifiers.map (·.occurrence)).contains work.id &&
    (rw.qualifiers.map (·.occurrence)).contains employee.id &&
    (rl.qualifiers.map (·.occurrence)).contains leave.id &&
    (rl.qualifiers.map (·.occurrence)).contains employee.id &&
    rw.qualifiers.length == 2 && rl.qualifiers.length == 2 &&
    !(rw.qualifiers.map (·.occurrence)).contains leave.id &&
    !(rl.qualifiers.map (·.occurrence)).contains work.id &&
    rw.relative.isEmpty && rl.relative.isEmpty)
  -- Same source activity, independently observed participants and member scopes.
  guard (states.all fun scope => states.all fun first => states.all fun second =>
    let facts := [(d1,first),(d2,second),(r1,first),(r2,second)]
    ([d1,d2,r1,r2].map (fun k => k.participationReport scope facts)) ==
      [some ⟨scope,first⟩,some ⟨scope,second⟩,some ⟨scope,first⟩,some ⟨scope,second⟩] &&
    ([d1Other,d2Other,r1Other,r2Other].map (fun k => k.participationReport scope facts)) ==
      List.replicate 4 (some ⟨scope,.undetermined⟩))
  let wrongActor := {d1 with role := .participation {dr with subject := {dr.subject with identity := other}}}
  let wrongTarget := {d1 with role := .participation {dr with target := {dr.target with identity := other}}}
  let wrongRelative := {d1 with role := .participation {dr with relative := [cq]}}
  let wrongQual := {r1 with role := .participation {rw with qualifiers := rl.qualifiers}}
  let acl ← Cursor.at? s rq.actual.clause
  let changed := s.record.tree.rows.zipIdx.map fun (row,i) =>
    if i == acl.id then {row with grammar := {row.grammar with dependency := some .obj}} else row
  let wrong ← certify changed
  return d1.read [(wrongActor,.established),(wrongTarget,.established),(wrongRelative,.established)] ==
    .undetermined && r1.read [(wrongQual,.established)] == .undetermined &&
    wrong.index.text == s.record.tree.index.text && !validate s s.record.site changed
  ).getD false
#guard History.supportedEditions.all actualRelative43

private def actualRelative45 (e : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (MaterialAssistance.article45.key `developAssistanceSystems) e).toOption
  let dev ← (query s `developAssistanceSystems.development).toOption
  let needed ← (query s `developAssistanceSystems.needed).toOption
  let enjoy ← (query s `developAssistanceSystems.enjoy).toOption
  let recipient ← (query s `developAssistanceSystems.recipient).toOption
  let supported ← (query s `developAssistanceSystems.supportedRight).toOption
  let actor ← (query s `developAssistanceSystems.stateActor).toOption
  let insurance ← (query s `developAssistanceSystems.insurance).toOption
  let relief ← (query s `developAssistanceSystems.relief).toOption
  let medical ← (query s `developAssistanceSystems.medical).toOption
  let frame ← dev.cursor.predication.toOption
  let [i,r,m] ← (frame.participationDemands event).toOption | none
  let [iOther,rOther,mOther] ← (frame.participationDemands other).toOption | none
  let [ie,re,me] ← [i,r,m].mapM evidenceOf | none
  let [rq] := ie.relative | none
  let [nested] := rq.clausalModifiers | none
  guard (frame.modality == some .duty && ie.subject.occurrence == actor.id &&
    re.subject == ie.subject && me.subject == ie.subject &&
    ie.target.occurrence == insurance.id && re.target.occurrence == relief.id &&
    me.target.occurrence == medical.id && ie.relative == re.relative &&
    ie.relative == me.relative && rq.actual.predicate.occurrence == needed.id &&
    rq.actual.subject.isNone && nested.predicate.occurrence == enjoy.id &&
    nested.subject.any (·.occurrence == recipient.id) &&
    nested.object.any (·.occurrence == supported.id))
  let clause ← Cursor.at? s nested.clause
  let scope ← clause.parent?
  guard ((scope.adposition .advcl).any (fun (_,c) => c.id == clause.id) &&
    (scope.adposition .obl).isNone)
  let wrongRole := s.record.tree.rows.zipIdx.map fun (row,j) =>
    if j == clause.id then {row with grammar := {row.grammar with dependency := some .obl}} else row
  let wrongCategory := s.record.tree.rows.zipIdx.map fun (row,j) =>
    if j == clause.id then {row with grammar := {row.grammar with category := .lex .NOUN}} else row
  let changed ← certify wrongRole
  -- Some malformed category mutations may be rejected already by certify.
  guard (changed.index.text == s.record.tree.index.text && !validate s s.record.site wrongRole &&
    ((certify wrongCategory).isNone || !validate s s.record.site wrongCategory))
  let facts := [(i,FactStatus.established),(r,.negated)]
  let wrong := {i with role := .participation {ie with target := re.target}}
  let wrongActor := {i with role := .participation {ie with subject := {ie.subject with identity := other}}}
  return [i.read facts,r.read facts,m.read facts] == [.established,.negated,.undetermined] &&
    [iOther.read facts,rOther.read facts,mOther.read facts] == List.replicate 3 .undetermined &&
    i.read [(wrong,.established),(wrongActor,.established)] == .undetermined
  ).getD false
#guard History.supportedEditions.all actualRelative45



-- Append after actual-relative-extra; same actual source/history registry.
private def actualServices45 (e : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (MaterialAssistance.article45.key `servicesForMilitaryFamilies) e).toOption
  let support ← (query s `servicesForMilitaryFamilies.support).toOption
  let bereave ← (query s `servicesForMilitaryFamilies.bereavementSupport).toOption
  let care ← (query s `servicesForMilitaryFamilies.preferentialCare).toOption
  let disabled ← (query s `servicesForMilitaryFamilies.disabledServiceMember).toOption
  let livelihood ← (query s `servicesForMilitaryFamilies.livelihood).toOption
  let martyr ← (query s `servicesForMilitaryFamilies.martyrFamily).toOption
  let family ← (query s `servicesForMilitaryFamilies.serviceFamily).toOption
  let state ← (query s `servicesForMilitaryFamilies.supporterState).toOption
  let society ← (query s `servicesForMilitaryFamilies.supporterSociety).toOption
  let f1 ← support.cursor.predication.toOption
  let f2 ← bereave.cursor.predication.toOption
  let f3 ← care.cursor.predication.toOption
  let [b1] ← (f1.beneficiaryDemands event person).toOption | none
  let [b2] ← (f2.beneficiaryDemands event person).toOption | none
  let [b3] ← (f3.beneficiaryDemands event person).toOption | none
  let [wrongEvent] ← (f2.beneficiaryDemands other person).toOption | none
  let [wrongPerson] ← (f2.beneficiaryDemands event other).toOption | none
  let .classOnly c1 := b1.eligibility | none
  let .classOnly c2 := b2.eligibility | none
  let .classOnly c3 := b3.eligibility | none
  let [dState,dSoc] := b1.performance | none
  let [mState,mSoc] := b2.performance | none
  let [fState,fSoc] := b3.performance | none
  let ds ← dState.role |> fun role => match role with | .participation p => some p | _ => none
  let ms ← evidenceOf mState
  let fs ← evidenceOf fState
  let ss ← evidenceOf mSoc
  guard ([f1,f2,f3].all (fun f => f.modality == some .duty) &&
    b1.source.occurrence == disabled.id && b2.source.occurrence == martyr.id &&
    b3.source.occurrence == family.id && ds.target.occurrence == livelihood.id &&
    ds.qualifiers.map (·.occurrence) == [disabled.id] &&
    ms.target.occurrence == martyr.id && fs.target.occurrence == family.id &&
    ms.qualifiers.isEmpty && fs.qualifiers.isEmpty && ms.subject.occurrence == state.id &&
    ss.subject.occurrence == society.id && ms.beneficiary == some person &&
    c1.role == .state person b1.source.identity && c2.role == .state person b2.source.identity &&
    c3.role == .state person b3.source.identity)
  let truth := fun x y z =>
    let facts := [(c1,x),(c2,y),(c3,z)]
    [b1,b2,b3].map (fun b => b.eligibility.evaluate .established facts)
  guard (truth .established .negated .negated == [.established,.negated,.negated] &&
    truth .negated .established .negated == [.negated,.established,.negated] &&
    truth .negated .negated .undetermined == [.negated,.negated,.undetermined])
  let evidence := [(c1,FactStatus.negated),(c2,.established),(c3,.negated),
    (mState,.established),(mSoc,.negated)]
  let wrongBody := {c2 with role := .membership person other b2.source.identity}
  let wrongRole := {mState with role := .participation {ms with role := .thematic .source}}
  return [dState,dSoc,mState,mSoc,fState,fSoc].map (fun k => k.read evidence) ==
    [.undetermined,.undetermined,.established,.negated,.undetermined,.undetermined] &&
    wrongEvent.eligibility.evaluate .established evidence == .undetermined &&
    wrongPerson.eligibility.evaluate .established evidence == .undetermined &&
    (wrongEvent.performance ++ wrongPerson.performance).all (fun k => k.read evidence == .undetermined) &&
    c2.read [(wrongBody,.established)] == .undetermined &&
    mState.read [(wrongRole,.established)] == .undetermined
  ).getD false
#guard History.supportedEditions.all actualServices45

private def actualDisability45 (e : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (MaterialAssistance.article45.key `disabilitySupport) e).toOption
  let verb ← (query s `disabilitySupport.arrange).toOption
  let citizen ← (query s `disabilitySupport.beneficiary).toOption
  let visual ← (query s `disabilitySupport.visualDisability).toOption
  let hearing ← (query s `disabilitySupport.hearingDisability).toOption
  let speech ← (query s `disabilitySupport.speechDisability).toOption
  let additional ← (query s `disabilitySupport.otherDisability).toOption
  let has ← (query s `disabilitySupport.has).toOption
  let labor ← (query s `disabilitySupport.labor).toOption
  let life ← (query s `disabilitySupport.life).toOption
  let education ← (query s `disabilitySupport.education).toOption
  let state ← (query s `disabilitySupport.supporterState).toOption
  let society ← (query s `disabilitySupport.supporterSociety).toOption
  let f ← verb.cursor.predication.toOption
  let [l,v,d] ← (f.beneficiaryDemands event person).toOption | none
  let .conditioned lp := l.eligibility | none
  let .conditioned vp := v.eligibility | none
  let .conditioned dp := d.eligibility | none
  let [(xk,x),(yk,y),(zk,z),(ok,o),(ck,c)] := lp.demands | none
  let visualId ← visual.cursor.objectId.toOption
  let hearingId ← hearing.cursor.objectId.toOption
  let speechId ← speech.cursor.objectId.toOption
  let otherId ← additional.cursor.objectId.toOption
  let hasId ← has.cursor.objectId.toOption
  let citizenId ← citizen.cursor.objectId.toOption
  let [ls,lso] := l.performance | none
  let [vs,vso] := v.performance | none
  let [ds,dso] := d.performance | none
  let le ← evidenceOf ls
  let ve ← evidenceOf vs
  let de ← evidenceOf ds
  let dsoe ← evidenceOf dso
  guard (f.modality == some .duty && l.source.occurrence == citizen.id &&
    l.source == v.source && l.source == d.source && lp.demands == vp.demands &&
    lp.demands == dp.demands && lp.plan.inputs == [xk,yk,zk,ok,ck] &&
    x.occurrence == visual.id && y.occurrence == hearing.id && z.occurrence == speech.id &&
    o.occurrence == additional.id && c.occurrence == citizen.id &&
    x.role == .state person visualId && y.role == .state person hearingId &&
    z.role == .state person speechId && o.role == .relation person hasId otherId &&
    c.role == .state person citizenId && le.target.occurrence == labor.id &&
    ve.target.occurrence == life.id && de.target.occurrence == education.id &&
    de.subject.occurrence == state.id && dsoe.subject.occurrence == society.id &&
    de.beneficiary == some person && de.qualifiers == [l.source])
  guard (states.all fun cs => states.all fun xs => states.all fun ys => states.all fun zs => states.all fun os =>
    let facts := [(x,xs),(y,ys),(z,zs),(o,os),(c,cs)]
    let alt := xs.or (ys.or (zs.or os))
    let status := cs.and alt
    let pending := if status == .undetermined then
      (if alt == .undetermined then
        [(xk,xs),(yk,ys),(zk,zs),(ok,os)].filterMap (fun (k,v) => if v == .undetermined then some k else none)
       else []) ++ (if cs == .undetermined then [ck] else []) else []
    [l,v,d].all fun target =>
      target.eligibility.evaluate .established facts == status &&
      (target.eligibility.assessment .established facts).any fun report =>
        report.status == status && report.observations == [(xk,xs),(yk,ys),(zk,zs),(ok,os),(ck,cs)] &&
        report.pending == pending)
  let evidence := [(x,FactStatus.negated),(y,.negated),(z,.negated),(o,.established),(c,.established),
    (ds,.established),(dso,.negated)]
  let wrongEvent ← (f.beneficiaryDemands other person).toOption
  let wrongPerson ← (f.beneficiaryDemands event other).toOption
  let wrongBody := {c with role := .membership person other citizenId}
  let wrongOther := {o with role := .relation person hasId citizenId}
  let wrongSource := {o with occurrence := o.occurrence+1}
  let wrongRole := {ds with role := .participation {de with role := .thematic .source}}
  return [l,v,d].all (fun target => target.eligibility.evaluate .established evidence == .established) &&
    [ls,lso,vs,vso,ds,dso].map (fun k => k.read evidence) ==
      [.undetermined,.undetermined,.undetermined,.undetermined,.established,.negated] &&
    (wrongEvent ++ wrongPerson).all (fun target =>
      target.eligibility.evaluate .established evidence == .undetermined &&
      target.performance.all (fun k => k.read evidence == .undetermined)) &&
    c.read [(wrongBody,.established)] == .undetermined &&
    o.read [(wrongOther,.established),(wrongSource,.established)] == .undetermined &&
    ds.read [(wrongRole,.established)] == .undetermined
  ).getD false
#guard History.supportedEditions.all actualDisability45
