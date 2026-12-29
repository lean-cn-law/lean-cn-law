import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«052-UnityDuties»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«056-TaxDuty»

/-! Actual retained source: qualified holders, independent coordinated duties,
statutory basis, individual applicability and observed performance. -/
namespace CnLaw.AscribedConductEvidence
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax.Static CnLaw.Semantics.Constitution
private def inputs := [GeneralPrinciple.article1, EthnicRelations.article4,
  RuleOfLaw.article5, PrivateProperty.article13, UnityDuties.article52, TaxDuty.article56]
private def evidenceStates : List FactStatus := [.established,.negated,.undetermined]
private def evidencePerson : ObjectId := ⟨"person"⟩
private def evidenceEvent : ObjectId := ⟨"event"⟩
private def evidenceOther : ObjectId := ⟨"other"⟩
private def evidenceTax : ObjectId := ⟨"tax"⟩
private def evidenceProvision : ObjectId := ⟨"provision"⟩
private def evidence52 (e : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (UnityDuties.article52.key `maintainUnity) e).toOption
  let root ← (query s `maintainUnity).toOption
  let verb ← (query s `maintainUnity.maintain).toOption
  let a ← (root.cursor.ascribedAction verb.cursor).toOption
  let holder ← (a.qualifiedHolder evidenceEvent evidencePerson).toOption
  let [first,second] ← (a.memberConduct evidenceEvent evidencePerson).toOption | none
  guard ((a.statutoryConduct evidenceEvent evidencePerson evidenceProvision evidenceTax).toOption.isNone)
  guard (first.read [(first,.established),(first,.established)] == .undetermined && second.read [] == .undetermined)
  let country ← (query s `maintainUnity.country).toOption
  let citizen ← (query s `maintainUnity.citizen).toOption
  let countryId ← country.cursor.objectId.toOption
  let citizenId ← citizen.cursor.identity
  guard (holder.role == .membership evidencePerson countryId citizenId &&
    holder.occurrence == a.position.holder.id)
  let obj ← a.object
  let group ← obj.projectedGroup
  let [p,q] := group.members | return false
  guard (first.occurrence == p.id && second.occurrence == q.id && first != second)
  let firstHead ← p.nominalHead.toOption
  let secondHead ← q.nominalHead.toOption
  let state ← (query s `maintainUnity.state).toOption
  let community ← (query s `maintainUnity.community).toOption
  let national ← (query s `maintainUnity.nationwide).toOption
  let quantifier ← (query s `maintainUnity.everyCommunity).toOption
  let aModifier ← (p.nominalModifier .nmod).toOption.bind id
  let bModifier ← (q.nominalModifier .nmod).toOption.bind id
  guard ((aModifier.nominalHead.toOption.map (·.id)) == some state.id &&
    (bModifier.nominalHead.toOption.map (·.id)) == some community.id &&
    ((bModifier.nominalModifier .nmod).toOption.bind id).any (fun n =>
      (n.nominalHead.toOption.map (·.id)) == some national.id))
  guard ((quantifier.cursor.binding.bind (·.meaning)) == some (.quantifier .universal) &&
    bModifier.node.start ≤ quantifier.id && quantifier.id < community.id)
  let operation ← verb.cursor.objectId.toOption
  let one ← firstHead.objectId.toOption
  let two ← secondHead.objectId.toOption
  guard (first.role == .relation evidencePerson operation one && second.role == .relation evidencePerson operation two)
  guard (evidenceStates.all fun force => evidenceStates.all fun m =>
    evidenceStates.all fun x => evidenceStates.all fun y =>
      let facts := [(holder,m),(first,x),(second,y)]
      (a.holderEligibility root evidenceEvent evidencePerson force facts).toOption == some (force.and m) &&
        first.read facts == x && second.read facts == y)
  let wrongFirst := {first with instanceId := evidenceOther}
  let wrongSecond := {second with instanceId := evidenceOther}
  guard (first.read [(wrongFirst,.established),(second,.established)] == .undetermined &&
    second.read [(first,.established),(wrongSecond,.established)] == .undetermined)
  let [otherFirst,otherSecond] ← (a.memberConduct evidenceEvent evidenceOther).toOption | none
  guard (first.read [(otherFirst,.established)] == .undetermined &&
    second.read [(otherSecond,.established)] == .undetermined)
  return true).getD false
private def evidence56 (e : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (TaxDuty.article56.key `taxation) e).toOption
  let root ← (query s `taxation).toOption
  let verb ← (query s `taxation.payTax).toOption
  let a ← (root.cursor.ascribedAction verb.cursor).toOption
  let membership ← (a.qualifiedHolder evidenceEvent evidencePerson).toOption
  let d ← (a.statutoryConduct evidenceEvent evidencePerson evidenceProvision evidenceTax).toOption
  guard ((a.memberConduct evidenceEvent evidencePerson).toOption.isNone)
  let law ← (query s `taxation.law).toOption
  let lawId ← law.cursor.objectId.toOption
  let op ← verb.cursor.objectId.toOption
  guard (d.authority.occurrence == law.id && d.applicability.occurrence == law.id && d.performance.occurrence == verb.id &&
    d.authority.role == .statutoryBasis lawId evidenceProvision evidenceTax &&
    d.applicability.role == .applicability lawId (some evidenceProvision) op evidencePerson evidenceTax &&
    d.performance.role == .qualifiedRelation evidencePerson op evidenceProvision evidenceTax)
  let cases := evidenceStates.all fun force => evidenceStates.all fun m => evidenceStates.all fun statute =>
    evidenceStates.all fun applicable => evidenceStates.all fun payment =>
      let facts := [(membership,m),(d.authority,statute),(d.applicability,applicable),(d.performance,payment)]
      let eligible := force.and m
      let due := (eligible.and statute).and applicable
      (a.holderEligibility root evidenceEvent evidencePerson force facts).toOption == some eligible &&
        (d.evaluate eligible facts) == ⟨eligible,statute,applicable,payment,due.and payment⟩
  guard cases
  let wrongBasis := {d.authority with role := .statutoryBasis evidenceOther evidenceProvision evidenceTax}
  guard (d.authority.read [(wrongBasis,.established)] == .undetermined &&
    d.applicability.read [(d.applicability,.established),(d.applicability,.negated)] == .undetermined)
  for (event,person,provision,matter) in [(evidenceOther,evidencePerson,evidenceProvision,evidenceTax),
      (evidenceEvent,evidenceOther,evidenceProvision,evidenceTax),(evidenceEvent,evidencePerson,evidenceOther,evidenceTax),
      (evidenceEvent,evidencePerson,evidenceProvision,evidenceOther)] do
    let wrong ← (a.statutoryConduct event person provision matter).toOption
    guard (d.authority.read [(wrong.authority,.established)] ==
      (if person != evidencePerson then .established else .undetermined) &&
      d.applicability.read [(wrong.applicability,.established)] == .undetermined &&
      d.performance.read [(wrong.performance,.established)] == .undetermined)
  return true).getD false
#guard History.supportedEditions.all evidence52
#guard History.supportedEditions.all evidence56
#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites inputs UnityDuties.article52 (fun _ index =>
  (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.childSpellings index).any fun parts =>
    parts.contains ["中华人民共和国公民","有维护国家统一和全国各民族团结的义务","。"] &&
    parts.contains ["维护","国家统一和全国各民族团结"] &&
    parts.contains ["国家统一","和","全国各民族团结"] &&
    parts.contains ["国家","统一"] && parts.contains ["全国各民族","团结"] &&
    parts.contains ["全国","各民族"] && parts.contains ["各","民族"])).any (·.length == 6)
#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites inputs TaxDuty.article56 (fun _ index =>
  (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.childSpellings index).any fun parts =>
    parts.contains ["中华人民共和国公民","有依照法律纳税的义务","。"] &&
    parts.contains ["中华人民共和国","公民"] &&
    parts.contains ["有","依照法律纳税的义务"] && parts.contains ["依照法律纳税的","义务"] &&
    parts.contains ["依照法律纳税","的"] && parts.contains ["依照法律","纳税"] &&
    parts.contains ["依照","法律"])).any (·.length == 6)
end CnLaw.AscribedConductEvidence