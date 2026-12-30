-- @audit-tag autonomous-owner-scope
import CnLaw.Kernel.Syntax.Tree.NominalEligibility
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«0-Preamble».«001-HistoricalOrigins»
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Semantics.Constitution.«0-Preamble».«006-SocialistTransformation»
import CnLaw.Semantics.Constitution.«0-Preamble».«011-EthnicRelations»
import CnLaw.Semantics.Constitution.«0-Preamble».«013-ConstitutionalStatusAndDuty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«006-EconomicSystem»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«008-CollectiveEconomy»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«010-Land»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«012-PublicProperty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«078-CongressLegislativeReservation»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«095-LocalInstitutions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«096-LocalCongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«112-AutonomousOrganComposition»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«113-AutonomousRepresentation»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«114-AutonomousExecutiveOffices»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«115-AutonomousPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«116-AutonomousLegislation»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«121-AutonomousLanguageUse»

namespace NativeAutonomousOwnerScope
open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Quantitative CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution StateInstitution Tests.Sources.HistoricalCorpus

private def inputs := [
  CnLaw.Semantics.Constitution.Preamble.Paragraph01.preamble,
  CnLaw.Semantics.Constitution.Preamble.Paragraph05.preamble,
  CnLaw.Semantics.Constitution.Preamble.Paragraph06.preamble,
  CnLaw.Semantics.Constitution.Preamble.Paragraph11.preamble,
  CnLaw.Semantics.Constitution.Preamble.Paragraph13.preamble,
  CnLaw.Semantics.Constitution.GeneralPrinciple.article1,
  CnLaw.Semantics.Constitution.GeneralPrinciple.article2,
  CnLaw.Semantics.Constitution.EthnicRelations.article4,
  CnLaw.Semantics.Constitution.RuleOfLaw.article5,
  CnLaw.Semantics.Constitution.EconomicSystem.article6,
  CnLaw.Semantics.Constitution.CollectiveEconomy.article8,
  CnLaw.Semantics.Constitution.Land.article10,
  CnLaw.Semantics.Constitution.PublicProperty.article12,
  CnLaw.Semantics.Constitution.PrivateProperty.article13,
  CnLaw.Semantics.Constitution.GeneralPrinciple.article30,
  CnLaw.Semantics.Constitution.CongressStatus.article57,
  CnLaw.Semantics.Constitution.CongressLegislativeReservation.article78,
  CnLaw.Semantics.Constitution.LocalInstitutions.article95,
  CnLaw.Semantics.Constitution.LocalCongressStatus.article96,
  CnLaw.Semantics.Constitution.StateInstitution.article112,
  CnLaw.Semantics.Constitution.StateInstitution.article113,
  CnLaw.Semantics.Constitution.StateInstitution.article114,
  CnLaw.Semantics.Constitution.StateInstitution.article115,
  CnLaw.Semantics.Constitution.StateInstitution.article116,
  CnLaw.Semantics.Constitution.StateInstitution.article121]
private def database := (registryFor inputs).toOption
private def territorySystem : ObjectId := ⟨"cn.classification.administrative-division"⟩
private def territory (suffix : String) : ObjectRef :=
  .category territorySystem ⟨"cn.category.administrative-division." ++ suffix⟩
private def field {db : Registry Edition} {key : ProvisionId} (s : Selected db key) (name : Lean.Name) : Option (Cursor s) :=
  (query s name).toOption.map (·.cursor)

private def territoryRoles (e : Edition) : Option Bool := do
  let db ← database
  let representation ← (db.atEdition (article113.key `representation) e).toOption
  let office ← (db.atEdition (article114.key `executiveOffice) e).toOption
  let powers ← (db.atEdition (article115.key `autonomyPowers) e).toOption
  let origin ← (db.atEdition (article112.key `autonomousComposition) e).toOption
  let [region,prefecture,county] ← [`representation.regionKind,`representation.prefectureKind,`representation.countyKind].mapM (field representation) | none
  let [r,p,c] ← [`executiveOffice.regionKind,`executiveOffice.prefectureKind,`executiveOffice.countyKind].mapM (field office) | none
  let [chair,governor,head] ← [`executiveOffice.chair,`executiveOffice.governor,`executiveOffice.magistrate].mapM (field office) | none
  let [rr,rp,rc] ← [r,p,c].mapM Cursor.parent? | none
  let [ch,gh,mh] ← [chair,governor,head].mapM Cursor.parent? | none
  let sourceAgency ← field origin `autonomousComposition.autonomyOrganRole
  let agency ← field powers `autonomyPowers.agency
  return (← [region,prefecture,county].mapM (fun x => x.objectReference.toOption)) ==
      [territory "autonomous-region",territory "autonomous-prefecture",territory "autonomous-county"] &&
    (← [r,p,c].mapM (fun x => x.objectReference.toOption)) ==
      [territory "autonomous-region",territory "autonomous-prefecture",territory "autonomous-county"] &&
    rr.id == ch.id && rp.id == gh.id && rc.id == mh.id && rr.id != rp.id && rp.id != rc.id &&
    agency.objectReference.toOption == sourceAgency.objectReference.toOption &&
    agency.objectReference.toOption == some (.category ⟨"cn.classification.state-organ"⟩
      ⟨"prc.ethnic_autonomous_area.autonomy_organ"⟩)

#guard supportedEditions.all fun e => territoryRoles e == some true

-- The origin territory group from the same source is distributively
-- attached to both regulations. A category alone proves no parent relation.
private def approvalScope (e : Edition) : Option Bool := do
  let db ← database
  let national ← (db.atEdition (article116.key `regionApproval) e).toOption
  let localRule ← (db.atEdition (article116.key `lowerApproval) e).toOption
  let nRoot ← field national `regionApproval
  let lRoot ← field localRule `lowerApproval
  let ns ← nRoot.role .nsubj
  let ls ← lRoot.role .nsubj
  let nr ← field national `regionApproval.originRegion
  let lp ← field localRule `lowerApproval.originPrefecture
  let lc ← field localRule `lowerApproval.originCounty
  let nMembers ← ns.nominalSelections.toOption
  let lMembers ← ls.nominalSelections.toOption
  guard (nMembers.length == 2 && lMembers.length == 2)
  let qualified := fun (member : NominalSelection national) (id : Nat) =>
    !member.collective && member.shared.any (fun range => range.node.start ≤ id && id ≤ range.id)
  let localQualified := fun (member : NominalSelection localRule) (id : Nat) =>
    !member.collective && member.shared.any (fun range => range.node.start ≤ id && id ≤ range.id)
  return nr.objectReference.toOption == some (territory "autonomous-region") &&
    lp.objectReference.toOption == some (territory "autonomous-prefecture") &&
    lc.objectReference.toOption == some (territory "autonomous-county") &&
    nMembers.all (fun x => qualified x nr.id) &&
    lMembers.all (fun x => localQualified x lp.id && localQualified x lc.id) &&
    decide ((nMembers.map (·.head.id)).Nodup) && decide ((lMembers.map (·.head.id)).Nodup)

#guard supportedEditions.all fun e => approvalScope e == some true

-- Uses the same generic nominal quantity reader as Art139; no
-- specific number or language is inferred from the indefinite numeral.
private def languageScope (e : Edition) : Option Bool := do
  let db ← database
  let selected ← (db.atEdition (article121.key `languageUse) e).toOption
  let area ← field selected `languageUse.agencyArea
  let anchor ← (selected.syntaxEndpoint `agencyArea).toOption
  let own ← field selected `languageUse.ownArea
  let localArea ← field selected `languageUse.localArea
  let useVerb ← field selected `languageUse.use
  let minimum ← field selected `languageUse.minimum
  let root ← (query selected `languageUse).toOption
  let (inputs,_) ← root.conditionInputs.toOption
  let frame ← (useVerb.predicateContentFor none).toOption
  let window ← articlePreparedWindows.windowForReference? selected.ref
  let event : DatedOccurrenceKey Nat := ⟨⟨"fixture.languageUse"⟩,window.begins⟩
  let actor : ObjectId := ⟨"fixture.autonomousOrgan"⟩
  let demand ← (frame.nominalQuantityDemand event actor).toOption
  let basis : Basis := ⟨actor.key,"language-script-count"⟩
  let sample := fun n => (⟨n,.count,basis,event.event.key⟩ : QuantitySample)
  let evaluate := fun rows => demand.assess event.event.key basis rows
  return area.id == anchor.id &&
    own.binding.bind (·.meaning) == some (.referentConstraint (.sameFromSource `agencyArea)) &&
    localArea.binding.bind (·.meaning) == some (.referentConstraint (.sameFromSource `agencyArea)) &&
    inputs.inputs.contains `languageUse.execute && inputs.inputs.contains `languageUse.prescription &&
    demand.key.occurrence == minimum.id && demand.limit == 1 && demand.unit == .count &&
    evaluate [(demand.key,sample 0)] == .negated &&
    evaluate [(demand.key,sample 1)] == .established &&
    evaluate [(demand.key,sample 4)] == .established &&
    evaluate [] == .undetermined &&
    evaluate [(demand.key,{sample 1 with unit := .calendarDay})] == .undetermined &&
    evaluate [(demand.key,sample 1),(demand.key,sample 2)] == .undetermined &&
    evaluate [({demand.key with instanceId := {event with event := ⟨"fixture.other"⟩}},sample 1)] == .undetermined

#guard supportedEditions.all fun e => languageScope e == some true
end NativeAutonomousOwnerScope
