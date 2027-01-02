-- @audit-tag supervisory-source-geometry
import CnLaw.Kernel.Syntax.Tree.QualifiedOwner
import CnLaw.Kernel.Syntax.Tree.Quantity
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«0-Preamble».«001-HistoricalOrigins»
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Semantics.Constitution.«0-Preamble».«006-SocialistTransformation»
import CnLaw.Semantics.Constitution.«0-Preamble».«011-EthnicRelations»
import CnLaw.Semantics.Constitution.«0-Preamble».«013-ConstitutionalStatusAndDuty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«031-SpecialAdministrativeRegions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«059-CongressComposition»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«060-CongressTerm»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«085-StateCouncilIdentity»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«065-StandingCommitteeComposition»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«068-StandingCommitteeLeadership»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«069-StandingCommitteeAccountability»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«070-SpecialCommittees»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«072-ProposalRights»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«112-AutonomousOrganComposition»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«123-SupervisoryIdentity»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«124-SupervisoryOrganization»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«125-SupervisoryLeadership»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«126-SupervisoryAccountability»

namespace CheckGroupBSourceGeometry
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization
open CnLaw.Semantics.Constitution
open SupervisoryIdentity SupervisoryOrganization SupervisoryLeadership SupervisoryAccountability
open Tests.Sources.HistoricalCorpus
private def articles := [CnLaw.Semantics.Constitution.Preamble.Paragraph01.preamble,
  CnLaw.Semantics.Constitution.Preamble.Paragraph05.preamble,
  CnLaw.Semantics.Constitution.Preamble.Paragraph06.preamble,
  CnLaw.Semantics.Constitution.Preamble.Paragraph11.preamble,
  CnLaw.Semantics.Constitution.Preamble.Paragraph13.preamble,
  CnLaw.Semantics.Constitution.GeneralPrinciple.article1,
  CnLaw.Semantics.Constitution.GeneralPrinciple.article2,
  CnLaw.Semantics.Constitution.GeneralPrinciple.article3,
  CnLaw.Semantics.Constitution.EthnicRelations.article4,
  CnLaw.Semantics.Constitution.RuleOfLaw.article5,
  CnLaw.Semantics.Constitution.GeneralPrinciple.article30,
  CnLaw.Semantics.Constitution.GeneralPrinciple.article31,
  CnLaw.Semantics.Constitution.CongressStatus.article57,
  CnLaw.Semantics.Constitution.CongressComposition.article59,
  CnLaw.Semantics.Constitution.CongressTerm.article60,
  CnLaw.Semantics.Constitution.StandingCommitteeComposition.article65,
  CnLaw.Semantics.Constitution.StandingCommitteeLeadership.article68,
  CnLaw.Semantics.Constitution.StandingCommitteeAccountability.article69,
  CnLaw.Semantics.Constitution.SpecialCommittees.article70,
  CnLaw.Semantics.Constitution.ProposalRights.article72,
  CnLaw.Semantics.Constitution.StateInstitution.article112,
  CnLaw.Semantics.Constitution.SupervisoryIdentity.article123,
  CnLaw.Semantics.Constitution.SupervisoryOrganization.article124,
  CnLaw.Semantics.Constitution.SupervisoryLeadership.article125,
  CnLaw.Semantics.Constitution.SupervisoryAccountability.article126]

private def db := (registryFor articles).toOption
private def loc {r : Registry Edition} {key : ProvisionId} (s : Selected r key)
    (name : Lean.Name) : Option (Cursor s) := (query s name).toOption.map (·.cursor)
private def system : ObjectId := ⟨"cn.classification.state-organ"⟩
private def supervision : ObjectRef := .category system ⟨"prc.supervision_organ"⟩
private def localCommission : ObjectRef := .category system ⟨"prc.local_supervision_commission"⟩
private def nsc : ObjectRef := .object ⟨"cn-nsc"⟩
private def sourceCounts : List (Article Edition Label Bindings × Nat) :=
  [(article123,1),(article124,5),(article125,2),(article126,2)]
#guard sourceCounts.all fun (a,n) =>
  (checkedSitesAt articles a .amended2018).any (fun rows =>
    rows.length == n && rows.all (fun r => r.source.provision.edition == "2018-03-11")) &&
  [Edition.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004].all
    (fun e => (indexed a e).any List.isEmpty)

-- Class definition, universal scope, same typed reference; no concrete member.
#guard (show Option Bool from do
  let db ← db
  let s ← (db.atEdition (article123.key `identity) .amended2018).toOption
  let commissions ← loc s `identity.commissions
  let organ ← loc s `identity.supervisory
  let level ← loc s `identity.levels
  let cop ← loc s `identity.classification
  return commissions.objectReference.toOption == some supervision &&
    organ.objectReference.toOption == some supervision &&
    commissions.objectId.toOption.isNone &&
    (commissions.categoryKeyFor system).toOption == some ⟨"prc.supervision_organ"⟩ &&
    (commissions.categoryKeyFor ⟨"fixture.wrong-system"⟩).toOption.isNone &&
    (level.binding.bind (·.meaning)) == some (.quantifier .universal) &&
    cop.modality == some .definition).getD false

-- National institution, local category, and explicit each-level scope.
#guard (show Option Bool from do
  let db ← db
  let s ← (db.atEdition (article124.key `establishment) .amended2018).toOption
  let v ← loc s `establishment.establish
  let p ← (v.predicateContentFor none).toOption
  let target ← p.object
  let [national,localMember] := (← target.nominalSelections.toOption) | none
  let level ← loc s `establishment.levels
  return national.head.objectReference.toOption == some nsc &&
    localMember.head.objectReference.toOption == some localCommission &&
    localMember.head.objectId.toOption.isNone &&
    localMember.member.node.start ≤ level.id && level.id < localMember.member.id &&
    (level.binding.bind (·.meaning)) == some (.quantifier .universal)).getD false

-- Ranking is definition, not exercise of authority.
#guard (show Option Bool from do
  let db ← db
  let s ← (db.atEdition (article125.key `highest) .amended2018).toOption
  let cop ← loc s `highest.classification
  let root ← cop.parent?
  let [frame] := (← root.copularPredications.toOption) | none
  let subject ← frame.subject
  let head ← subject.nominalHead.toOption
  let rank ← loc s `highest.rank
  let qualifiers ← (frame.nominal.nominalDependents (· == .amod)).toOption
  return frame.copula.id == cop.id && cop.modality == some .definition &&
    head.objectReference.toOption == some nsc &&
    frame.head.objectReference.toOption == some supervision &&
    qualifiers.map (·.id) == [rank.id]).getD false

-- Two actual leadership clauses; independent own subject and work owner.
#guard (show Option Bool from do
  let db ← db
  let s ← (db.atEdition (article125.key `leadership) .amended2018).toOption
  let a ← loc s `leadership.lead
  let b ← loc s `leadership.leadUpper
  let first ← (a.predicateContentFor none).toOption
  let second ← (b.predicateContentFor none).toOption
  let fs ← first.subject
  let ss ← second.subject
  let fo ← first.object
  let so ← second.object
  let fh ← fs.nominalHead.toOption
  let sh ← ss.nominalHead.toOption
  let fw ← fo.nominalHead.toOption
  let sw ← so.nominalHead.toOption
  let some fq := (← (fo.nominalModifier .nmod).toOption) | none
  let some sq := (← (so.nominalModifier .nmod).toOption) | none
  let localOwner ← fq.nominalHead.toOption
  let subordinate ← sq.nominalHead.toOption
  let upper ← loc s `leadership.upper
  let lower ← loc s `leadership.lower
  return a.id != b.id && a.objectId.toOption == b.objectId.toOption &&
    a.objectId.toOption == some ⟨"cn.action.lead"⟩ &&
    fh.objectReference.toOption == some nsc &&
    sh.objectReference.toOption == some supervision &&
    localOwner.objectReference.toOption == some localCommission &&
    subordinate.objectReference.toOption == some supervision &&
    fw.id != sw.id && fw.objectId.toOption == sw.objectId.toOption &&
    ss.node.start ≤ upper.id && upper.id < ss.id &&
    sq.node.start ≤ lower.id && lower.id < sq.id &&
    upper.objectId.toOption == some ⟨"cn.relation.superiorLevel"⟩ &&
    lower.objectId.toOption == upper.objectId.toOption &&
    upper.node.row.grammar.slot == some (.participant ⟨"role.superior"⟩) &&
    lower.node.row.grammar.slot == some (.participant ⟨"role.subordinate"⟩)).getD false

-- Actual duty towards both national bodies.
#guard (show Option Bool from do
  let db ← db
  let s ← (db.atEdition (article126.key `nationalAccountability) .amended2018).toOption
  let v ← loc s `nationalAccountability.responsibility
  let p ← (v.predicateContentFor none).toOption
  let subject ← p.subject
  let head ← subject.nominalHead.toOption
  let modal ← p.modal
  let [oblique] := p.obliques | none
  let (marker,body) ← oblique.adposition .obl
  let members ← body.nominalSelections.toOption
  let refs ← members.mapM fun m => m.head.objectReference.toOption
  return modal.modality == some .duty && head.objectReference.toOption == some nsc &&
    marker.binding.bind (·.meaning) == some (.participantRole .recipient) &&
    refs == [.object ⟨"cn-npc"⟩,.object ⟨"cn-npcsc"⟩] &&
    v.objectId.toOption == some ⟨"cn.constitution.art69.responsibility"⟩).getD false

-- Local creating organ ACL refers to actual subject; immediate superior
-- is not arbitrary upper. This verifies geometry, not fact performance.
#guard (show Option Bool from do
  let db ← db
  let s ← (db.atEdition (article126.key `localAccountability) .amended2018).toOption
  let v ← loc s `localAccountability.responsibility
  let p ← (v.predicateContentFor none).toOption
  let subject ← p.subject
  let head ← subject.nominalHead.toOption
  let [oblique] := p.obliques | none
  let (marker,body) ← oblique.adposition .obl
  let [creator,superior] := (← body.nominalSelections.toOption) | none
  let [acl] := creator.dependents.filter (fun c => c.node.row.grammar.dependency == some .acl) | none
  let [created] := (← acl.relativePredications.toOption) | none
  let pronoun ← loc s `localAccountability.antecedent
  let ref ← pronoun.positiveReferent.toOption
  let upper ← loc s `localAccountability.upper
  return head.objectReference.toOption == some localCommission &&
    ref.antecedent.id == subject.id &&
    created.object.any (fun c => c.id == pronoun.id) &&
    created.predicate.objectId.toOption == some ⟨"cn.constitution.art3.formedByCongress"⟩ &&
    marker.binding.bind (·.meaning) == some (.participantRole .recipient) &&
    creator.head.objectReference.toOption == some (.category system ⟨"cn.constitution.statePowerOrgan"⟩) &&
    creator.head.node.row.grammar.slot == some (.participant ⟨"role.creator"⟩) &&
    pronoun.node.row.grammar.slot == some (.participant ⟨"role.created"⟩) &&
    subject.node.row.grammar.slot == some (.participant ⟨"role.subordinate"⟩) &&
    superior.head.objectReference.toOption == some supervision &&
    superior.member.node.start ≤ upper.id && upper.id < superior.member.id &&
    upper.objectId.toOption == some ⟨"cn.relation.immediateSuperiorLevel"⟩ &&
    upper.node.row.grammar.slot == some (.participant ⟨"role.superior"⟩)).getD false


-- Shared directed source: national concrete compatibility and typed view
-- agree on exactly the same actual recipient occurrence. The qualified
-- local source cannot be converted to an unqualified concrete action.
#guard (show Option Bool from do
  let db ← db
  let s ← (db.atEdition (article126.key `nationalAccountability) .amended2018).toOption
  let v ← loc s `nationalAccountability.responsibility
  let content ← (v.predicateContentFor none).toOption
  let source ← content.directedSource.toOption
  let typed ← source.qualified.toOption
  let strict ← source.concrete.toOption
  let [congress,standing] := typed.recipients | none
  return typed.source.predicate.id == strict.predicate.id &&
    typed.source.kind == strict.kind && typed.source.addressee.id == strict.addressee.id &&
    typed.actor.head.identity == .object strict.actor &&
    [congress.head.identity,standing.head.identity] == strict.recipients.map ObjectRef.object &&
    congress.head.occurrence != standing.head.occurrence &&
    congress.qualifiers.nominal.isEmpty && congress.qualifiers.relative.isEmpty &&
    standing.qualifiers.nominal.isEmpty && standing.qualifiers.relative.isEmpty).getD false

#guard (show Option Bool from do
  let db ← db
  let s ← (db.atEdition (article126.key `localAccountability) .amended2018).toOption
  let v ← loc s `localAccountability.responsibility
  let content ← (v.predicateContentFor none).toOption
  let source ← content.directedSource.toOption
  let typed ← source.qualified.toOption
  let [creator,superior] := typed.recipients | none
  let [acl] := creator.qualifiers.relative | none
  let [upper] := superior.qualifiers.nominal | none
  let pronoun ← loc s `localAccountability.antecedent
  let ref ← pronoun.positiveReferent.toOption
  return typed.actor.head.identity == localCommission &&
    typed.actor.head.occurrence == (← (← source.subject.nominalHead.toOption).referenceOccurrence.toOption).occurrence &&
    source.concrete.toOption.isNone &&
    creator.head.occurrence != superior.head.occurrence &&
    creator.qualifiers.nominal.isEmpty && superior.qualifiers.relative.isEmpty &&
    acl.governor.occurrence == creator.head.occurrence &&
    acl.frame.predicate.objectId.toOption == some ⟨"cn.constitution.art3.formedByCongress"⟩ &&
    creator.head.identity == .category system ⟨"cn.constitution.statePowerOrgan"⟩ &&
    acl.frame.object.any (fun obj => obj.id == pronoun.id) &&
    ref.antecedent.id == source.subject.id &&
    upper.governor == superior.head.occurrence &&
    upper.member.identity == .object ⟨"cn.relation.immediateSuperiorLevel"⟩).getD false

-- Real first source: local range is scoped to the selected local category, not national identity.
#guard (show Option Bool from do
  let db ← db
  let s ← (db.atEdition (article124.key `establishment) .amended2018).toOption
  let v ← loc s `establishment.establish
  let p ← (v.predicateContentFor none).toOption
  let target ← p.object
  let [national,localMember] := (← target.nominalSelections.toOption) | none
  let range ← loc s `establishment.level
  let level ← loc s `establishment.levels
  return range.objectId.toOption == some ⟨"cn.constitution.localLevel"⟩ &&
    localMember.member.node.start ≤ range.id && range.id < level.id &&
    level.id < localMember.member.id &&
    !(national.member.node.start ≤ range.id && range.id ≤ national.member.id)).getD false

-- A bare same-spelling model is not a legal citation. The full registry
-- contains both the national congress rank and the supervisory rank.
private def rankRegistry := (registryFor (articles ++ [
  StateInstitution.article62, StateCouncilIdentity.article85])).toOption

#guard supportedEditions.all fun e => (show Option Bool from do
  let db ← rankRegistry
  let r62 ← (db.atEdition (StateInstitution.article62.key `powers) e).toOption
  let r85 ← (db.atEdition (StateCouncilIdentity.article85.key `identity) e).toOption
  let source ← (db.atEdition (CongressStatus.article57.key `highest) e).toOption
  let rank ← loc source `highest.rank
  let one ← loc r62 `powers.residualRank
  let two ← loc r85 `identity.rank
  let read ← db.modelWithOrigin
  let first ← (read (StateInstitution.article62.key `powers) e `powers.residualRank).toOption
  let second ← (read (StateCouncilIdentity.article85.key `identity) e `identity.rank).toOption
  let actual := CongressStatus.article57.key `highest
  let exactOrigin := fun (trace : ModelResolution Bindings) =>
    trace.steps.getLast?.any (fun step => step.owner == actual &&
      step.evidence.any (fun witness => witness.site == source.record.site))
  return rank.objectId.toOption == some ⟨"cn.constitution.art57.highest"⟩ &&
    one.objectId.toOption == rank.objectId.toOption && two.objectId.toOption == rank.objectId.toOption &&
    exactOrigin first && exactOrigin second).getD false

#guard (show Option Bool from do
  let db ← rankRegistry
  let caller := StateInstitution.article62.key `powers
  let e := Edition.amended2018
  let .error .conflict := db.model caller e `highest.rank | none
  let [congress] ← (db.model caller e `CnLaw.Semantics.Constitution.CongressStatus.highest.rank).toOption | none
  let [commission] ← (db.model caller e `CnLaw.Semantics.Constitution.SupervisoryLeadership.highest.rank).toOption | none
  let read ← db.modelWithOrigin
  let congressTrace ← (read caller e `CnLaw.Semantics.Constitution.CongressStatus.highest.rank).toOption
  let commissionTrace ← (read caller e `CnLaw.Semantics.Constitution.SupervisoryLeadership.highest.rank).toOption
  return congress.identity == commission.identity &&
    congressTrace.steps.head?.any (·.owner == CongressStatus.article57.key `highest) &&
    commissionTrace.steps.head?.any (·.owner == SupervisoryLeadership.article125.key `highest)).getD false

end CheckGroupBSourceGeometry
