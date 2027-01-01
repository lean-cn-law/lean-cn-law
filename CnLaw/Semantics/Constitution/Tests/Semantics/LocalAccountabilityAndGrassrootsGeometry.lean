-- @audit-tag local-accountability-grassroots-geometry
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«0-Preamble».«001-HistoricalOrigins»
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Semantics.Constitution.«0-Preamble».«006-SocialistTransformation»
import CnLaw.Semantics.Constitution.«0-Preamble».«011-EthnicRelations»
import CnLaw.Semantics.Constitution.«0-Preamble».«013-ConstitutionalStatusAndDuty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«031-SpecialAdministrativeRegions»
import CnLaw.Kernel.Syntax.Tree.Predication
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«078-CongressLegislativeReservation»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«085-StateCouncilIdentity»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«095-LocalInstitutions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«096-LocalCongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«109-LocalAudit»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«110-LocalGovernmentAccountability»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«112-AutonomousOrganComposition»
import CnLaw.Semantics.Constitution.Tests.Semantics.InstitutionEvidence
import CnLaw.Kernel.Syntax.Tree.Relation
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«111-GrassrootsAutonomy»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«028-PublicOrder»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«120-AutonomousPublicSecurity»

namespace NativeAccountabilityScope
open CnLaw CnLaw.Objects CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution Tests.InstitutionEvidence StateInstitution
private def inputs := [
  CnLaw.Semantics.Constitution.Preamble.Paragraph01.preamble,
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
  CnLaw.Semantics.Constitution.StateInstitution.article62,
  CnLaw.Semantics.Constitution.CongressLegislativeReservation.article78,
  CnLaw.Semantics.Constitution.StateCouncilIdentity.article85,
  CnLaw.Semantics.Constitution.LocalInstitutions.article95,
  CnLaw.Semantics.Constitution.LocalCongressStatus.article96,
  CnLaw.Semantics.Constitution.StateInstitution.article109,
  CnLaw.Semantics.Constitution.StateInstitution.article110,
  CnLaw.Semantics.Constitution.StateInstitution.article112]
private def registry := (Tests.Sources.HistoricalCorpus.registryFor inputs).toOption
private def govt : ObjectRef := .category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_government"⟩
private def audit : ObjectRef := .category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_audit_organ"⟩
private def congress : ObjectRef := .category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_congress"⟩
private def administration : ObjectRef := .category ⟨"cn.classification.state-organ"⟩ ⟨"prc.state_administrative_organ"⟩
private def committee : ObjectRef := .object ⟨"cn.organ.localCongress.standingCommittee"⟩
private def same : ObjectId := ⟨"cn.relation.sameLevel"⟩
private def upper : ObjectId := ⟨"cn.relation.immediatelySuperiorLevel"⟩

private def targets {db : Registry Edition} {key : ProvisionId} (s : Selected db key)
    (verb : Lean.Name) : Option (List (BoundTarget s (PredicateContent s))) := do
  let node ← loc s verb
  let frame ← (node.predicateContentFor none).toOption
  frame.thematicTargets .goal |>.toOption

private def endpoint {db : Registry Edition} {key : ProvisionId} {s : Selected db key}
    (t : BoundTarget s (PredicateContent s)) : Option (ObjectRef × ObjectId) := do
  guard (!t.hasCollectiveNominalAttachment)
  let [qualifier] := t.nominalAttachments.filterMap (fun c => do
    let id ← idAt c
    if [same,upper].contains id then some id else none) | none
  return (← refAt t.head,qualifier)

#guard Tests.Sources.HistoricalCorpus.supportedEditions.all fun e => (show Option Bool from do
  let db ← registry
  let s ← (db.atEdition (article109.key `auditIndependence) e).toOption
  let outcomes ← targets s `auditIndependence.accountability
  let keys ← outcomes.mapM endpoint
  let actor ← loc s `auditIndependence.audit
  let marker ← loc s `auditIndependence.accountabilityTarget
  return keys == [(govt,same),(audit,upper)] &&
    outcomes.all (fun t => t.thematic.any (fun (_,m,r) => m.id == marker.id && r == .goal) &&
      t.frame.subject.any (fun subject => subject.node.start ≤ actor.id && actor.id ≤ subject.id) &&
      t.frame.object.isNone && t.frame.modal.any (fun m => m.modality == some .duty))) == some true

private def reportCase (e : Edition) (sentence : Lean.Name) (body : ObjectRef)
    (level : ObjectId) : Option Bool := do
  let db ← registry
  let s ← (db.atEdition (article110.key sentence) e).toOption
  let [a] ← targets s (sentence ++ `accountable) | none
  let [b] ← targets s (sentence ++ `report) | none
  let marker ← loc s (sentence ++ `accountabilityTarget)
  let reportObject ← loc s (sentence ++ `work)
  let first ← endpoint a
  let second ← endpoint b
  return first == (body,level) && second == (body,level) &&
    a.member.id == b.member.id && a.frame.object.isNone &&
    (if sentence == `recessAccountability then
      [a,b].all (fun t => t.nominalAttachments.any (fun c => refAt c == some congress))
    else true) &&
    b.frame.object.any (fun obj => obj.id == reportObject.id) &&
    [a,b].all (fun t => t.thematic.any (fun (_,m,r) => m.id == marker.id && r == .goal) &&
      t.frame.modal.any (fun m => m.modality == some .duty))

#guard Tests.Sources.HistoricalCorpus.supportedEditions.all fun e =>
  reportCase e `congressAccountability congress same == some true &&
  reportCase e `recessAccountability committee same == some true &&
  reportCase e `superiorAccountability administration upper == some true

-- Change the actual marker to another syntactic role without changing text.
-- There is no direct-object fallback for the accountability recipient.
#guard Tests.Sources.HistoricalCorpus.supportedEditions.all fun e => (show Option Bool from do
  let db ← registry
  let s ← (db.atEdition (article109.key `auditIndependence) e).toOption
  let marker ← loc s `auditIndependence.accountabilityTarget
  let parent ← marker.parent?
  changedLabel parent (fun g => {g with dependency := some .amod}) fun altered =>
    return (targets altered `auditIndependence.accountability).isSome).getD false

-- A shared public-security object does not mean the two institutions have
-- the same action or authority. Source identity and actual clause roles
-- remain independently checked.
private def securityObjects := (Tests.Sources.HistoricalCorpus.registryFor
  (inputs ++ [CnLaw.Semantics.Constitution.PublicOrder.article28,article111,article120])).toOption

#guard Tests.Sources.HistoricalCorpus.supportedEditions.all fun e => (show Option Bool from do
  let db ← securityObjects
  let sourceKey := CnLaw.Semantics.Constitution.PublicOrder.article28.key `maintainPublicOrder
  let source ← (db.atEdition sourceKey e).toOption
  let head ← loc source `maintainPublicOrder.publicSecurity
  let order ← loc source `maintainPublicOrder.order
  let a ← (db.atEdition (article111.key `committeeWork) e).toOption
  let b ← (db.atEdition (article120.key `securityForce) e).toOption
  let one ← loc a `committeeWork.publicSecurity
  let two ← loc b `securityForce.publicSecurity
  let ap ← one.parent?
  let bp ← two.parent?
  let read ← db.modelWithOrigin
  let first ← (read (article111.key `committeeWork) e `committeeWork.publicSecurity).toOption
  let second ← (read (article120.key `securityForce) e `securityForce.publicSecurity).toOption
  let sourceTrace := fun (trace : ModelResolution Bindings) =>
    trace.steps.getLast?.any (fun step => step.owner == sourceKey &&
      step.evidence.any (fun witness => witness.site == source.record.site))
  return idAt head == some ⟨"cn.constitution.art28.publicSecurity"⟩ &&
    idAt one == idAt head && idAt two == idAt head && idAt order != idAt head &&
    sourceTrace first && sourceTrace second &&
    ap.node.row.grammar.dependency == some .xcomp &&
    bp.node.row.grammar.dependency == some .acl).getD false

end NativeAccountabilityScope

namespace Native111Class
open CnLaw CnLaw.Objects CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution Tests.InstitutionEvidence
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
  CnLaw.Semantics.Constitution.GeneralPrinciple.article30,
  CnLaw.Semantics.Constitution.CongressStatus.article57,
  CnLaw.Semantics.Constitution.CongressLegislativeReservation.article78,
  CnLaw.Semantics.Constitution.LocalInstitutions.article95,
  CnLaw.Semantics.Constitution.StateInstitution.article111,
  CnLaw.Semantics.Constitution.StateInstitution.article112]
private def registry := (Tests.Sources.HistoricalCorpus.registryFor inputs).toOption
private def residents : ObjectId := ⟨"prc.residents_committee"⟩
private def villagers : ObjectId := ⟨"prc.villagers_committee"⟩
private def grassroots : ObjectId := ⟨"prc.grassroots_mass_autonomy"⟩
private def system : ObjectId := ⟨"cn.classification.organization-kind"⟩
private def readEdges {db : Registry Edition} {key : ProvisionId} (s : Selected db key) :
    Option (List (CopularClassEdge s)) := do
  let root ← loc s `grassrootsStatus
  let [p] ← root.copularPredications.toOption | none
  p.classEdges.toOption

#guard Tests.Sources.HistoricalCorpus.supportedEditions.all fun e => (show Option Bool from do
  let db ← registry
  let s ← (db.atEdition (StateInstitution.article111.key `grassrootsStatus) e).toOption
  let [a,b] ← readEdges s | none
  let [aRef,bRef] ← [`grassrootsStatus.residents,`grassrootsStatus.villagers].mapM (loc s) | none
  let category ← loc s `grassrootsStatus.grassroots
  let systemNode ← loc s `grassrootsStatus.organizationKind
  let relative ← (← loc s `grassrootsStatus.establish).parent?
  let group ← a.member.member.parent?
  let other ← b.member.member.parent?
  return a.matches system residents grassroots && b.matches system villagers grassroots &&
    !a.matches ⟨"cn.classification.state-organ"⟩ residents grassroots &&
    !a.matches system ⟨"prc.local_people_government"⟩ grassroots &&
    !b.matches system villagers ⟨"prc.grassroots_state_power"⟩ &&
    a.memberSource.id == aRef.id && b.memberSource.id == bRef.id &&
    a.categorySource.id == category.id && b.categorySource.id == category.id &&
    idAt systemNode == some system && a.category.head.id == systemNode.id &&
    group.id == other.id && group.node.row.group == some .any &&
    a.subject.id == b.subject.id &&
    a.member.shared.any (·.id == relative.id) && b.member.shared.any (·.id == relative.id) &&
    (a.sourceModifiers.any (·.id == relative.id)) && (b.sourceModifiers.any (·.id == relative.id)) &&
    s.record.site.source.provision.article == .ordinary 111) == some true

-- Same source text but changed relative scope cannot generate two separate
-- class edges as if each had independently retained the relative modifier.
#guard Tests.Sources.HistoricalCorpus.supportedEditions.all fun e => (show Option Bool from do
  let db ← registry
  let s ← (db.atEdition (StateInstitution.article111.key `grassrootsStatus) e).toOption
  let relative ← (← loc s `grassrootsStatus.establish).parent?
  changedLabel relative (fun g => {g with distribution := .collective}) fun altered =>
    return (readEdges altered).isSome).getD false

-- Mutate the authored category declaration before building a new registry.
-- A selected-record-only change leaves the original model table intact, and
-- would not actually change the classification system seen by this query.
private def wrongSystem : ObjectId := ⟨"cn.constitution.art111.residentialArea"⟩
private def wrongMember := { StateInstitution.article111 with
  sentences := StateInstitution.article111.sentences.map fun (sentence : Sentence Label Bindings) =>
    { sentence with rows := sentence.rows.map fun (timed : TimedRow Label Bindings) =>
      if timed.row.names.contains `grassrootsStatus.villagers then
        { timed with row := { timed.row with grammar := { timed.row.grammar with
          references := timed.row.grammar.references.map fun (r : Link) =>
            match r with
            | Link.alias name _ (AliasView.categoryDeclaration key) =>
              Link.alias name `grassrootsStatus.residentialArea (AliasView.categoryDeclaration key)
            | _ => r } } }
      else timed } }

private def changedInputs := inputs.map fun article =>
  if article.name == StateInstitution.article111.name then wrongMember else article

#guard Tests.Sources.HistoricalCorpus.supportedEditions.all fun e => (show Option Bool from do
  let original ← registry
  let edited ← (Tests.Sources.HistoricalCorpus.registryFor changedInputs).toOption
  let key := StateInstitution.article111.key `grassrootsStatus
  let s ← (original.atEdition key e).toOption
  let altered ← (edited.atEdition key e).toOption
  let member ← loc altered `grassrootsStatus.villagers
  let reference ← member.objectReference.toOption
  return altered.record.tree.index.text == s.record.tree.index.text &&
    reference == .category wrongSystem villagers &&
    (readEdges altered).isNone).getD false
end Native111Class
