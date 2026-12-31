-- @audit-support
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«006-EconomicSystem»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«008-CollectiveEconomy»
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Kernel.Syntax.Tree.Predication
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«011-NonPublicEconomy»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«015-EconomicOrder»

open CnLaw.Semantics.Constitution.Tests.Sources

/-! Shared exact historical and legal-evidence tests for economic classifications,
    rights, permissions, regulatory and promotion scopes. -/
namespace CnLaw.Semantics.Constitution.Tests.Semantics.EconomicRightsAndPolicy
open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution GeneralPrinciple EthnicRelations EconomicSystem CollectiveEconomy NonPublicEconomy EconomicOrder
def privatePermission11 (e : Edition) : Option Bool := do
  let db ← (HistoricalCorpus.registryFor [CnLaw.Semantics.Constitution.Preamble.Paragraph05.preamble,
    article1,article4,article6,article8,article11,article15]).toOption
  let selected := db.atEdition (article11.key `permitPrivateEconomy) e
  if ![Edition.amended1988,.amended1993].contains e then return selected.toOption.isNone
  let s ← selected.toOption
  let p ← (interpret (← (query s `permitPrivateEconomy).toOption)).toOption
  guard (p.inputs == [`permitPrivateEconomy.privateHead,`permitPrivateEconomy.privateScope])
  let first ← (← (query s `permitPrivateEconomy.existence).toOption).cursor.activity.toOption
  let other ← (← (query s `permitPrivateEconomy.development).toOption).cursor.activity.toOption
  let a ← (first.scopedDemand 1 ⟨"subject"⟩).toOption
  let b ← (other.scopedDemand 1 ⟨"subject"⟩).toOption
  let facts := [(a.participation,FactStatus.established),(a.prescription,.established),(a.application,.established)]
  return a.evaluate facts == .established && b.evaluate facts == .undetermined &&
    a.participation == b.participation && a.prescription == b.prescription
def rights11 (e : Edition) : Bool := (show Option Bool from do
  let db ← (HistoricalCorpus.registryFor [CnLaw.Semantics.Constitution.Preamble.Paragraph05.preamble,
    article1,article4,article6,article8,article11,article15]).toOption
  let s ← (db.atEdition (article11.key `protectRights) e).toOption
  let q ← (query s `protectRights).toOption
  let plan ← (interpret q).toOption
  let [state,predicate,_] ← q.cursor.children | none
  let [action,object] ← predicate.children | none
  let [ownership,legality,rights] ← object.children | none
  let frame ← action.predication.toOption
  let targets ← frame.targets.toOption
  let heads ← targets.mapM (fun t => t.member.nominalHead.toOption)
  let hasPrivate := [Edition.amended1999,.amended2004,.amended2018].contains e
  let hasOther := [Edition.amended2004,.amended2018].contains e
  let expect := [ `protectRights.individualScope] ++ (if hasPrivate then [`protectRights.privateScope] else []) ++ (if hasOther then [`protectRights.otherScope] else []) ++ [`protectRights.lawfulness]
  guard (plan.inputs == expect && frame.modality == some .duty && frame.subject.id == state.id && frame.object.id == object.id &&
    state.objectId.toOption == some ⟨"cn-prc"⟩ && rights.coordination.isSome &&
    heads.mapM Cursor.identity == some [⟨"cn.constitution.art11.protectedRight"⟩,⟨"cn.constitution.art11.protectedInterest"⟩] &&
    targets.all (fun t => t.modifiers.any (·.id == ownership.id) && t.modifiers.any (·.id == legality.id)))
  let vals := [FactStatus.negated,.undetermined,.established]
  return vals.all fun i => vals.all fun p => vals.all fun o => vals.all fun l =>
    plan.evaluate (fun f => if f == `protectRights.individualScope then i else if f == `protectRights.privateScope then p else if f == `protectRights.otherScope then o else if f == `protectRights.lawfulness then l else .undetermined) ==
      (i.or ((if hasPrivate then p else .negated).or (if hasOther then o else .negated))).and l
  ).getD false
def historical11 (e : Edition) : Bool := (show Option Bool from do
  let db ← (HistoricalCorpus.registryFor [CnLaw.Semantics.Constitution.Preamble.Paragraph05.preamble,
    article1,article4,article6,article8,article11,article15]).toOption
  let older := [Edition.enacted1982,.amended1988,.amended1993].contains e
  let before := db.atEdition (article11.key `individualSupplement) e
  let after := db.atEdition (article11.key `marketComponent) e
  let privateOld := db.atEdition (article11.key `privateSupplement) e
  let rights ← (db.atEdition (article11.key `protectRights) e).toOption
  guard (before.toOption.isSome == older && after.toOption.isSome == !older &&
    privateOld.toOption.isSome == (older && e != .enacted1982) &&
    rights.record.site.source.provision.paragraph == (if older then "1" else "2"))
  if let .ok b := before then
    let head ← (query b `individualSupplement.individualHead).toOption
    let worker ← (query b `individualSupplement.individualWorkers).toOption
    let scope ← (query b `individualSupplement.statutorilyWithin).toOption
    let law ← (query b `individualSupplement.individualScopeLaw).toOption
    let provision ← (query b `individualSupplement.individualScopePrescription).toOption
    let publicEconomy ← (query b `individualSupplement.publicEconomyHead).toOption
    let role ← (query b `individualSupplement.supplementRelation).toOption
    guard (head.cursor.identity == some ⟨"cn.constitution.art11.individualEconomy"⟩ &&
      worker.cursor.identity == some ⟨"cn.constitution.art11.individualEconomyWorkers"⟩ &&
      scope.cursor.operation.toOption == some .inProvision &&
      scope.node.start ≤ law.id && law.id < provision.id && provision.id ≤ scope.id &&
      publicEconomy.cursor.objectId.toOption == some ⟨"cn.constitution.art6.economicDomain"⟩ &&
      role.cursor.identity == some ⟨"cn.constitution.art11.supplementRelation"⟩)
  if let .ok b := privateOld then
    let head ← (query b `privateSupplement.subjectEconomy).toOption
    let role ← (query b `privateSupplement.privateSupplementRelation).toOption
    guard (head.cursor.objectId.toOption == some ⟨"cn.constitution.art11.privateEconomy"⟩ &&
      role.cursor.objectId.toOption == some ⟨"cn.constitution.art11.supplementRelation"⟩)
  if let .ok b := after then
    let head ← (query b `marketComponent.marketEconomyHead).toOption
    let parent ← head.cursor.parent?
    let [written] := parent.node.row.grammar.references.filterMap (fun link => match link with
      | .exported n => some n | _ => none) | none
    let citation ← (parent.resolve written).toOption
    let extent ← (query b `marketComponent.includingOthers).toOption
    let scope ← (query b `marketComponent.statutoryRange).toOption
    let relation ← (query b `marketComponent.composition).toOption
    let cls ← (query b `marketComponent.nonPublicHead).toOption
    guard (head.cursor.objectId.toOption == some ⟨"cn.constitution.art11.socialistMarketEconomy"⟩ &&
      citation.targetKey == article15.key `establishSystem &&
      (← extent.cursor.binding).meaning == some (.enumerationExtent .nonExhaustive) &&
      scope.cursor.operation.toOption == some .inProvision &&
      cls.cursor.identity == some ⟨"cn.constitution.art11.nonPublicEconomy"⟩ &&
      relation.cursor.identity == some ⟨"cn.constitution.art11.constitutesPart"⟩)
  return true).getD false
def regulation11 (e : Edition) : Option Bool := do
  let db ← (HistoricalCorpus.registryFor [CnLaw.Semantics.Constitution.Preamble.Paragraph05.preamble,
    article1,article4,article6,article8,article11,article15]).toOption
  let (owner,targets,acts) ← match e with
    | .enacted1982 => return (db.atEdition (article11.key `promoteAndSupervise) e).toOption.isNone
    | .amended1988 | .amended1993 => pure (`protectAndAdministerPrivate,["私营经济"],[`guide,`supervise,`manage])
    | .amended1999 => pure (`administerIndividualAndPrivate,["个体经济","私营经济"],[`guide,`supervise,`manage])
    | .amended2004 | .amended2018 => pure (`promoteAndSupervise,["非公有制经济"],[`supervise,`manage])
    | _ => none
  let s ← (db.atEdition (article11.key owner) e).toOption
  for name in acts do
    let p ← (← (query s (owner ++ name)).toOption).cursor.predication.toOption
    guard (p.object.node.row.grammar.dependency == some .obl &&
      (← p.targets.toOption).map (·.member.spelling) == targets)
    if owner == `promoteAndSupervise then
      let [target] ← p.targets.toOption | none
      let who : ObjectId := ⟨"entity"⟩
      let item : ObjectId := ⟨"matter"⟩
      let d ← (target.statutoryDemand 1 who item).toOption
      let .applicability statute none operation holder subject := d.authority.role | none
      guard (statute == ⟨"cn.constitution.art11.legalBasis"⟩ && holder == who && subject == item &&
        operation == (← p.predicate.objectId.toOption) && d.restrictions.isEmpty)
      let other := if name == `manage then `supervise else `manage
      let second ← (← (query s (owner ++ other)).toOption).cursor.predication.toOption
      let [alternative] ← second.targets.toOption | none
      let wrong ← (alternative.statutoryDemand 1 who item).toOption
      let facts := [(d.subjectMatter,FactStatus.established)]
      guard (d.evaluate d.principal ((wrong.authority,.established)::facts) == .undetermined &&
        d.evaluate d.principal ((d.authority,.established)::facts) == .established &&
        d.evaluate d.principal ((d.authority,.negated)::facts) == .negated)
      let [basis] := p.distributed | none
      let (prep,law) ← basis.adposition .obl
      guard (p.modality == some .duty && (← prep.binding).meaning == some (.legalBasis .sourceRequired) &&
        law.identity == some ⟨"cn.constitution.art11.legalBasis"⟩)
  if owner == `promoteAndSupervise then
    for name in [`encourage,`support,`guide] do
      let p ← (← (query s (owner ++ name)).toOption).cursor.predication.toOption
      let [target] ← p.targets.toOption | none
      guard ((target.statutoryDemand 1 ⟨"entity"⟩ ⟨"matter"⟩).toOption.isNone)
      guard (p.object.node.row.grammar.dependency == some .obj && p.distributed.isEmpty &&
        (← p.object.nominalHead.toOption).identity == some ⟨"cn.constitution.art11.nonPublicDevelopment"⟩)
  return true



def earlyAdministration11 (e : Edition) : Bool := (show Option Bool from do
  let db ← (HistoricalCorpus.registryFor [CnLaw.Semantics.Constitution.Preamble.Paragraph05.preamble,
    article1,article4,article6,article8,article11,article15]).toOption
  let selected := db.atEdition (article11.key `administerIndividual) e
  if ![Edition.enacted1982,.amended1988,.amended1993].contains e then return selected.toOption.isNone
  let r ← selected.toOption
  for field in [`administerIndividual.guideIndividual,`administerIndividual.helpIndividual,`administerIndividual.superviseIndividual] do
    let p ← (← (query r field).toOption).cursor.predication.toOption
    let [through] := p.distributed | none
    let (adp,target) ← through.adposition .obl
    guard (p.subject.objectId.toOption == some ⟨"cn-prc"⟩ &&
      (← p.object.nominalHead.toOption).objectId.toOption == some ⟨"cn.constitution.art11.individualEconomy"⟩ &&
      (← adp.binding).meaning == some (.participantRole .instrument) &&
      (← target.nominalHead.toOption).identity == some ⟨"cn.constitution.art11.administrativeMeans"⟩)
  return true).getD false
end CnLaw.Semantics.Constitution.Tests.Semantics.EconomicRightsAndPolicy
