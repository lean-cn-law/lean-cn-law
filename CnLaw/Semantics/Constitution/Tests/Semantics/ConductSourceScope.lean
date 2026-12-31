-- @audit-support
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«006-EconomicSystem»
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Kernel.Syntax.Tree.Operations
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«009-NaturalResources»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«012-PublicProperty»

/-! Shared verification of direct modal scope and event-specific conduct facts.
    Only test modules import this file, never the author declarations. -/
namespace CnLaw.Semantics.Constitution.Tests.Semantics.ConductSourceScope
open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution GeneralPrinciple EthnicRelations EconomicSystem NaturalResources PublicProperty
open CnLaw.Semantics.Constitution.Tests.Sources

def sources9and12 := [CnLaw.Semantics.Constitution.Preamble.Paragraph05.preamble,article1,article4,article6,article9,article12]
private def statuses9and12 : List FactStatus := [.established,.negated,.undetermined]
def sameBan (e : Edition) (natural : Bool) : Bool := (show Option Bool from do
  let db ← (HistoricalCorpus.registryFor sources9and12).toOption
  let owner := if natural then `prohibitEncroachment else `prohibitPropertyHarm
  let article := if natural then article9 else article12
  let key := article.key owner
  let s ← (db.atEdition key e).toOption
  let found ← (query s owner).toOption
  let root := found.cursor
  let [matrix,stop] ← root.children | none
  let [mode,clause] ← matrix.children | none
  let [subject,predicate] ← clause.children | none
  let [anyActor,actors] ← subject.children | none
  let [method,actions,object] ← predicate.children | none
  let [_,methodHead] ← method.children | none
  let [anyMethod,_] ← methodHead.children | none
  let actorGroup ← actors.coordination
  let actionGroup ← actions.coordination
  let [actor1,actor2] := actorGroup.members | none
  let [act1,act2] := actionGroup.members | none
  guard (mode.modality == some .prohibition && clause.node.row.grammar.dependency == some .ccomp &&
    subject.node.row.grammar.dependency == some .nsubj && object.node.row.grammar.dependency == some .obj &&
    method.node.row.grammar.adjunction && method.node.row.grammar.distribution == .distributive &&
    (← anyActor.binding).meaning == some (.quantifier .universal) &&
    (← anyMethod.binding).meaning == some (.quantifier .universal) &&
    actors.node.row.group == some .any && actions.node.row.group == some .any &&
    stop.spelling == "。" && actor1.spelling == "组织" && actor2.spelling == "个人" &&
    act1.spelling == "侵占" && act2.spelling == "破坏")
  for act in actionGroup.members do
    let p ← act.predication.toOption
    guard (p.subject.id == subject.id && p.object.id == object.id &&
      p.modal.map (·.id) == some mode.id && p.modality == some .prohibition &&
      p.distributed.map (·.id) == [method.id] && p.predicate.id == act.id)
  for actor in [actor1,actor2], term in [`prohibitUndermine.organizationTerm,`prohibitUndermine.personTerm] do
    let citation ← (actor.resolve term).toOption
    guard (citation.target.edition == e && citation.targetKey == article1.key `prohibitUndermine)
  let plan ← (interpret found).toOption
  if natural then
    let head ← object.nominalHead.toOption
    let reference ← (object.resolve `resourceOwnership.naturalResourcesTerm).toOption
    guard (head.identity == some ⟨"cn.constitution.art9.naturalResources"⟩ &&
      reference.targetKey == article9.key `resourceOwnership && reference.target.edition == e)
    guard (statuses9and12.all fun person1 => statuses9and12.all fun person2 =>
      statuses9and12.all fun action1 => statuses9and12.all fun action2 =>
      statuses9and12.all fun target =>
        let facts : Facts := fun field =>
          let id := ((query s field).toOption).map (·.id)
          if id == some actor1.id then person1 else if id == some actor2.id then person2
          else if id == some act1.id then action1 else if id == some act2.id then action2
          else if id == some head.id then target else .negated
        plan.evaluate facts == (person1.or person2).and ((action1.or action2).and target))
  else
    let [ownership,head] ← object.children | none
    let owners ← ownership.coordination
    let [state,collective] := owners.members | none
    let [stateHead,_] ← state.children | none
    let [collectiveHead,_] ← collective.children | none
    guard (head.identity == some ⟨"cn.constitution.art12.propertyDomain"⟩ &&
      ownership.node.row.grammar.dependency == some .nmod && ownership.node.row.group == some .any &&
      stateHead.identity == some ⟨"cn.constitution.art12.stateAssets"⟩ &&
      collectiveHead.identity == some ⟨"cn.constitution.art12.collectiveAssets"⟩)
    guard (statuses9and12.all fun person1 => statuses9and12.all fun person2 =>
      statuses9and12.all fun acta => statuses9and12.all fun actb =>
      statuses9and12.all fun owner1 => statuses9and12.all fun owner2 =>
        let facts : Facts := fun field =>
          let id := ((query s field).toOption).map (·.id)
          if id == some actor1.id then person1 else if id == some actor2.id then person2
          else if id == some act1.id then acta else if id == some act2.id then actb
          else if id == some stateHead.id then owner1 else if id == some collectiveHead.id then owner2
          else .negated
        plan.evaluate facts == (person1.or person2).and ((acta.or actb).and (owner1.or owner2)))
  return true).getD false

def resourceDuties9 (e : Edition) : Bool := (show Option Bool from do
  let db ← (HistoricalCorpus.registryFor sources9and12).toOption
  let s ← (db.atEdition (article9.key `resourceOwnership) e).toOption
  let q ← (query s `resourceOwnership).toOption
  let root := q.cursor
  let [general,sep,except,_] ← root.children | none
  let [subject,comma,predicate] ← general.children | none
  let [restricted,marker] ← except.children | none
  let [law,kinds] ← restricted.children | none
  let [quantified,relation,nominal] ← predicate.children | none
  let [governor,_,appos] ← nominal.children | none
  let [reading,publicMode] ← appos.children | none
  let listed := (← (query s `resourceOwnership.listedResources).toOption).cursor
  let all ← listed.coordination
  let exceptions ← kinds.coordination
  let byLaw := (← (query s `resourceOwnership.byLaw).toOption).cursor
  let plan ← (interpret q).toOption
  let ids := ["forest","mountain","grassland","wasteland","tidalFlat"].map
    (fun n => ObjectId.ofString ("cn.constitution.art9." ++ n))
  guard (subject.spelling != "" && sep.spelling == "；" && comma.spelling == "，" &&
    marker.spelling == "除外" && except.node.row.use == .exception &&
    law.node.row.grammar.dependency == some .acl &&
    appos.node.row.grammar.dependency == some .appos &&
    (← reading.binding).meaning == some (.appositionReading .specifies) &&
    (← quantified.binding).meaning == some (.quantifier .universal) &&
    relation.identity == some ⟨"cn.constitution.art9.belongsByDefault"⟩ &&
    (← governor.nominalHead.toOption).identity == some ⟨"cn.constitution.art9.stateOwnership"⟩ &&
    (← governor.role .nmod).identity == some ⟨"cn-prc"⟩ &&
    (← publicMode.nominalHead.toOption).identity == some ⟨"cn.constitution.art6.ownershipByAllPeople"⟩ &&
    (publicMode.resolve `publicOwnershipFoundation.ownershipByAllTerm).toOption.any
      (fun r => r.target.edition == e && r.targetKey == article6.key `publicOwnershipFoundation) &&
    all.members.mapM Cursor.identity == some ([⟨"cn.constitution.art9.mineralDeposit"⟩,⟨"cn.constitution.art9.waters"⟩] ++ ids) &&
    exceptions.members.mapM Cursor.identity == some ids)
  for resource in all.members do
    let id ← resource.identity
    guard (statuses9and12.all fun extent => statuses9and12.all fun basis => statuses9and12.all fun title =>
      (byLaw.combineFacts [basis,title]).toOption.any fun authorized =>
        let facts : Facts := fun field =>
          if field == `resourceOwnership.resources then extent
          else if field == `resourceOwnership.collectiveModeHead then authorized
          else FactStatus.ofBool (((query s field).toOption.bind (fun h => h.cursor.identity)) == some id)
        plan.evaluate facts == extent.and (if ids.contains id then authorized.not else .established))
  let duty ← (db.atEdition (article9.key `protectResources) e).toOption
  let root := (← (query duty `protectResources).toOption).cursor
  let [state,pred,_] ← root.children | none
  let [guarantee,_,protect] ← pred.children | none
  let [ensure,use] ← guarantee.children | none
  let [purpose] ← use.children | none
  let [resource,quality,action] ← purpose.children | none
  let resolved ← (state.resolve `protectionAndRelations.stateActorTerm).toOption
  let protectionAct := (← (query duty `protectResources.protection).toOption).cursor
  let frame ← protectionAct.predication.toOption
  let t ← frame.targets.toOption
  let [precious,choice] ← frame.object.children | none
  let [first,second] := t | none
  guard (resolved.targetKey == article4.key `protectionAndRelations &&
    resolved.target.edition == e && ensure.modality == some .duty && frame.modality == some .duty &&
    protect.node.row.grammar.dependency == some .conj && frame.subject.id == state.id &&
    resource.node.row.grammar.dependency == some .obj &&
    (← resource.nominalHead.toOption).identity == some ⟨"cn.constitution.art9.naturalResources"⟩ &&
    quality.node.row.grammar.dependency == some .advmod &&
    quality.identity == some ⟨"cn.constitution.art9.reasonableUseQuality"⟩ &&
    action.identity == some ⟨"cn.constitution.art9.useNaturalResources"⟩ &&
    choice.node.row.group == some .any && t.all (fun member => member.modifiers.map (·.id) == [precious.id]) &&
    first.member.identity == some ⟨"cn.constitution.art9.animal"⟩ &&
    second.member.identity == some ⟨"cn.constitution.art9.plant"⟩)
  return t.all fun target => t.all fun source =>
    statuses9and12.all fun classifies => statuses9and12.all fun valuable =>
      target.evaluate classifies (fun q a m =>
        if q.id == precious.id && a.id == protectionAct.id && m.id == source.member.id then valuable else .undetermined) ==
        classifies.and (if source.member.id == target.member.id then valuable else .undetermined)
  ).getD false


def publicDuty12 (e : Edition) : Bool := (show Option Bool from do
  let db ← (HistoricalCorpus.registryFor sources9and12).toOption
  let inv ← (db.atEdition (article12.key `inviolability) e).toOption
  let root := (← (query inv `inviolability).toOption).cursor
  let [property,principle,_] ← root.children | none
  let [solemn,negative] ← principle.children | none
  let [deny,permission] ← negative.children | none
  let [allowed,violation] ← permission.children | none
  guard (property.identity == some ⟨"cn.constitution.art12.socialistPublicProperty"⟩ &&
    principle.modality == some .purpose &&
    solemn.identity == some ⟨"cn.constitution.art12.solemnCharacter"⟩ &&
    deny.operation.toOption == some .booleanComplement &&
    (← allowed.binding).meaning == some (.boolean true) &&
    violation.identity == some ⟨"cn.constitution.art12.infringement"⟩)
  let s ← (db.atEdition (article12.key `protectProperty) e).toOption
  let q ← (query s `protectProperty).toOption
  let action := (← (query s `protectProperty.protection).toOption).cursor
  let p ← action.predication.toOption
  let source ← (p.subject.resolve `protectionAndRelations.stateActorTerm).toOption
  let title ← (p.object.resolve `inviolability.socialistPublicPropertyTerm).toOption
  let obj := (← (query s `protectProperty.protectedProperty).toOption).cursor
  let expected := (← (query inv `inviolability).toOption).cursor
  guard (p.modality == some .duty &&
    action.identity == some ⟨"cn.constitution.art12.protectPublicProperty"⟩ &&
    source.target.edition == e && source.targetKey == article4.key `protectionAndRelations &&
    title.target.edition == e && title.targetKey == article12.key `inviolability &&
    expected.node.start ≤ title.origin.id && title.origin.id ≤ expected.id &&
    obj.identity == property.identity)
  let plan ← (interpret q).toOption
  return statuses9and12.all fun status =>
    plan.evaluate (fun field => if ((query s field).toOption.map (·.id)) == some obj.id then status
      else .negated) == status
  ).getD false

def badBan9and12 (e : Edition) (natural : Bool) : Bool := (show Option Bool from do
  let db ← (HistoricalCorpus.registryFor sources9and12).toOption
  let owner := if natural then `prohibitEncroachment else `prohibitPropertyHarm
  let article := if natural then article9 else article12
  let key := article.key owner
  let s ← (db.atEdition key e).toOption
  let root := (← (query s owner).toOption).cursor
  let [matrix,_] ← root.children | none
  let [modal,clause] ← matrix.children | none
  let [subject,pred] ← clause.children | none
  let [means,actions,object] ← pred.children | none
  for m in List.range 5 do
    let rows := s.record.tree.rows.zipIdx.map fun (r,i) =>
      if m == 0 && i == clause.id then {r with grammar.dependency := some .advcl}
      else if m == 1 && i == modal.id then {r with value := none}
      else if m == 2 && i == subject.id then {r with grammar.dependency := some .obj}
      else if m == 3 && i == object.id then {r with grammar.dependency := some .obl}
      else if m == 4 && i == means.id then {r with grammar.distribution := .unresolved}
      else r
    let tree ← certify rows
    guard (tree.index.text == s.record.tree.index.text && !validate s s.record.site rows)
    let alternate (id : ProvisionId) (edition : Edition) : Except Failure (CnLaw.Syntax.Static.Record Label Bindings) :=
      if id == key && edition == e then .ok ⟨s.record.site,tree⟩ else db.record id edition
    let changed : Registry Edition := {db with record := alternate}
    let chosen ← (changed.atEdition key e).toOption
    let group ← Cursor.at? chosen actions.id
    let members ← group.coordination
    for act in members.members do
      let frame := act.predication.toOption
      if m < 2 then guard ((frame.bind Predication.modality).isNone)
      else if m < 4 then guard frame.isNone
      else guard (frame.all (fun p => !p.distributed.any (·.id == means.id)))
  return true).getD false

def concreteCase9and12 (e : Edition) (natural : Bool) : Bool := (show Option Bool from do
  let db ← (HistoricalCorpus.registryFor sources9and12).toOption
  let owner := if natural then `prohibitEncroachment else `prohibitPropertyHarm
  let article := if natural then article9 else article12
  let s ← (db.atEdition (article.key owner) e).toOption
  let hit ← (query s owner).toOption
  let casePlan ← hit.conductCase.toOption
  let root := hit.cursor
  let [matrix,_] ← root.children | none
  let [_,body] ← matrix.children | none
  let [subject,pred] ← body.children | none
  let [_,actorGroup] ← subject.children | none
  let [_,actGroup,obj] ← pred.children | none
  let actors ← actorGroup.coordination
  let acts ← actGroup.coordination
  let ownership ← if natural then some [← obj.nominalHead.toOption] else do
    let [group,_] ← obj.children | none
    let owners ← group.coordination
    owners.members.mapM (fun m => m.nominalHead.toOption)
  let person : ObjectId := ⟨"actual.person.a"⟩
  let anotherPerson : ObjectId := ⟨"actual.person.b"⟩
  let asset : ObjectId := ⟨"actual.item.a"⟩
  let anotherAsset : ObjectId := ⟨"actual.item.b"⟩
  let keys := casePlan.demands (41 : Nat) person asset
  let wrongItem := casePlan.demands (41 : Nat) person anotherAsset
  let wrongActor := casePlan.demands (41 : Nat) anotherPerson asset
  let wrongEvent := casePlan.demands (42 : Nat) person asset
  guard (keys.length == (if natural then 5 else 6) && (keys.map Prod.snd).Nodup &&
    casePlan.evaluate (41 : Nat) person none [] == .undetermined)
  for (field,k) in keys do
    let node := (← (query s field).toOption).cursor
    let id ← node.identity
    guard (k.site == s.record.site && k.occurrence == node.id && k.instanceId == 41 &&
      k.role == (if acts.members.any (·.id == node.id) then .relation person id asset
        else .association person id asset))
  for who in actors.members do
    for action in acts.members do
      for title in ownership do
        let wanted := [who.id, action.id,title.id]
        let facts : Observations Nat := keys.map fun (_,k) =>
          (k,if wanted.contains k.occurrence then .established else .negated)
        guard (casePlan.evaluate 41 person (some asset) facts == .established)
        let essential := facts.filter (·.2 == .established)
        guard (essential.length == 3)
        for (k,_) in essential do
          let rest := facts.filter (·.1 != k)
          let field := (keys.find? (·.2 == k)).map Prod.fst
          let wrongI ← field >>= fun n => List.lookup n wrongItem
          let wrongA ← field >>= fun n => List.lookup n wrongActor
          let wrongE ← field >>= fun n => List.lookup n wrongEvent
          guard (casePlan.evaluate 41 person (some asset) rest == .undetermined &&
            casePlan.evaluate 41 person (some asset) ((wrongI,.established)::rest) == .undetermined &&
            casePlan.evaluate 41 person (some asset) ((wrongA,.established)::rest) == .undetermined &&
            casePlan.evaluate 41 person (some asset) ((wrongE,.established)::rest) == .undetermined &&
            casePlan.evaluate 41 person (some asset) ((k,.established)::facts) == .undetermined)
  return true).getD false
end CnLaw.Semantics.Constitution.Tests.Semantics.ConductSourceScope
