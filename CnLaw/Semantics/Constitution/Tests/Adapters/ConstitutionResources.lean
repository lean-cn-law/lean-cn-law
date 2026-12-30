-- @audit-support
import CnLaw.Semantics.Constitution.Tests.Adapters.Reviewed
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«006-EconomicSystem»
import CnLaw.Kernel.Syntax.Tree.Operations
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«009-NaturalResources»
import CnLaw.Kernel.Syntax.Compiler.StaticRoster
import CnLaw.Semantics.Constitution.«0-Preamble».«001-HistoricalOrigins»
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Semantics.Constitution.«0-Preamble».«006-SocialistTransformation»
import CnLaw.Semantics.Constitution.«0-Preamble».«011-EthnicRelations»

namespace CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionResources
open CnLawNormVerify CnLawNormVerify.ArticleAlignment CnLaw.Syntax.Static
open CnLaw.Objects CnLaw.Organization GeneralPrinciple EthnicRelations EconomicSystem NaturalResources

private def inputs : List Author := registered_articles%

variable {db : Registry Edition} {key : ProvisionId} {s : Selected db key}

private def atName (s : Selected db key) (name : Lean.Name) : Option (Cursor s) := do
  return (← (query s name).toOption).cursor

private def art9 (key : String) : ObjectId := ⟨"cn.constitution.art9." ++ key⟩
private def art6 (key : String) : ObjectId := ⟨"cn.constitution.art6." ++ key⟩

private def checkIds (s : Selected db key) (owner : Lean.Name)
    (fields : List (Lean.Name × ObjectId)) : Option Unit := do
  for (name,expected) in fields do
    guard ((← atName s (owner ++ name)).identity == some expected)


private def ownershipNorm (root : Cursor s) (kind : NKind) : Option Norm := do
  let [general,sep,except,_] ← root.children | none
  let [subject,comma,predicate] ← general.children | none
  let [restricted,marker] ← except.children | none
  let [law,kinds] ← restricted.children | none
  let [quantified,relation,nominal] ← predicate.children | none
  let [governor,_,appos] ← nominal.children | none
  let [reading,publicMode] ← appos.children | none
  guard (sep.spelling == "；" && comma.spelling == "，" && marker.spelling == "除外" &&
    except.node.row.use == .exception && law.node.row.grammar.dependency == some .acl &&
    appos.node.row.grammar.dependency == some .appos &&
    (← reading.binding).meaning == some (.appositionReading .specifies) &&
    (← quantified.binding).meaning == some (.quantifier .universal) &&
    relation.identity == some (art9 "belongsByDefault") &&
    (← governor.nominalHead.toOption).identity == some (art9 "stateOwnership") &&
    (← governor.role .nmod).identity == some ⟨"cn-prc"⟩ &&
    (← publicMode.nominalHead.toOption).identity == some (art6 "ownershipByAllPeople") &&
    (← publicMode.role .nmod).identity == some (art6 "allPeopleOwner"))
  let citation ← (publicMode.resolve `publicOwnershipFoundation.ownershipByAllTerm).toOption
  guard (citation.targetKey == article6.key `publicOwnershipFoundation)
  let owner := `resourceOwnership
  checkIds s owner [(`resources,art9 "naturalResources"),(`naturalCharacter,art9 "naturalCharacter"),
    (`collectiveModeHead,art9 "legallyCollectiveOwnership"),(`collectiveHolder,art6 "collectiveOwner"),
    (`exceptionRelation,art9 "belongsCollectively"),(`collectiveLaw,art9 "collectiveExceptionLaw"),
    (`collectivePrescription,art9 "prescribesCollectiveException")]
  let listed ← (← atName s (owner ++ `listedResources)).coordination
  let excluded ← kinds.coordination
  let ids := ["forest","mountain","grassland","wasteland","tidalFlat"].map art9
  guard ((← (← atName s (owner ++ `openExamples)).binding).meaning == some (.boolean true) &&
    listed.members.mapM Cursor.identity == some ([art9 "mineralDeposit",art9 "waters"] ++ ids) &&
    excluded.members.mapM Cursor.identity == some ids && kinds.node.row.group == some .any)
  let plan ← (interpret (← (query s owner).toOption)).toOption
  -- The operative ownership head is the actual token within the statutory
  -- exception clause, not a second alias on its nominal wrapper.
  let mode ← atName s (owner ++ `collectiveModeHead)
  guard (law.node.start ≤ mode.id && mode.id < law.id &&
    plan.inputs.contains (owner ++ `collectiveModeHead))
  let byLaw ← atName s (owner ++ `byLaw)
  for resource in listed.members do
    for (basis,title) in [(FactStatus.established,FactStatus.established),
        (.undetermined,.established),(.established,.undetermined),(.negated,.established)] do
      let authorized ← (byLaw.combineFacts [basis,title]).toOption
      let facts : Facts := fun field =>
        if field == owner ++ `resources then .established
        else if field == owner ++ `collectiveModeHead then authorized
        else FactStatus.ofBool ((atName s field).bind Cursor.identity == resource.identity)
      guard (plan.evaluate facts ==
        (if ids.contains (← resource.identity) then authorized.not else .established))
  return {
    kind, who := subject.spelling, what := predicate.spelling ++ sep.spelling ++ except.spelling,
    exc := [restricted.spelling], quote := root.spelling }

private def dutiesNorm (root : Cursor s) (kind : NKind) : Option Norm := do
  let [state,predicate,_] ← root.children | none
  let [guarantee,_,preserve] ← predicate.children | none
  let [ensure,use] ← guarantee.children | none
  let [purpose] ← use.children | none
  let [resource,quality,action] ← purpose.children | none
  let actor ← (state.resolve `protectionAndRelations.stateActorTerm).toOption
  guard (actor.targetKey == article4.key `protectionAndRelations &&
    actor.origin.identity == some ⟨"cn-prc"⟩ && ensure.modality == some .duty &&
    preserve.node.row.grammar.dependency == some .conj &&
    resource.node.row.grammar.dependency == some .obj &&
    (← resource.nominalHead.toOption).identity == some (art9 "naturalResources") &&
    quality.node.row.grammar.dependency == some .advmod &&
    quality.identity == some (art9 "reasonableUseQuality") &&
    action.node.row.grammar.category == .lex .VERB &&
    action.identity == some (art9 "useNaturalResources"))
  let owner := `protectResources
  let qualifiedResource ← atName s (owner ++ `protectedResourceCharacter)
  let citation ← (qualifiedResource.resolve `resourceOwnership.naturalResourcesTerm).toOption
  guard (citation.targetKey == article9.key `resourceOwnership)
  let usePlan ← (interpret (← (query s (owner ++ `reasonableUseTarget)).toOption)).toOption
  guard (usePlan.inputs == [owner ++ `protectedResourceHead] &&
    usePlan.evaluate (fun _ => .established) == .established)
  let frame ← (← atName s (owner ++ `protection)).predication.toOption
  let targets ← frame.targets.toOption
  let [qualifier,choice] ← frame.object.children | none
  let [propertyWord,_] ← qualifier.children | none
  guard (frame.modality == some .duty && frame.subject.id == state.id &&
    qualifier.node.row.grammar.dependency == some .amod &&
    propertyWord.identity == some (art9 "preciousSpeciesQualifier") &&
    choice.node.row.group == some .any &&
    targets.mapM (·.member.identity) == some [art9 "animal",art9 "plant"])
  for t in targets do
    guard (t.modifiers.map (·.id) == [qualifier.id])
    let member ← (choice.evaluateMembers fun c => FactStatus.ofBool (c.id == t.member.id)).toOption
    for status in [FactStatus.established,.negated,.undetermined] do
      guard (t.evaluate member (fun _ _ _ => status) == status)
  simplePredication root kind

private def banNorm (root : Cursor s) (kind : NKind) : Option Norm := do
  let [predicate,_] ← root.children | none
  let [prohibition,clause] ← predicate.children | none
  let [actor,conduct] ← clause.children | none
  let [anyone,actors] ← actor.children | none
  let [means,actions,resource] ← conduct.children | none
  let owner := `prohibitEncroachment
  let anyMeans ← atName s (owner ++ `anyMeans)
  let actorGroup ← actors.coordination
  let actionGroup ← actions.coordination
  guard (prohibition.modality == some .prohibition &&
    (← anyone.binding).meaning == some (.quantifier .universal) &&
    (← anyMeans.binding).meaning == some (.quantifier .universal) &&
    means.node.start ≤ anyMeans.id && anyMeans.id < means.id &&
    means.node.row.grammar.adjunction &&
    means.node.row.grammar.distribution == .distributive &&
    (← atName s (owner ++ `meansScope)).identity == some (art9 "anyMeansScope") &&
    (← resource.nominalHead.toOption).identity == some (art9 "naturalResources") &&
    actorGroup.members.mapM Cursor.identity == some [art9 "organizations",art9 "persons"] &&
    actionGroup.members.mapM Cursor.identity == some [art9 "encroachResources",art9 "damageResources"])
  let plan ← (interpret (← (query s owner).toOption)).toOption
  let target ← (resource.resolve `resourceOwnership.naturalResourcesTerm).toOption
  guard (target.targetKey == article9.key `resourceOwnership)
  for act in actionGroup.members do
    let frame ← act.predication.toOption
    guard (frame.subject.id == actor.id && frame.object.id == resource.id &&
      frame.modal.map (·.id) == some prohibition.id && frame.modality == some kind &&
      frame.distributed.map (·.id) == [means.id])
  for (who,name) in actorGroup.members.zip [`prohibitUndermine.organizationTerm,`prohibitUndermine.personTerm] do
    let source ← (who.resolve name).toOption
    guard (source.targetKey == article1.key `prohibitUndermine)
    for act in actionGroup.members do
      for observed in [FactStatus.established,.negated,.undetermined] do
        let facts : Facts := fun field =>
          let id := (atName s field).map (·.id)
          if id == some who.id || field == owner ++ `prohibitedResourceHead then .established
          else if id == some act.id then observed else .negated
        guard (plan.evaluate facts == observed)
  return { kind, who := actor.spelling, what := prohibition.spelling ++ conduct.spelling, quote := root.spelling }

def ownership : CheckedSentence.Binding Edition :=
  ⟨article9,reviewed2018 inputs article9 `resourceOwnership [`resourceOwnership.classification]
    .definition ownershipNorm⟩

def duties : CheckedSentence.Binding Edition :=
  ⟨article9,reviewed2018 inputs article9 `protectResources
    [`protectResources.guarantee,`protectResources.protection]
    .duty dutiesNorm⟩

def ban : CheckedSentence.Binding Edition :=
  ⟨article9,reviewed2018 inputs article9 `prohibitEncroachment
    [`prohibitEncroachment.modality] .prohibition banNorm⟩

#guard ownership.describe.isSome
#guard duties.describe.isSome
#guard ban.describe.isSome

end CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionResources
