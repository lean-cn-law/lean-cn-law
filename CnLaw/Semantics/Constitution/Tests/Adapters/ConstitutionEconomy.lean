-- @audit-support
import CnLaw.Kernel.Syntax.Tree.Predication
import CnLaw.Semantics.Constitution.Tests.Adapters.Reviewed
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«007-StateOwnershipEconomy»
import CnLaw.Kernel.Syntax.Compiler.StaticRoster
import CnLaw.Semantics.Constitution.«0-Preamble».«001-HistoricalOrigins»
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Semantics.Constitution.«0-Preamble».«006-SocialistTransformation»
import CnLaw.Semantics.Constitution.«0-Preamble».«011-EthnicRelations»

namespace CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionEconomy
open CnLawNormVerify CnLawNormVerify.ArticleAlignment CnLaw.Syntax.Static
open GeneralPrinciple EthnicRelations StateOwnershipEconomy

private def project {db : Registry Edition} {key} {s : Selected db key}
    (root : Cursor s) (kind : NKind) : Option Norm := do
  let [agent,predicate,_] ← root.children | none
  let [act,object] ← predicate.children | none
  let [shared,pair] ← object.children | none
  let [economy,link] ← shared.children | none
  let [secure,conjunction,develop] ← pair.children | none
  for (word,name) in [(agent,`protectEconomy.state),(act,`protectEconomy.guarantee),
      (secure,`protectEconomy.secure),(develop,`protectEconomy.develop)] do
    guard ((← (query s name).toOption).id == word.id)
  for marker in [link,conjunction] do
    let row := marker.node.row
    guard (row.names.isEmpty && row.value.isNone && row.grammar.references.isEmpty)
  let frame ← act.predication.toOption
  let [first,second] ← frame.targets.toOption | none
  guard (frame.subject.id == agent.id && frame.object.id == object.id && frame.modality == some kind &&
    first.member.id == secure.id && second.member.id == develop.id &&
    first.modifiers.map (·.id) == [shared.id] && second.modifiers.map (·.id) == [shared.id])
  let actor ← (agent.resolve `protectionAndRelations.stateActorTerm).toOption
  let target ← (economy.resolve `economicRole.stateOwnedEconomyTerm).toOption
  let ownership := (← (query target.target `economicRole.stateOwned).toOption).cursor
  guard (actor.targetKey == article4.key `protectionAndRelations &&
    actor.origin.identity == some ⟨"cn-prc"⟩ && target.targetKey == article7.key `economicRole &&
    target.origin.node.start ≤ ownership.id && ownership.id ≤ target.origin.id &&
    ownership.identity == some ⟨"cn.constitution.art7.stateOwnedEconomy"⟩)
  guard (shared.node.row.grammar.dependency == some .nmod && shared.node.row.grammar.adjunction &&
    !pair.node.row.grammar.adjunction && link.spelling == "的" &&
    conjunction.spelling == "和" && develop.node.row.grammar.dependency == some .conj &&
    secure.identity == some ⟨"cn.constitution.art7.consolidation"⟩ &&
    develop.identity == some ⟨"cn.constitution.art7.development"⟩)
  simplePredication root kind

private def reviewInputs : List Author := registered_articles%

def guarantee : CheckedSentence.Binding Edition :=
  ⟨article7, reviewed2018 reviewInputs article7 `protectEconomy
    [`protectEconomy.guarantee] .duty project⟩

#guard guarantee.describe.isSome
end CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionEconomy
