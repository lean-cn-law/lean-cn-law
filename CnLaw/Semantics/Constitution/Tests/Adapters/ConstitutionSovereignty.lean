-- @audit-support
import CnLaw.Semantics.Constitution.Tests.Adapters.Reviewed
import CnLaw.Kernel.Syntax.Tree.Nominal
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Kernel.Syntax.Compiler.StaticRoster
import CnLaw.Semantics.Constitution.«0-Preamble».«001-HistoricalOrigins»
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Semantics.Constitution.«0-Preamble».«006-SocialistTransformation»

/-! Article 2. Compare the holder, both channels of exercise, the shared
act and the three matters. A definition of organs confers no authority. -/
namespace CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionSovereignty
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.Organization CnLaw.LegalModel
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLawNormVerify CnLawNormVerify.ArticleAlignment CnLaw.Syntax.Static

variable {db : Registry Edition} {key : ProvisionId} {s : Selected db key}

private def inputs : List Author := registered_articles%

private def ownership (root : Cursor s) (kind : NKind) : Option Norm := do
  let [subject,predicate,stop] ← root.children | none
  let [scope,body] ← subject.children | none
  let [country,particle] ← scope.children | none
  let [allPower,power] ← body.children | none
  let [act,people] ← predicate.children | none
  guard ((← country.objectId.toOption) == ⟨"cn-prc"⟩ &&
    (← allPower.binding).meaning == some (.quantifier .universal) &&
    power.identity == some ⟨"cn.constitution.allPower"⟩ &&
    act.identity == some ⟨"cn.constitution.art2.belongsToPeople"⟩ &&
    people.identity == some ⟨"cn.constitution.people"⟩ && particle.spelling == "的" && stop.spelling == "。")
  return {kind, who := country.spelling, what := body.spelling ++ predicate.spelling, quote := s.record.site.source.quotation}

def exercise (root : Cursor s) (kind : NKind) : Option Norm := do
  let [subject,copula,objects,_] ← root.children | none
  let [modifier,organ] ← subject.children | none
  let [actor,act,target,_] ← modifier.children | none
  let [country,power] ← target.children | none
  let [national,localBody] := (← objects.coordination).members | none
  let [levels,_] ← localBody.children | none
  let [_,levelGroup] ← levels.children | none
  let [allLevels,level] ← levelGroup.children | none
  guard (subject.node.row.grammar.dependency == some .nsubj &&
    actor.node.row.grammar.dependency == some .nsubj &&
    target.node.row.grammar.dependency == some .obj && objects.node.row.grammar.dependency == some .obj &&
    (← actor.objectId.toOption) == ⟨"cn.constitution.people"⟩ &&
    act.identity == some ⟨"cn.constitution.art2.exerciseStatePower"⟩ &&
    (← country.objectId.toOption) == ⟨"cn-prc"⟩ && power.identity == some ⟨"cn.constitution.statePower"⟩ &&
    organ.identity == some ⟨"cn.constitution.statePowerOrgan"⟩ && copula.modality == some .definition &&
    (← allLevels.binding).meaning == some (.quantifier .universal) &&
    level.identity == some ⟨"cn.constitution.art2.organLevel"⟩ &&
    national.objectReference.toOption == some (.object ⟨"cn-npc"⟩) &&
    (← localBody.binding).referent == some (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_congress"⟩))
  return {kind, who := objects.spelling, what := act.spelling ++ target.spelling, quote := s.record.site.source.quotation}

def management (root : Cursor s) (kind : NKind) : Option Norm := do
  let [actor,predicate,_] ← root.children | none
  let [basis,_,channels,_,actions] ← predicate.children | none
  let [first,_,second,_,third] ← actions.children | none
  guard ((← actor.objectId.toOption) == ⟨"cn.constitution.people"⟩ &&
    actor.node.row.grammar.dependency == some .nsubj)
  for (step,expected) in [first,second,third].zip ["stateAffairs","economyCultureAffairs","socialAffairs"] do
    let [act,object] ← step.children | none
    let [_,head] ← object.children | none
    guard ((← act.objectId.toOption) == ⟨"cn.constitution.art2.managePublicAffairs"⟩ &&
      head.identity == some ⟨"cn.constitution." ++ expected⟩)
  let plan ← (interpret (← (query s `publicManagement).toOption)).toOption
  guard (plan.inputs == [`publicManagement.legalBasis,`publicManagement.channels])
  let statuses := [FactStatus.established,.negated,.undetermined]
  for law in statuses do
    for means in statuses do
      guard (plan.evaluate (fun name => if name == `publicManagement.legalBasis then law else means) ==
        law.and means)
  let [intro,text] ← basis.children | none
  let [_,ways] ← channels.children | none
  let [_,forms] ← ways.children | none
  let [_,_,form] ← forms.children | none
  let [_,law] ← text.children | none
  guard (law.identity == some ⟨"cn.constitution.art2.legalBasis"⟩ &&
    form.identity == some ⟨"cn.constitution.channelsAndForms"⟩)
  return {kind, who := actor.spelling, what := predicate.spelling, cond := [intro.spelling ++ text.spelling], quote := s.record.site.source.quotation}

def holder : CheckedSentence.Binding Edition :=
  ⟨article2,reviewed2018 inputs article2 `popularSovereignty [`popularSovereignty.modality]
    .purpose ownership (.enumeration .purpose)⟩

def organs : CheckedSentence.Binding Edition :=
  ⟨article2,reviewed2018 inputs article2 `powerOrgans [`powerOrgans.identification]
    .definition exercise (.enumeration .power)⟩

def matters : CheckedSentence.Binding Edition :=
  ⟨article2,reviewed2018 inputs article2 `publicManagement [`publicManagement.management]
    .right management (.enumeration .right)⟩

#guard holder.describe.isSome
#guard organs.describe.isSome
#guard matters.describe.isSome

end CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionSovereignty
