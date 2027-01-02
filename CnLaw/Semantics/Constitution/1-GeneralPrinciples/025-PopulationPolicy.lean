import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions
/-!
# 宪法总纲：人口政策及其发展目标

本条陈述国家的人口政策及其协调目标，不设定个人生育数量、行政手段、给付资格或处罚。
-/
namespace CnLaw.Semantics.Constitution.PopulationPolicy
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article25
  retained_from .enacted1982
  where
  | S populationPolicy source 25 "1"
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state =>
        { explanation := "政策的国家主体，不能据此指定具体执法机关。" }
    | VERB
      , { description := "「使」引出推行政策所要达到的目的，不陈述已经达到的事实。" }
      | VERB
        | VERB "推行" =>
            model promote : ObjectId := ⟨"cn.constitution.art25.implementPolicy"⟩ =>
              { explanation := "国家推行政策的行动，与政策目标是否已经实现分别核对。" }
        | NOUN .obj export_term familyPlanningTerm
          | NOUN "计划" .compound =>
              model birthPlanning : ObjectId := ⟨"cn.constitution.art25.plannedBirthPolicyCharacter"⟩ =>
                { explanation := "限定生育政策，不是经济社会发展计划。" }
          | VERB "生育" =>
              model policy : ObjectId := ⟨"cn.constitution.art25.familyPlanning"⟩ =>
                { explanation := "本句推行的政策；不从中推断某一时期的具体生育数量规定。" }
      | PUNCT "，"
      | VERB .conj .purpose model modality : NKind := NKind.purpose
        | VERB "使" =>
            model goal : ObjectId := ⟨"cn.constitution.art25.populationAlignmentGoal"⟩ =>
              { explanation := "引出实施政策的目的，不证明目的达成。" }
        | S .ccomp
          | NOUN .nsubj
            | NOUN .adjunction
              | NOUN "人口" =>
                  model population : ObjectId := ⟨"cn.constitution.art25.population"⟩ =>
                    { explanation := "增长所指为人口，不是某个个人或户。" }
              | PART "的", { explanation := "限定增长的主体为人口。", value := .term populationPolicy.population }
            | NOUN "增长" =>
                model populationGrowth : ObjectId := ⟨"cn.constitution.art25.populationGrowth"⟩ =>
                  { explanation := "协调关系的一方，不是已经测得的增长率或个案事实。" }
          | VERB
            , { description := "适应关系需要已知的增长、发展计划以及二者相符的独立证据，不从推行政策推出已成事实。" }
            | ADP .adjunction .obl
              | ADP "同", { explanation := "引入适应关系的比较项。", value := .term populationPolicy.developmentPlan }
              | NOUN .obl export_term developmentPlanTerm
                | NOUN .adjunction as dimensions
                  | NOUN "经济" =>
                      model economicScope := publicOwnershipFoundation.economicDomain =>
                        { explanation := "发展计划的经济维度之一。" }
                  | CCONJ "和"
                  | NOUN "社会" .conj =>
                      model socialScope : ObjectId := ⟨"cn.constitution.art25.socialDevelopmentDomain"⟩ =>
                        { explanation := "发展计划的社会维度，不能由经济维度代替。" }
                | NOUN "发展" .compound =>
                    model development : ObjectId := ⟨"cn.constitution.art25.developmentInPlan"⟩ =>
                      { explanation := "同一个发展计划含经济与社会两方面。" }
                | NOUN "计划" =>
                    model developmentPlan : ObjectId :=
                      ⟨"cn.constitution.art25.economicAndSocialDevelopmentPlan"⟩ =>
                        { explanation := "经济和社会共享「发展计划」，未指定具体计划、年份或指标。" }
            | ADV "相", { explanation := "修饰适应，要求两端相符。", value := .term populationPolicy.compatibility }
            | VERB "适应" =>
                model compatibility : ObjectId := ⟨"cn.constitution.art25.growthPlanCompatibility"⟩ =>
                  { explanation := "关系的一端是人口增长，另一端是经济社会发展计划；须核二者是否相符。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.PopulationPolicy

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«025-PopulationPolicy»
import CnLaw.Semantics.Constitution.Tests.Semantics.InstitutionEvidence
import CnLaw.Kernel.Syntax.Compiler.StaticRoster
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«006-EconomicSystem»

open CnLaw.Semantics.Constitution.Tests.Sources

namespace CheckScope25
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.Semantics.Constitution
open Tests.InstitutionEvidence PopulationPolicy
private def inputsWithoutFirstSource := [GeneralPrinciple.article1,EthnicRelations.article4,EconomicSystem.article6,PopulationPolicy.article25]
private def inputs : List (Article Edition Label Bindings) := registered_articles%
private def registry25 := (HistoricalCorpus.registryFor inputs).toOption

#guard HistoricalCorpus.supportedEditions.all fun e => (show Option Bool from do
  let complete ← registry25
  let missing ← (HistoricalCorpus.registryFor inputsWithoutFirstSource).toOption
  let available ← (complete.atEdition (article25.key `populationPolicy) e).toOption
  let absent ← (missing.atEdition (article25.key `populationPolicy) e).toOption
  let actor ← (query available `populationPolicy.state).toOption
  let unavailable ← (query absent `populationPolicy.state).toOption
  return actor.cursor.objectId.toOption == some ⟨"cn-prc"⟩ &&
    unavailable.cursor.objectId.toOption.isNone &&
    available.record.site == absent.record.site).getD false

private def sentences := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article25] article25).getD []
#guard sentences.length == 6
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard sentences.all (·.source.provision.paragraph == "1")


private def plan25 (e : Edition) (implementation fit growth plan social policy : FactStatus)
    (actor : ObjectId := ⟨"cn-prc"⟩) : Option (FactStatus × FactStatus) := do
  let db ← registry25
  let s ← (db.atEdition (article25.key `populationPolicy) e).toOption
  let act ← (← loc s `populationPolicy.promote).predication.toOption
  let goal ← loc s `populationPolicy.goal
  let effect ← goal.parent?
  let host ← effect.parent?
  let [action,_,result] ← host.children | none
  guard (effect.id == result.id && action.id == (← act.predicate.parent?).id &&
    effect.node.row.grammar.link == some .purpose && effect.modality == some .purpose &&
    action.node.row.grammar.link.isNone && effect.node.row.grammar.dependency == some .conj)
  let clause ← effect.role .ccomp
  let [subject,predicate] ← clause.children | none
  let [who,increase] ← subject.children | none
  let [prep,_,relation] ← predicate.children | none
  let (_,target) ← prep.adposition .obl
  let [dimensions,development,head] ← target.children | none
  let [economy,society] := (← dimensions.coordination).members | none
  let character ← qualifier act.object .compound
  guard ((← clause.role .nsubj).id == subject.id && idAt who == some ⟨"cn.constitution.art25.population"⟩ &&
    idAt increase == some ⟨"cn.constitution.art25.populationGrowth"⟩ &&
    idAt development == some ⟨"cn.constitution.art25.developmentInPlan"⟩ &&
    idAt head == some ⟨"cn.constitution.art25.economicAndSocialDevelopmentPlan"⟩ &&
    idAt economy == some ⟨"cn.constitution.art6.economicDomain"⟩ &&
    idAt society == some ⟨"cn.constitution.art25.socialDevelopmentDomain"⟩)
  let state ← idAt act.subject
  let event : ObjectId := ⟨"occasion"⟩
  let implemented : FactKey ObjectId := ⟨s.record.site,act.predicate.id,event,
    .relation actor (← idAt act.predicate) (← idAt act.object)⟩
  let matched : FactKey ObjectId := ⟨s.record.site,relation.id,event,
    .relation (← idAt increase) (← idAt relation) (← idAt head)⟩
  let means : FactKey ObjectId := ⟨s.record.site,character.id,event,
    .association actor (← idAt character) (← idAt act.object)⟩
  let observed : Observations ObjectId := [
    (⟨s.record.site,act.predicate.id,event,.relation state ⟨"cn.constitution.art25.implementPolicy"⟩
      ⟨"cn.constitution.art25.familyPlanning"⟩⟩,implementation),
    (⟨s.record.site,relation.id,event,.relation ⟨"cn.constitution.art25.populationGrowth"⟩
      ⟨"cn.constitution.art25.growthPlanCompatibility"⟩ ⟨"cn.constitution.art25.economicAndSocialDevelopmentPlan"⟩⟩,fit),
    (⟨s.record.site,character.id,event,.association state ⟨"cn.constitution.art25.plannedBirthPolicyCharacter"⟩
      ⟨"cn.constitution.art25.familyPlanning"⟩⟩,policy)]
  let wrong : FactKey ObjectId := ⟨s.record.site,character.id,event,.association state (← idAt head) (← idAt act.object)⟩
  guard (means.read [(wrong,.established)] == .undetermined)
  let competent := FactStatus.ofBool (actor == state)
  return (FactStatus.all [competent,implemented.read observed,means.read observed],
    FactStatus.all [competent,growth,plan,social,matched.read observed])

private def assess (implementation fit : FactStatus) (growth plan : FactStatus := .established) :=
  plan25 .amended2018 implementation fit growth plan .established .established
#guard HistoricalCorpus.supportedEditions.all fun e =>
  plan25 e .established .established .established .established .established .established ==
    some (.established,.established)
private def source25 (terms := true) : Option Bool := do
  let db ← registry25
  for e in HistoricalCorpus.supportedEditions do
    let s ← (db.atEdition (article25.key `populationPolicy) e).toOption
    let policy ← (s.term `populationPolicy.familyPlanningTerm).toOption
    let plan ← (s.term `populationPolicy.developmentPlanTerm).toOption
    let growth ← loc s `populationPolicy.populationGrowth
    if terms then
      guard (policy.origin.spelling == "计划生育" && plan.origin.spelling == "经济和社会发展计划")
    else
      guard ((← idAt growth) != (← idAt plan.origin) && (← idAt policy.origin) != (← idAt plan.origin))
  return true
#guard source25 false == some true
#guard assess .negated .established == some (.negated,.established)
#guard assess .established .established == some (.established, .established)
#guard assess .established .established .undetermined .established == some (.established, .undetermined)
#guard assess .established .established .established .undetermined == some (.established, .undetermined)
#guard assess .established .undetermined == some (.established, .undetermined)
#guard assess .established .negated == some (.established, .negated)
#guard assess .undetermined .established == some (.undetermined, .established)

private def reversed25 : Option Bool := do
  let db ← registry25
  let s ← (db.atEdition (article25.key `populationPolicy) .amended2018).toOption
  let action ← (← loc s `populationPolicy.promote).parent?
  let target ← (← loc s `populationPolicy.goal).parent?
  let rows := s.record.tree.rows.zipIdx.map fun (r,i) =>
    if action.id == i then {r with grammar := {r.grammar with link := some .purpose}}
    else if target.id == i then {r with grammar := {r.grammar with link := none}}
    else r
  let tree ← certify rows
  return tree.index.text == s.record.tree.index.text && !validate s s.record.site rows
#guard reversed25 == some true
#guard source25 true == some true
private def typedAlignment (social : FactStatus) :=
  plan25 .amended2018 .established .established .established .established social .established
#guard typedAlignment .established == some (.established, .established)
#guard typedAlignment .undetermined == some (.established, .undetermined)
#guard typedAlignment .negated == some (.established, .negated)

#guard HistoricalCorpus.supportedEditions.all fun e =>
  plan25 e .established .established .established .established .negated .established == some (.established,.negated)
#guard plan25 .amended2018 .established .established .established .established .established .established
  ⟨"individual"⟩ == some (.negated,.negated)
#guard plan25 .amended2018 .established .established .established .established .established .undetermined ==
  some (.undetermined,.established)
end CheckScope25
CNLAW-END-TESTS -/
