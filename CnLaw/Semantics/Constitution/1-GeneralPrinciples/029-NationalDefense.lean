import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions
/-!
# 宪法总纲：武装力量的归属、任务与国家职责

归属原则、第一款的任务列举、第二款的建设职责分别表达。
本条的任务和职责不直接赋予某个机关具体命令权，也不确认某项执行行动。
-/
namespace CnLaw.Semantics.Constitution.NationalDefense
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article29
  retained_from .enacted1982
  where
  | S armedForcesBelong source 29 "1"
    | NOUN .nsubj
      | NOUN .adjunction
        | PROPN "中华人民共和国" => use_term stateNature.prcTerm as state
        | PART "的", { explanation := "限定武装力量的国家归属。", value := .term armedForcesBelong.state }
      | NOUN use_term complianceDuty.armedForcesTerm
        | ADJ "武装" =>
            model armed : ObjectId := ⟨"cn.constitution.art29.armedForcesCharacter"⟩ =>
              { explanation := "用于区分法律所指机构类别，不描述装备或活动实施。" }
        | NOUN "力量" =>
            model forces := complianceDuty.armedForces =>
              { explanation := "本款所指武装力量整体，不能由类别名称推出具体机关或指挥关系。" }
    | VERB as belonging model modality : NKind := .purpose
      | VERB "属于" =>
          model institutionalBelonging : ObjectId := ⟨"cn.constitution.art29.constitutionalBelonging"⟩ =>
            { explanation := "连接整体与人民；不是个体物权、指挥权限或行动许可。" }
      | NOUN "人民" .obj =>
          use_term popularSovereignty.peopleTerm as holder =>
            { explanation := "以人民为整体确认制度归属，不是个人对特定资产的私有权。" }
    | PUNCT "。"

  | S constitutionalMissions source 29 "1"
    | NOUN .nsubj
      | NOUN .adjunction
        | PRON "它" =>
            model forces := armedForcesBelong.forces =>
              { explanation := "直接回指同款上一句的武装力量，不回指人民或国家机关。" }
        | PART "的", { explanation := "任务归于前句武装力量。", value := .term constitutionalMissions.forces }
      | NOUN "任务" =>
          model mandate : ObjectId := ⟨"cn.constitution.art29.institutionalMission"⟩ =>
            { explanation := "列举任务，不是某一机构命令的授权书。" }
    | AUX "是", { explanation := "引出六项并列任务。", value := .term constitutionalMissions.mandate }
    | VERB as missions model modality : NKind := .purpose
      | VERB
        | VERB "巩固" =>
            model consolidation : ObjectId := ⟨"cn.constitution.art29.constitutionalConsolidation"⟩ =>
              { explanation := "条文中的一项法定任务的行为。" }
        | NOUN "国防" .obj =>
            model consolidate : ObjectId := ⟨"cn.constitution.art29.consolidateDefense"⟩ =>
              { explanation := "按条文记录任务种类，不规定操作方案。" }
      | PUNCT "，"
      | VERB .conj
        | VERB "抵抗" =>
            model resistance : ObjectId := ⟨"cn.constitution.art29.constitutionalResistance"⟩ =>
              { explanation := "记录制度上的防御任务，不说明行动具体方式。" }
        | NOUN "侵略" .obj =>
            model resist : ObjectId := ⟨"cn.constitution.art29.resistAggression"⟩ =>
              { explanation := "按条文记录防御性任务，不确认个案发生或谁能行动。" }
      | PUNCT "，"
      | VERB .conj
        | VERB "保卫" =>
            model protectCountry : ObjectId := ⟨"cn.constitution.art29.protectCountryAction"⟩ =>
              { explanation := "与祖国这一任务对象相连。" }
        | NOUN "祖国" .obj =>
            model homeland : ObjectId := ⟨"cn.constitution.art29.protectHomeland"⟩
      | PUNCT "，"
      | VERB .conj
        | VERB "保卫" =>
            model protectWork : ObjectId := ⟨"cn.constitution.art29.protectPeacefulWorkAction"⟩ =>
              { explanation := "与和平劳动这一任务对象相连。" }
        | NOUN .obj
          | NOUN .adjunction
            | NOUN "人民" => use_term popularSovereignty.peopleTerm as workers => { explanation := "和平劳动的主体。" }
            | PART "的", { explanation := "人民限定和平劳动。", value := .term constitutionalMissions.workers }
          | ADJ "和平" =>
              model peacefulCharacter : ObjectId := ⟨"cn.constitution.art29.peacefulCharacter"⟩ =>
                { explanation := "限定人民劳动对象的性质，不关连其他任务。" }
          | NOUN "劳动" =>
              model peacefulLabor : ObjectId := ⟨"cn.constitution.art29.peacefulLabor"⟩ =>
                { explanation := "此项明确保护人民的和平劳动，与前一项对象不同。" }
      | PUNCT "，"
      | VERB .conj
        | VERB "参加" =>
            model participation : ObjectId := ⟨"cn.constitution.art29.participateNationalBuilding"⟩ =>
              { explanation := "描述参与国家建设的任务。" }
        | NOUN .obj
          | NOUN "国家" =>
              model nationalState := stateNature.subject =>
                { explanation := "限定建设事业属于国家范围。" }
          | NOUN "建设" =>
              model buildingAction : ObjectId := ⟨"cn.constitution.art29.nationBuildingAction"⟩ =>
                { explanation := "为参与对象的事业活动，不与第二款武装力量建设混同。" }
          | NOUN "事业" =>
              model nationBuilding : ObjectId := ⟨"cn.constitution.art29.nationBuilding"⟩ =>
                { explanation := "另列参加国家建设的任务，不是具体项目的授权。" }
      | PUNCT "，"
      | VERB .conj
        | ADV "努力" =>
            model effort : ObjectId := ⟨"cn.constitution.art29.effortToServe"⟩ =>
              { explanation := "只支配为人民服务，不修饰全部任务。" }
        | ADP .adjunction .obl
          | ADP "为", { explanation := "引出服务对象。", value := .term constitutionalMissions.beneficiaries }
          | NOUN "人民" .obl =>
              use_term popularSovereignty.peopleTerm as beneficiaries =>
                { explanation := "服务对象，区别于承担任务的武装力量。" }
        | VERB "服务" =>
            model publicService : ObjectId := ⟨"cn.constitution.art29.publicService"⟩ =>
              { explanation := "另列为人民服务；「努力」只限定这一项。" }
    | PUNCT "。"

  | S buildDefenseInstitutions source 29 "2"
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state =>
        { explanation := "加强建设和增强国防力量的国家职责。" }
    | VERB as actions model modality : NKind := .duty
      | VERB
        , { description := "三个方向共同限定建设，不能由方向名称推出具体措施。" }
        | VERB "加强" =>
            model strengthen : ObjectId := ⟨"cn.constitution.art29.strengthenDefenseInstitutions"⟩ =>
              { explanation := "国家义务之一，修饰建设。" }
        | NOUN .obj
          | NOUN .adjunction .nmod
            | NOUN .adjunction .nmod
              | NOUN use_term complianceDuty.armedForcesTerm
                | ADJ "武装" .amod =>
                    model armed := armedForcesBelong.armed
                | NOUN "力量" =>
                    model forces := armedForcesBelong.forces =>
                      { explanation := "复用第一款的对象；此处职责主体仍是国家。" }
              | PART "的",
                { explanation := "三个方向均为武装力量建设方向。" }
              , { description := "武装力量限定三项建设方向。", adjunctDistribution := .distributive }
            | NOUN
              | NOUN "革命化" =>
                  model revolutionary : ObjectId := ⟨"cn.constitution.art29.revolutionary"⟩ =>
                    { explanation := "建设方向之一。" }
              | PUNCT "、"
              | NOUN "现代化" .conj =>
                  model modernized : ObjectId := ⟨"cn.constitution.art29.modernized"⟩ =>
                    { explanation := "独立列举的现代化方向。" }
              | PUNCT "、"
              | NOUN "正规化" .conj =>
                  model regularized : ObjectId := ⟨"cn.constitution.art29.regularized"⟩ =>
                    { explanation := "独立列举的正规化方向。" }
            | PART "的" .case, { explanation := "三个方向共享建设。" }
          | NOUN "建设" =>
              model building : ObjectId := ⟨"cn.constitution.art29.institutionalBuilding"⟩ =>
                { explanation := "三个方向共同限定建设，不承诺具体执行手段。" }
      | PUNCT "，"
      | VERB .conj
        | VERB "增强" =>
            model augment : ObjectId := ⟨"cn.constitution.art29.augmentDefenseCapacity"⟩ =>
              { explanation := "后项独立职责，不等同于前三个建设方向。" }
        | NOUN .obj export_term defenseCapacityTerm
          | NOUN "国防" .nmod =>
              model defenseDomain : ObjectId := ⟨"cn.constitution.art29.defenseDomain"⟩ =>
                { explanation := "限定力量的国防领域。" }
          | NOUN "力量" =>
              model defenseCapacity : ObjectId := ⟨"cn.constitution.art29.defenseCapacity"⟩ =>
                { explanation := "第二项职责的国防力量，不和武装力量概念混同。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.NationalDefense

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«0-Preamble».«013-ConstitutionalStatusAndDuty»
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«029-NationalDefense»
import CnLaw.Semantics.Constitution.Tests.Semantics.InstitutionEvidence
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»

open CnLaw.Semantics.Constitution.Tests.Sources

namespace CheckScope29
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.Semantics.Constitution
open Tests.InstitutionEvidence NationalDefense
private def inputs29 := [Preamble.Paragraph13.preamble,
  Preamble.Paragraph05.preamble,GeneralPrinciple.article1,GeneralPrinciple.article2,
  EthnicRelations.article4,RuleOfLaw.article5,NationalDefense.article29]
private def registry29 := (HistoricalCorpus.registryFor inputs29).toOption
private def sentences := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article29] article29).getD []
#guard sentences.length == 18
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "1")).length == 12
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 6


private def people : ObjectId := ⟨"cn.constitution.people"⟩
private def forces : ObjectId := ⟨"cn.category.armedForces"⟩
private def country : ObjectId := ⟨"cn-prc"⟩

private structure Task where
  act : ObjectId
  target : ObjectId
  requirements : List ObjectId

private def duties (e : Edition) (actor : ObjectId) : Option (List Task) := do
  let db ← registry29
  let s ← (db.atEdition (article29.key `constitutionalMissions) e).toOption
  let owner ← idAt (← loc s `constitutionalMissions.forces)
  if owner != actor then return []
  let list ← loc s `constitutionalMissions.missions
  guard (list.modality == some .purpose)
  let clauses := (← list.children).filter (·.node.row.grammar.category == .lex .VERB)
  let [_,_,_,work,construction,service] := clauses | none
  let mut result := []
  for clause in clauses do
    if clause.id == service.id then
      let [effort,prep,verb] ← clause.children | none
      let (_,target) ← prep.adposition .obl
      guard (idAt target == some people)
      result := result ++ [⟨← idAt verb,← idAt target,[← idAt effort]⟩]
    else
      let [verb,target] ← clause.children | none
      let f ← verb.predication.toOption
      guard (f.object.id == target.id && f.modality == some .purpose)
      if clause.id == work.id then
        let [workers,peaceful,labor] ← target.children | none
        result := result ++ [⟨← idAt verb,← idAt labor,[← idAt workers,← idAt peaceful]⟩]
      else if clause.id == construction.id then
        let [state,build,item] ← target.children | none
        guard (idAt state == some country)
        result := result ++ [⟨← idAt verb,← idAt item,[← idAt build]⟩]
      else
        result := result ++ [⟨← idAt verb,← idAt target,[]⟩]
  return result

private def ownership (e : Edition) : Option (ObjectId × NKind × ObjectId × String) := do
  let db ← registry29
  let s ← (db.atEdition (article29.key `armedForcesBelong) e).toOption
  let f ← (← loc s `armedForcesBelong.institutionalBelonging).predication.toOption
  let [_,army] ← f.subject.children | none
  let cited ← (army.resolve `complianceDuty.armedForcesTerm).toOption
  let subject ← idAt cited.origin
  let [character,head] ← army.children | none
  guard (idAt character == some ⟨"cn.constitution.art29.armedForcesCharacter"⟩ &&
    idAt head == some subject && idAt (← loc s `armedForcesBelong.state) == some country)
  return (subject,← f.modality,← idAt f.object,army.spelling)

private def buildRows (e : Edition) (actor : ObjectId) :
    Option (List (ObjectId × ObjectId) × Option ObjectId) := do
  let db ← registry29
  let s ← (db.atEdition (article29.key `buildDefenseInstitutions) e).toOption
  let f ← (← loc s `buildDefenseInstitutions.strengthen).predication.toOption
  let g ← (← loc s `buildDefenseInstitutions.augment).predication.toOption
  guard (idAt f.predicate == some ⟨"cn.constitution.art29.strengthenDefenseInstitutions"⟩ &&
    idAt g.predicate == some ⟨"cn.constitution.art29.augmentDefenseCapacity"⟩ &&
    f.subject.id == g.subject.id && f.modality == some .duty && g.modality == some .duty)
  if (← idAt f.subject) != actor then return ([],none)
  let [modifier,head] ← f.object.children | none
  let [owner,items,_] ← modifier.children | none
  guard (owner.node.row.grammar.distribution == .distributive &&
    owner.node.row.grammar.dependency == some .nmod && idAt head == some ⟨"cn.constitution.art29.institutionalBuilding"⟩ &&
    idAt (← qualifier g.object .nmod) == some ⟨"cn.constitution.art29.defenseDomain"⟩)
  let group ← modifier.projectedGroup
  let explicit ← items.coordination
  guard (group.members.map (·.id) == explicit.members.map (·.id) &&
    group.members.all (fun member => (group.modifiersFor member).any fun mods => mods.any (·.id == owner.id)) &&
    (group.modifiersFor head).isNone)
  let rows ← explicit.members.mapM fun item => do
    return (← idAt owner,← idAt item)
  return (rows,some (← idAt g.object))

private def expectedBuild : List (ObjectId × ObjectId) :=
  [(forces,⟨"cn.constitution.art29.revolutionary"⟩),(forces,⟨"cn.constitution.art29.modernized"⟩),
    (forces,⟨"cn.constitution.art29.regularized"⟩)]
private def tasks := (duties .amended2018 forces).getD []

-- Article 29 uses Article 5's intervening export of the first identity
-- declared in the Preamble. A missing owner is not positive evidence.
#guard HistoricalCorpus.supportedEditions.all fun e => (show Option Bool from do
  let db ← registry29
  let s ← (db.atEdition (article29.key `armedForcesBelong) e).toOption
  let f ← (← loc s `armedForcesBelong.institutionalBelonging).predication.toOption
  let [_,army] ← f.subject.children | none
  let middle ← (army.resolve `complianceDuty.armedForcesTerm).toOption
  guard (middle.targetKey == RuleOfLaw.article5.key `complianceDuty)
  let [.exported written] := middle.origin.node.row.grammar.references | none
  let first ← (middle.origin.resolve written).toOption
  guard (first.targetKey == Preamble.Paragraph13.preamble.key `constitutionalDuty &&
    first.target.edition == e && middle.target.edition == e &&
    idAt middle.origin == some forces && idAt first.origin == some forces)
  let incomplete ← (HistoricalCorpus.registryFor inputs29.tail).toOption
  let missing ← (incomplete.atEdition (article29.key `constitutionalMissions) e).toOption
  return idAt (← loc missing `constitutionalMissions.forces) == none).getD false
#guard (ownership .amended2018).any fun r => r.2.2.1 == people
#guard (ownership .amended2018).any fun r => r.2.1 == .purpose
#guard (ownership .amended2018).any fun r => (duties .amended2018 r.1).any fun ts => ts.length == 6
#guard (buildRows .amended2018 country).any fun r => r.1.map (·.1) == [forces,forces,forces]
#guard HistoricalCorpus.supportedEditions.all fun e => (duties e forces).any fun ts => ts.length == 6
#guard HistoricalCorpus.supportedEditions.all fun e => (buildRows e country).any fun r => r.1 == expectedBuild
#guard (tasks.map (·.target)).eraseDups.length == 6
#guard HistoricalCorpus.supportedEditions.all fun e => ownership e == some (forces,.purpose,people,"武装力量")
#guard tasks.length == 6
#guard (tasks.map (·.act)).eraseDups.length == 6
#guard (duties .amended2018 people).any List.isEmpty
#guard buildRows .amended2018 country == some (expectedBuild,some ⟨"cn.constitution.art29.defenseCapacity"⟩)
#guard buildRows .amended2018 ⟨"differentActor"⟩ == some ([],none)
#guard (ownership .amended2018).any fun r => r.2.2.2 == "武装力量"
#guard (ownership .enacted1982).any fun r => r.1 == forces
#guard (ownership .enacted1982).any fun r => r.2.2.1 == people
#guard (tasks.filter (·.requirements.contains ⟨"cn.constitution.art29.effortToServe"⟩)).map
    (fun task => (task.act,task.target)) == [(⟨"cn.constitution.art29.publicService"⟩,people)]
#guard HistoricalCorpus.supportedEditions.all fun e =>
  buildRows e country == some (expectedBuild,some ⟨"cn.constitution.art29.defenseCapacity"⟩)
#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article29] article29 (fun site index =>
  (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.childSpellings index).any fun groups =>
    if site.source.provision.paragraph == "2" then
      groups.contains ["武装力量的", "革命化、现代化、正规化", "的"] &&
        groups.contains ["增强", "国防力量"]
    else if site.source.quotation.startsWith "它" then
      groups.contains ["它的任务", "是", "巩固国防，抵抗侵略，保卫祖国，保卫人民的和平劳动，参加国家建设事业，努力为人民服务", "。"] &&
        groups.contains ["保卫", "祖国"] && groups.contains ["保卫", "人民的和平劳动"] &&
        groups.contains ["努力", "为人民", "服务"]
    else groups.contains ["中华人民共和国的武装力量", "属于人民", "。"]
)).isSome


#guard HistoricalCorpus.supportedEditions.all fun e => Id.run do
  let some allTasks := duties e forces | return false
  let pairs := allTasks.map fun row => (row.act,row.target)
  let assess := fun missing => allTasks.filterMap fun row =>
    let status := FactStatus.all (row.requirements.map fun req =>
      if req == missing then .undetermined else .established)
    if status == .established then none else some (row.act,row.target,status)
  return pairs == [
    ((⟨"cn.constitution.art29.constitutionalConsolidation"⟩ : ObjectId),(⟨"cn.constitution.art29.consolidateDefense"⟩ : ObjectId)),
    ((⟨"cn.constitution.art29.constitutionalResistance"⟩ : ObjectId),(⟨"cn.constitution.art29.resistAggression"⟩ : ObjectId)),
    ((⟨"cn.constitution.art29.protectCountryAction"⟩ : ObjectId),(⟨"cn.constitution.art29.protectHomeland"⟩ : ObjectId)),
    ((⟨"cn.constitution.art29.protectPeacefulWorkAction"⟩ : ObjectId),(⟨"cn.constitution.art29.peacefulLabor"⟩ : ObjectId)),
    ((⟨"cn.constitution.art29.participateNationalBuilding"⟩ : ObjectId),(⟨"cn.constitution.art29.nationBuilding"⟩ : ObjectId)),
    ((⟨"cn.constitution.art29.publicService"⟩ : ObjectId),people)] &&
    (duties e people).any List.isEmpty &&
    assess ⟨"cn.constitution.art29.institutionalMission"⟩ == [] &&
    [people,⟨"cn.constitution.art29.peacefulCharacter"⟩].all (fun missing =>
      assess missing == [(⟨"cn.constitution.art29.protectPeacefulWorkAction"⟩,
        ⟨"cn.constitution.art29.peacefulLabor"⟩,.undetermined)]) &&
    assess ⟨"cn.constitution.art29.nationBuildingAction"⟩ ==
      [(⟨"cn.constitution.art29.participateNationalBuilding"⟩,⟨"cn.constitution.art29.nationBuilding"⟩,.undetermined)] &&
    assess ⟨"cn.constitution.art29.effortToServe"⟩ ==
      [(⟨"cn.constitution.art29.publicService"⟩,people,.undetermined)]
end CheckScope29
CNLAW-END-TESTS -/
