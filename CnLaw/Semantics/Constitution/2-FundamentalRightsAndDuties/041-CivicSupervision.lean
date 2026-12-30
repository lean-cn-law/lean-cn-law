import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 宪法第二章：批评建议、申诉控告检举、处理与赔偿

批评建议不以证明违法为前提。申诉等指向所述违法失职行为，不要求
提交前取得实体裁判。捏造或歪曲事实进行诬告陷害是另行判断的禁止。
赔偿依赖侵权、损失和因果关系，不从投诉或机关处理义务直接推出。
-/
namespace CnLaw.Semantics.Constitution.CivicSupervision
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article41
  retained_from .enacted1982
  where
  | S oversight source 41 "1"
    -- AI 层级原文：句子｜中华人民共和国公民对于任何国家机关和国家工作人员，有提出批评和建议的权利；对于任何国家机关和国家工作人员的违法失职行为，有向有关国家机关提出申诉、控告或者检举的权利，但是不得捏造或者歪曲事实进行诬告陷害。
    | NOUN .nsubj condition holder  -- AI 层级原文：名词短语｜中华人民共和国公民
      | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as country =>
          { explanation := "限定行使监督权的公民身份。" }
      | NOUN "公民" =>
          use_term protectListedOwnership.citizenTerm =>
            model holder := protectListedOwnership.citizen =>
              { explanation := "沿用公民身份术语。" }
    | VERB as criticismRule  -- AI 层级原文：动词短语｜对于任何国家机关和国家工作人员，有提出批评和建议的权利
      | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜对于任何国家机关和国家工作人员
        | ADP "对于", { explanation := "批评和建议的对象。", value := .term oversight.targets }
        | NOUN .obl  -- AI 层级原文：名词短语｜任何国家机关和国家工作人员
          | DET "任何" =>
              model anyTarget : CnLaw.LegalModel.ScopeQuantifier := .universal =>
                { explanation := "统摄本短语所列范围。" }
          | NOUN .any as targets condition  -- AI 层级原文：名词短语｜国家机关和国家工作人员
            | NOUN "国家机关" =>
                model criticizedOrgan : ObjectId := ⟨"cn.constitution.art41.stateOrgan"⟩ =>
                  { explanation := "国家机关是这一短语所列的主体类别之一。" }
            | CCONJ "和"
            | NOUN "国家工作人员" .conj =>
                model criticizedOfficial : ObjectId := ⟨"cn.constitution.art41.stateOfficial"⟩ =>
                  { explanation := "与国家机关并列，不等同于所有个人。" }
      | PUNCT "，"
      | VERB "有" => model criticismAscription : NormativeAscription := .ascribes => { explanation := "确认提出批评和建议的权利。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜提出批评和建议的权利
        | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜提出批评和建议的
          | VERB "提出" =>
              model offerCriticism : ObjectId := ⟨"cn.constitution.art41.offerCriticism"⟩ =>
                { explanation := "提出针对机关或工作人员的意见。" }
          | NOUN .obj as opinions  -- AI 层级原文：名词短语｜批评和建议
            | NOUN "批评" =>
                model criticism : ObjectId := ⟨"cn.constitution.art41.criticism"⟩ =>
                  { explanation := "批评不要求预先证明被批评者违法。" }
            | CCONJ "和"
            | NOUN "建议" .conj =>
                model suggestion := serveAndAnswer.suggestions =>
                  { explanation := "同一建议概念，本句确认公民提出权，第二十七条另规定机关听取义务。" }
          | PART "的" .mark, { explanation := "提出两类意见的权利。", value := .term oversight.criticismEntitlement }
        | NOUN "权利" =>
            model criticismEntitlement : CnLaw.LegalModel.NamedNormativePosition :=
              { identity := ⟨"cn.constitution.art41.criticismEntitlement"⟩, kind := .right } =>
              { explanation := "批评或建议的权利。" }
    | PUNCT "；"
    | VERB .conj as filingRule
      -- AI 层级原文：动词短语｜对于任何国家机关和国家工作人员的违法失职行为，有向有关国家机关提出申诉、控告或者检举的权利
      | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜对于任何国家机关和国家工作人员的违法失职行为
        | ADP "对于", { explanation := "申诉等针对所述行为。", value := .term oversight.conduct }
        | NOUN .obl  -- AI 层级原文：名词短语｜任何国家机关和国家工作人员的违法失职行为
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜任何国家机关和国家工作人员的
            | NOUN  -- AI 层级原文：名词短语｜任何国家机关和国家工作人员
              | DET "任何" =>
                  model anyRespondent : CnLaw.LegalModel.ScopeQuantifier := .universal =>
                    { explanation := "统摄本短语所列范围。" }
              | NOUN .any as respondents condition  -- AI 层级原文：名词短语｜国家机关和国家工作人员
                | NOUN "国家机关" =>
                    model reportedOrgan := oversight.criticizedOrgan =>
                      { explanation := "国家机关是这一短语所列的主体类别之一。" }
                | CCONJ "和"
                | NOUN "国家工作人员" .conj =>
                    model reportedOfficial := oversight.criticizedOfficial =>
                      { explanation := "与国家机关并列，不等同于所有个人。" }
            | PART "的" .case, { explanation := "行为归于所指机关或工作人员。", value := .term oversight.respondents }
          | NOUN  -- AI 层级原文：名词短语｜违法失职行为
            | VERB .adjunction .acl .any
              | ADJ condition unlawful
                | ADJ "违法" =>
                    model unlawful : ObjectId := ⟨"cn.constitution.art41.unlawful"⟩ =>
                      { explanation := "指提出内容所述违法，不要求提交前已有定论。" }
              | VERB .conj condition dereliction
                | VERB "失职" =>
                    model dereliction : ObjectId := ⟨"cn.constitution.art41.dereliction"⟩ =>
                      { explanation := "包括所述失职，不要求同时证明违法与失职。" }
            | NOUN "行为" =>
                model conduct : ObjectId := ⟨"cn.constitution.art41.conduct"⟩ =>
                  { explanation := "违法失职行为是投诉所指事项。" }
      | PUNCT "，"
      | VERB "有" => model filingAscription : NormativeAscription := .ascribes => { explanation := "确认通过有关机关提交三类请求的权利。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜向有关国家机关提出申诉、控告或者检举的权利
        | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜向有关国家机关提出申诉、控告或者检举的
          | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜向有关国家机关
            | ADP "向", { explanation := "提出的接受方。", value := .term oversight.receivingOrgan }
            | NOUN .obl condition receivingOrgan  -- AI 层级原文：名词短语｜有关国家机关
              | ADJ "有关" .amod =>
                  model relevant : ObjectId := ⟨"cn.constitution.art41.relevant"⟩ =>
                    { explanation := "须核对是有关机关。" }
              | NOUN "国家机关" =>
                  model receivingOrgan := oversight.criticizedOrgan =>
                    { explanation := "接受提交的是有关国家机关。" }
          | VERB "提出" =>
              model file : ObjectId := ⟨"cn.constitution.art41.file"⟩ =>
                { explanation := "提出的行为本身不同于请求成立。" }
          | NOUN .obj as forms  -- AI 层级原文：名词短语｜申诉、控告或者检举
            | NOUN "申诉" export_term appealTerm =>
                model appeal : ObjectId := ⟨"cn.constitution.art41.appeal"⟩ =>
                  { explanation := "所列提交方式之一，分别判断。" }
            | PUNCT "、"
            | NOUN "控告" .conj export_term accusationTerm =>
                model accusation : ObjectId := ⟨"cn.constitution.art41.accusation"⟩ =>
                  { explanation := "所列提交方式之一，分别判断。" }
            | CCONJ "或者"
            | NOUN "检举" .conj export_term reportTerm =>
                model report : ObjectId := ⟨"cn.constitution.art41.report"⟩ =>
                  { explanation := "所列提交方式之一，分别判断。" }
          | PART "的" .mark, { explanation := "三种提出方式均受保护。", value := .term oversight.filingEntitlement }
        | NOUN "权利" =>
            model filingEntitlement : CnLaw.LegalModel.NamedNormativePosition :=
              { identity := ⟨"cn.constitution.art41.filingEntitlement"⟩, kind := .right } =>
              { explanation := "提出申诉、控告或检举的权利。" }
    | PUNCT "，"
    | VERB .conj .all as abuseRule  -- AI 层级原文：动词短语｜但是不得捏造或者歪曲事实进行诬告陷害
      | CCONJ "但是", { explanation := "行权不排除本项禁令。", value := .term oversight.abuseBan }
      | AUX "不得" .aux =>
          model abuseBan : NKind := .prohibition =>
            { explanation := "禁止独立于有权提出批评或申诉，不能因证据不足自动推出违反。" }
      | VERB .adjunction .advcl  -- AI 层级原文：动词短语｜捏造或者歪曲事实
        | VERB .any as alterations condition  -- AI 层级原文：动词短语｜捏造或者歪曲
          | VERB "捏造" =>
              model fabricate : ObjectId := ⟨"cn.constitution.art41.fabricate"⟩ =>
                { explanation := "捏造事实，与歪曲是两个可独立满足的分支。" }
          | CCONJ "或者", { explanation := "捏造、歪曲任一行为即可满足该分支，仍须核同一事实上的诬告陷害。" }
          | VERB "歪曲" .conj =>
              model distort : ObjectId := ⟨"cn.constitution.art41.distort"⟩ =>
                { explanation := "歪曲事实，不等同于证据不足。" }
        | NOUN "事实" .obj =>
            model factsItem : ObjectId := ⟨"cn.constitution.art41.factsItem"⟩ =>
              { explanation := "捏造或歪曲的对象，须与本次诬告陷害相连。" }
      | VERB "进行" .aux, { explanation := "同一行为中以捏造或歪曲的事实进行诬告陷害。" }
      | VERB "诬告陷害" =>
          model maliciousAccusation := prohibitedDignityActs.falseAccusation =>
            { explanation := "承接第三十八条行为；本句另外写明使用捏造或歪曲的事实。" }
    | PUNCT "。"
  | S handlePetitions source 41 "2"
    -- AI 层级原文：句子｜对于公民的申诉、控告或者检举，有关国家机关必须查清事实，负责处理。
    | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜对于公民的申诉、控告或者检举
      | ADP "对于", { explanation := "查处义务的触发事项。" }
      | NOUN .obl  -- AI 层级原文：名词短语｜公民的申诉、控告或者检举
        | NOUN .adjunction .nmod condition applicant  -- AI 层级原文：名词短语·修饰｜公民的
          | NOUN "公民" =>
              use_term protectListedOwnership.citizenTerm =>
                model applicant := protectListedOwnership.citizen =>
                  { explanation := "沿用公民身份术语。" }
          | PART "的" .case, { explanation := "公民是提出者。" }
          , { description := "三种提交事项共同归属于同一公民。", adjunctDistribution := .distributive }
        | NOUN .any as petitions condition  -- AI 层级原文：名词短语｜申诉、控告或者检举
          | NOUN "申诉" =>
              use_term oversight.appealTerm as petitionAppeal =>
                { explanation := "所列提交方式之一，分别判断。" }
          | PUNCT "、"
          | NOUN "控告" .conj =>
              use_term oversight.accusationTerm as petitionAccusation =>
                { explanation := "所列提交方式之一，分别判断。" }
          | CCONJ "或者", { explanation := "三种事项任一项已提交即可，不要求三项齐备。" }
          | NOUN "检举" .conj =>
              use_term oversight.reportTerm as petitionReport =>
                { explanation := "所列提交方式之一，分别判断。" }
    | PUNCT "，"
    | NOUN .nsubj condition handlingOrgan  -- AI 层级原文：名词短语｜有关国家机关
      | ADJ "有关" .amod => model relevant := oversight.relevant => { explanation := "负责机关须与该次提交有法定关联。" }
      | NOUN "国家机关" => model handlingOrgan := oversight.criticizedOrgan => { explanation := "负责处理的机关。" }
    | VERB as frames  -- AI 层级原文：动词短语｜必须查清事实，负责处理
      | AUX "必须" .aux => model dutyModality : NKind := .duty => { explanation := "依法承担查清事实及负责处理两项义务。" }
      | VERB  -- AI 层级原文：动词短语｜查清事实，负责处理
        | VERB  -- AI 层级原文：动词短语｜查清事实
          | VERB "查清" =>
              model investigate : ObjectId := ⟨"cn.constitution.art41.investigate"⟩ =>
                { explanation := "查清相应事项的事实。" }
          | NOUN "事实" .obj =>
              model submittedFacts : ObjectId := ⟨"cn.constitution.art41.submittedFacts"⟩ =>
                { explanation := "调查的标的是提出事项所涉及事实。" }
        | PUNCT "，"
        | VERB .conj  -- AI 层级原文：动词短语｜负责处理
          | VERB "负责" =>
              model responsibility : ObjectId := ⟨"cn.constitution.art41.responsibility"⟩ =>
                { explanation := "由相关机关对处理负责。" }
          | VERB "处理" .xcomp =>
              model handle : ObjectId := ⟨"cn.constitution.art41.handle"⟩ =>
                { explanation := "此处读作同一机关负责去处理，本身不认定投诉成立。", controlledSubject := true }
      , { description := "同一机关对同一提交的事实查明与负责处理均负独立义务，分别核对履行。" }
    | PUNCT "。"
  | S prohibitRetaliation source 41 "2"  -- AI 层级原文：句子｜任何人不得压制和打击报复。
    | NOUN .nsubj condition person  -- AI 层级原文：名词短语｜任何人
      | DET "任何" .det =>
          model anyPerson : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "统摄本短语所列范围。" }
      | NOUN "人" =>
          model person : ObjectId := ⟨"cn.constitution.art41.person"⟩ =>
            { explanation := "禁止不只约束承担处理义务的机关。" }
    | VERB  -- AI 层级原文：动词短语｜不得压制和打击报复
      | AUX "不得" .aux => model ban : NKind := .prohibition => { explanation := "独立禁止压制或打击报复。" }
      | VERB .any as acts condition  -- AI 层级原文：动词短语｜压制和打击报复
        | VERB "压制" =>
            model suppress : ObjectId := ⟨"cn.constitution.art41.suppress"⟩ =>
              { explanation := "压制独立判断，不要求同时有报复。" }
        | CCONJ "和"
        | VERB "打击报复" .conj =>
            model retaliate : ObjectId := ⟨"cn.constitution.art41.retaliate"⟩ =>
              { explanation := "报复独立判断，不要求同时有压制。" }
      , { description := "压制或打击报复各自足以触发禁止；实际行为须在同一主体、事件和对象上核证。" }
    | PUNCT "。"
  | S seekCompensation source 41 "3"
    -- AI 层级原文：句子｜由于国家机关和国家工作人员侵犯公民权利而受到损失的人，有依照法律规定取得赔偿的权利。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜由于国家机关和国家工作人员侵犯公民权利而受到损失的人
      | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜由于国家机关和国家工作人员侵犯公民权利而受到损失的
        | ADP .adjunction .advmod  -- AI 层级原文：介词短语·修饰｜由于国家机关和国家工作人员侵犯公民权利
          | ADP "由于" => model causation : Clause.Linking := .cause => { explanation := "受损必须可归因于该侵权。", value := .term seekCompensation.infringement }
          | S .advcl  -- AI 层级原文：从句｜国家机关和国家工作人员侵犯公民权利
            | NOUN .nsubj as liableActors  -- AI 层级原文：名词短语｜国家机关和国家工作人员
              | NOUN "国家机关" =>
                  model responsibleOrgan := oversight.criticizedOrgan =>
                    { explanation := "国家机关是这一短语所列的主体类别之一。" }
              | CCONJ "和"
              | NOUN "国家工作人员" .conj =>
                  model responsibleOfficial := oversight.criticizedOfficial =>
                    { explanation := "与国家机关并列，不等同于所有个人。" }
            | VERB "侵犯" =>
                model infringement : ObjectId := ⟨"cn.constitution.art41.infringement"⟩ =>
                  { explanation := "须核国家机关或国家工作人员侵犯公民权利。" }
            | NOUN .obj  -- AI 层级原文：名词短语｜公民权利
              | NOUN "公民" .nmod =>
                  use_term protectListedOwnership.citizenTerm =>
                    model protectedCitizen := protectListedOwnership.citizen =>
                      { explanation := "沿用公民身份术语。" }
              | NOUN "权利" =>
                  model protectedRight : ObjectId := ⟨"cn.constitution.art41.protectedRight"⟩ =>
                    { explanation := "与受侵害事实对应的公民权利。" }
        | CCONJ "而", { explanation := "损失与该侵害之间有因果关联。" }
        | VERB "受到" as suffered, { explanation := "损失由请求人承受。", value := .term seekCompensation.sufferer }
        | NOUN "损失" .obj =>
            model loss : ObjectId := ⟨"cn.constitution.art41.loss"⟩ =>
              { explanation := "所主张损失必须由该侵害造成。" }
        | PART "的", { explanation := "限定请求人。", value := .term seekCompensation.sufferer }
      | NOUN "人" =>
          model sufferer : ObjectId := ⟨"cn.constitution.art41.sufferer"⟩ =>
            { explanation := "请求权主体是因此受到损失的人，不另加国籍条件。" }
    | PUNCT "，"
    | VERB  -- AI 层级原文：动词短语｜有依照法律规定取得赔偿的权利
      | VERB "有" => model compensationAscription : NormativeAscription := .ascribes => { explanation := "依法律规定取得赔偿的权利。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜依照法律规定取得赔偿的权利
        | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜依照法律规定取得赔偿的
          | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜依照法律规定
            | ADP "依照" => model legalBasis : NormativeBasis := .sourceRequired => { explanation := "赔偿须依照法律规定。" }
            | NOUN .obl  -- AI 层级原文：名词短语｜法律规定
              | NOUN "法律" .nmod =>
                  use_term constitutionalSupremacy.nationalLawTerm as law =>
                    { explanation := "适用法律另核。" }
              | VERB "规定" =>
                  model rule : ObjectId := ⟨"cn.constitution.art41.rule"⟩ =>
                    { explanation := "核对赔偿适用的法律规定。" }
          | VERB "取得" =>
              model receive : ObjectId := ⟨"cn.constitution.art41.receive"⟩ =>
                { explanation := "确认可依法取得，不直接计算金额。" }
          | NOUN "赔偿" .obj export_term compensationTerm =>
              model compensation : ObjectId := ⟨"cn.constitution.art41.compensation"⟩ =>
                { explanation := "侵权所致损失的赔偿，不同于第十三条征收征用的补偿。" }
          | PART "的", { explanation := "取得赔偿是权利。", value := .term seekCompensation.entitlement }
        | NOUN "权利" =>
            model entitlement : CnLaw.LegalModel.NamedNormativePosition := { identity := ⟨"cn.constitution.art41.entitlement"⟩, kind := .right } =>
              { explanation := "返还或支付的具体请求另依法律。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.CivicSupervision

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Semantics.ScopeEvidence
import CnLaw.Semantics.Constitution.History
import CnLaw.Semantics.Constitution.Tests.Sources.Geometry
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«027-PublicService»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«038-PersonalityDignity»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«041-CivicSupervision»
import CnLawNational.N.Constitution.S001.Part001

namespace SelectedScope41
open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Semantics.Constitution
open CivicSupervision

private def states : List FactStatus := [.established,.negated,.undetermined]

private def check41 (epoch : Edition) : Option Bool := do
  let db ← (History.registryFor [article41]).toOption
  let s ← (db.atEdition (article41.key `prohibitRetaliation) epoch).toOption
  let region ← (query s `prohibitRetaliation).toOption
  let endpoint ← (query s `prohibitRetaliation.ban).toOption
  guard (endpoint.cursor.modality == some .prohibition)
  let plan ← (interpret region).toOption
  guard (plan.inputs == [`prohibitRetaliation.person, `prohibitRetaliation.suppress, `prohibitRetaliation.retaliate])
  guard (states.all fun a => states.all fun b => states.all fun c =>
    plan.evaluate (fun key =>
      if key == `prohibitRetaliation.person then a else
      if key == `prohibitRetaliation.suppress then b else
      if key == `prohibitRetaliation.retaliate then c else
      .undetermined) == a.and (b.or c))

  let subject ← region.cursor.role .nsubj
  let det ← subject.role .det
  let quantifier ← det.binding
  guard (quantifier.meaning == some (.quantifier .universal))
  guard ((← subject.head).id == (← (query s `prohibitRetaliation.person).toOption).id)
  return true
#guard History.supportedEditions.all fun e => check41 e == some true
end SelectedScope41

open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.Tests

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution.CivicSupervision

/-- A query identifies a particular infringement and the loss alleged by one claimant. -/
private structure CompensationKey where
  infringement : ObjectId
  injuredCitizen : ObjectId
  claimant : ObjectId
  loss : ObjectId
  deriving DecidableEq

private def earlier := CnLawNational.N.Constitution.S001.i_95.rules
private def response := CnLawNational.N.Constitution.S001.i_96.rules
private def recovery := CnLawNational.N.Constitution.S001.i_97.rules
private def independentWritten : List String :=
  [String.intercalate "，" (earlier.map (·.quote))] ++ response.map (·.quote) ++ recovery.map (·.quote)
private def inputs41 := [GeneralPrinciple.article1,RuleOfLaw.article5,PrivateProperty.article13,PublicService.article27,PersonalityDignity.article38,article41]
private def id41 (n : String) : ObjectId := ⟨"cn.constitution.art41." ++ n⟩
private def state : ObjectId := ⟨"cn-prc"⟩
private def citizen : ObjectId := ⟨"cn.constitution.citizen"⟩
private def law : ObjectId := ⟨"cn.constitution.art5.nationalLaw"⟩
private def criticism := id41 "criticism"
private def suggestion : ObjectId := ⟨"cn.constitution.art27.suggestions"⟩
private def forms := [id41 "appeal",id41 "accusation",id41 "report"]
private def petitions := forms
private def criticizedOrgan := id41 "stateOrgan"
private def criticizedOfficial := id41 "stateOfficial"
private def reportedOrgan := criticizedOrgan
private def reportedOfficial := criticizedOfficial
private def receivingOrgan := criticizedOrgan
private def relevant := id41 "relevant"
private def unlawful := id41 "unlawful"
private def dereliction := id41 "dereliction"
private def conduct := id41 "conduct"
private def fabricate := id41 "fabricate"
private def distort := id41 "distort"
private def maliciousAccusation : ObjectId := ⟨"cn.constitution.art38.falseAccusation"⟩
private def factsItem := id41 "factsItem"
private def investigate := id41 "investigate"
private def submittedFacts := id41 "submittedFacts"
private def responsibility := id41 "responsibility"
private def handle := id41 "handle"
private def suppress := id41 "suppress"
private def retaliate := id41 "retaliate"
private def infringement := id41 "infringement"
private def protectedRight := id41 "protectedRight"
private def sufferer := id41 "sufferer"
private def loss := id41 "loss"
private def rule := id41 "rule"
private def receive := id41 "receive"
private def compensation := id41 "compensation"
private def sentences := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites inputs41 article41).getD []

#guard sentences.length == 24
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.map (·.source.quotation)).eraseDups == independentWritten
#guard independentWritten.all (fun q => (sentences.filter (·.source.quotation == q)).length == 6)
private structure ConditionRead41 where
  field : Lean.Name
  identity : ObjectId
  qualifications : List ObjectId := []
private def rightsSource41 (filing : Bool) (edition : Edition) : Option (List ObjectId × ObjectId × List ConditionRead41 × CompiledCondition Facts) := do
  let db ← (History.registryFor inputs41).toOption
  let s ← (db.atEdition (article41.key `oversight) edition).toOption
  let root ← (query s `oversight).toOption
  let branch ← (query s (if filing then `oversight.filingRule else `oversight.criticismRule)).toOption
  let [position] ← root.cursor.ascriptionsAt branch.cursor | none
  let right := position.nominal
  let [relative] := position.modifiers | none
  let [predicate] ← relative.relativePredications.toOption | none
  let target ← predicate.object
  let members ← target.nominalSelections.toOption
  let ids ← members.mapM (fun member => member.head.objectId.toOption)
  let rightId ← right.objectId.toOption
  let (plan,locations) ← branch.conditionInputs.toOption
  let holder ← root.cursor.role .nsubj
  let (holderHead,holderQuals) ← holder.qualifiedConditionObject.toOption
  guard (holderHead.identity == citizen && holderQuals.any (·.member.identity == state) && position.kind == .right)
  let rows ← locations.mapM fun input => do
    let id ← input.binding.actionIdentity.toOption
    if input.name == `oversight.receivingOrgan then do
      guard (input.owner.node.row.grammar.dependency == some .obl && predicate.obliques.any (fun actual => actual.node.start ≤ input.owner.id && input.owner.id ≤ actual.id))
      let (_,qualifications) ← input.owner.qualifiedConditionObject.toOption
      return ⟨input.name,id,qualifications.map (·.member.identity)⟩
    else if [`oversight.unlawful,`oversight.dereliction].contains input.name then do
      let actual ← (query s `oversight.conduct).toOption
      let host ← actual.cursor.parent?
      let (head,qualifiers) ← host.nominalStructure.toOption
      guard (head.id == actual.id && qualifiers.any (fun q => q.node.row.grammar.dependency == some .acl && q.node.start ≤ input.owner.id && input.owner.id ≤ q.id))
      return ⟨input.name,id,[← actual.cursor.objectId.toOption]⟩
    else return ⟨input.name,id,[]⟩
  return (ids,rightId,⟨`oversight.holder,holderHead.identity,holderQuals.map (·.member.identity)⟩ :: rows,plan)
private def rightMembers41 (filing : Bool) (scope : FactStatus)
    (facts : ConditionRead41 → FactStatus) : Option (FactStatus × List ObjectId) := do
  let (ids,_,reads,plan) ← rightsSource41 filing .enacted1982
  let holder :: localFacts := reads | none
  return (scope.and ((facts holder).and (plan.evaluate fun name => ((localFacts.find? (·.field == name)).map facts).getD .undetermined)),ids)
private def positionalCriticism41 (scope citizenship : FactStatus) (observe : ObjectId → FactStatus) :=
  (rightMembers41 false scope (fun source => if source.field == `oversight.holder then citizenship else observe source.identity)).map Prod.fst
private def positionalFiling41 (scope citizenship : FactStatus) (observe : ObjectId → FactStatus)
    (receiver : FactStatus) (allegation : ObjectId → FactStatus) :=
  (rightMembers41 true scope (fun source =>
    if source.field == `oversight.holder then citizenship
    else if source.field == `oversight.receivingOrgan then receiver
    else if [`oversight.unlawful,`oversight.dereliction].contains source.field then allegation source.identity
    else observe source.identity)).map Prod.fst

#guard History.supportedEditions.all fun e =>
  ScopeEvidence.modalities article41 e
    [(`oversight,[`criticismEntitlement,`abuseBan]),(`handlePetitions,[`dutyModality]),
     (`prohibitRetaliation,[`ban]),(`seekCompensation,[`entitlement])] ==
    some ((earlier ++ response ++ recovery).map (·.kind))
#guard History.supportedEditions.all fun edition =>
  (rightsSource41 false edition).any (fun (members,right,_,_) => members == [criticism,suggestion] && right == id41 "criticismEntitlement") &&
  (rightsSource41 true edition).any (fun (members,right,_,_) => members == forms && right == id41 "filingEntitlement")

private def one (id : ObjectId) (status : FactStatus := .established) : ObjectId → FactStatus :=
  fun k => if k == id then status else .negated
#guard positionalCriticism41 .established .established (one (criticizedOfficial)) == some .established
#guard positionalCriticism41 .established .undetermined (one (criticizedOrgan)) == some .undetermined
#guard positionalFiling41 .established .established (one (reportedOrgan)) .established (one (dereliction)) == some .established
#guard positionalFiling41 .established .established (one (reportedOrgan)) .negated (one (dereliction)) == some .negated
#guard positionalFiling41 .established .established (one (reportedOrgan)) .established (fun _ => .undetermined) == some .undetermined
#guard positionalFiling41 .established .established (one (reportedOrgan)) .established (fun _ => .negated) == some .negated

private def abuseStatus41 (scope holder : FactStatus) (observe : ObjectId → FactStatus) : FactStatus := (show Option FactStatus from do
  let db ← (History.registryFor inputs41).toOption
  let s ← (db.atEdition (article41.key `oversight) .amended2018).toOption
  let branch ← (query s `oversight.abuseRule).toOption
  let plan ← (interpret branch).toOption
  let values ← plan.inputs.mapM fun name => do let h ← (query s name).toOption; return (name,observe (← h.cursor.actionIdentity.toOption))
  return scope.and (holder.and (plan.evaluate (fun name => (values.lookup name).getD .undetermined)))).getD .undetermined
#guard abuseStatus41 .established .established (one fabricate) == .negated
#guard abuseStatus41 .established .established (one maliciousAccusation) == .negated
#guard abuseStatus41 .established .established (fun k => if k == distort || k == maliciousAccusation then .established else .negated) == .established
#guard abuseStatus41 .established .established (fun k => if k == maliciousAccusation then .established else .undetermined) == .undetermined
private def handlingStatus41 (scope applicant organ : FactStatus) (submitted : ObjectId → FactStatus) :=
  ScopeEvidence.assess article41 `handlePetitions `handlePetitions scope (fun name id =>
    if name == `handlePetitions.handlingOrgan then organ else if name == `handlePetitions.applicant then applicant else submitted id) (inputs41.filter fun a => a.name != article41.name)
#guard (rightMembers41 true .established (fun _ => .established)).any (fun answer => answer.2 == forms)
#guard forms.length == 3
#guard forms.all (fun form => handlingStatus41 .established .established .established (one form) == .ok .established &&
  handlingStatus41 .established .established .undetermined (one form) == .ok .undetermined)
#guard handlingStatus41 .established .established .established (one criticism) == .ok .negated

-- The shared person qualification and local alternative actions are read
-- with the same source-aware condition compiler that generated the rule.
private def retaliationStatus41 (scope : FactStatus) (person action : ObjectId → FactStatus) :=
  ScopeEvidence.assess article41 `prohibitRetaliation `prohibitRetaliation scope
    (fun name id => if name == `prohibitRetaliation.person then person id else action id)

#guard retaliationStatus41 .established (fun _ => .established) (one (suppress)) == .ok .established
#guard retaliationStatus41 .established (fun _ => .established) (one (retaliate)) == .ok .established
#guard retaliationStatus41 .established (fun _ => .established) (one (retaliate) .undetermined) == .ok .undetermined

#guard
  let values := [FactStatus.established,.negated,.undetermined]
  values.all fun actor => values.all fun suppressed => values.all fun retaliated =>
      retaliationStatus41 .established (one (id41 "person") actor)
        (fun key => if key == (suppress) then suppressed
          else if key == (retaliate) then retaliated else .negated) ==
        .ok (actor.and (suppressed.or retaliated))


private def key : CompensationKey := ⟨⟨"infringement"⟩, ⟨"citizen"⟩, ⟨"claimant"⟩, ⟨"loss"⟩⟩
private structure CompensationObservationCase where
  actor : ObjectId
  claim : CompensationKey
  deriving DecidableEq
private structure CompensationDemands41 where
  claimant : FactKey CompensationObservationCase
  actor : List (FactKey CompensationObservationCase)
  infringement : FactKey CompensationObservationCase
  damage : FactKey CompensationObservationCase
  causation : FactKey CompensationObservationCase
  basis : FactKey CompensationObservationCase
private def compensationDemands41 (k : CompensationKey) (responsible : ObjectId := ⟨"case.responsible-actor"⟩) : Option CompensationDemands41 := do
  let db ← (History.registryFor inputs41).toOption
  let s ← (db.atEdition (article41.key `seekCompensation) .amended2018).toOption
  let root ← (query s `seekCompensation).toOption
  let holder ← root.cursor.role .nsubj
  let occurrenceCase : CompensationObservationCase := ⟨responsible,k⟩
  let causality ← (holder.causalQualificationDemand occurrenceCase).toOption
  let .causalLink actual := causality.role | none
  let actors := actual.supportingSubjects
  let beneficiary := actual.focalHolder
  let right := actual.supportingObject
  let qualifications := actual.supportingQualifications
  let op := actual.supporting
  let lossOccurrence := actual.focalObject
  let rec ← (query s `seekCompensation.receive).toOption
  let entitlement ← root.cursor.ascriptions
  let [position] := entitlement | none
  let act ← (root.cursor.ascribedAction rec.cursor).toOption
  let [basis] := act.modifiers | none
  let (legal,legalNominal) ← basis.adposition .obl
  guard (legal.binding.bind (·.meaning) == some (.legalBasis .sourceRequired) && position.kind == .right)
  let (prescription,sourceEdges) ← legalNominal.qualifiedConditionObject.toOption
  let [lawEdge] := sourceEdges | none
  let compensationTarget ← act.object
  let compensationId ← compensationTarget.objectId.toOption
  guard (beneficiary.identity == sufferer && op.identity == some infringement && right.identity == protectedRight && qualifications.any (·.member.identity == citizen) &&
    lossOccurrence.identity == loss && prescription.identity == rule && lawEdge.member.identity == law && compensationId == compensation)
  let site := s.record.site
  let actorKeys := actors.map fun (actor,q) => (⟨site,actor.occurrence,occurrenceCase,.qualifiedMembership responsible actor q⟩ : FactKey CompensationObservationCase)
  return ⟨⟨site,beneficiary.occurrence,occurrenceCase,.qualifiedMembership k.claimant beneficiary []⟩,actorKeys,
    ⟨site,op.occurrence,occurrenceCase,.qualifiedCondition k.injuredCitizen op right qualifications⟩,
    ⟨site,lossOccurrence.occurrence,occurrenceCase,.association k.claimant sufferer loss⟩,
    causality,
    ⟨site,basis.id,occurrenceCase,.applicability law none receive k.claimant compensation⟩⟩
private def CompensationDemands41.evaluate (d : CompensationDemands41) (facts : Observations CompensationObservationCase) : FactStatus :=
  FactStatus.all [d.claimant.read facts,FactStatus.any (d.actor.map (·.read facts)),d.infringement.read facts,d.damage.read facts,d.causation.read facts,d.basis.read facts]
private def claim (k : CompensationKey) (why : FactStatus := .established) (basis : FactStatus := .established) : FactStatus := (show Option FactStatus from do
  let wanted ← compensationDemands41 k
  let original ← compensationDemands41 key
  let actorFacts := original.actor.map fun k => (k,match k.role with | .qualifiedMembership _ category _ => one criticizedOfficial .established category.identity | _ => .undetermined)
  return wanted.evaluate ([(original.claimant,.established),(original.infringement,.established),(original.damage,.established),(original.causation,why),(original.basis,basis)] ++ actorFacts)).getD .undetermined
#guard claim key == .established
#guard claim key .negated == .negated
#guard claim key .undetermined == .undetermined
#guard claim key .established .undetermined == .undetermined
#guard claim { key with infringement := ⟨"different-infringement"⟩ } == .undetermined
#guard claim { key with injuredCitizen := ⟨"different-citizen"⟩ } == .undetermined
#guard claim { key with claimant := ⟨"different-claimant"⟩ } == .undetermined
#guard claim { key with loss := ⟨"different-loss"⟩ } == .undetermined
private def otherCase : CompensationKey := {key with loss := ⟨"other-loss"⟩}
private def sameCase (witness : CompensationKey) (status : FactStatus := .established)
    (observed : CompensationKey) : FactStatus :=
  if observed == witness then status else .undetermined
private def splitClaim (actorCase infringementCase damageCase causeCase basisCase : CompensationKey) : FactStatus := (show Option FactStatus from do
  let wanted ← compensationDemands41 key
  let a ← compensationDemands41 actorCase
  let i ← compensationDemands41 infringementCase
  let d ← compensationDemands41 damageCase
  let c ← compensationDemands41 causeCase
  let b ← compensationDemands41 basisCase
  return wanted.evaluate ([(wanted.claimant,.established),(i.infringement,.established),(d.damage,.established),(c.causation,.established),(b.basis,.established)] ++
    a.actor.map (fun k => (k,match k.role with | .qualifiedMembership _ category _ => one criticizedOfficial .established category.identity | _ => .undetermined)))).getD .undetermined

#guard splitClaim key key key key key == .established
#guard splitClaim otherCase key key key key == .undetermined
#guard splitClaim key otherCase key key key == .undetermined
#guard splitClaim key key otherCase key key == .undetermined
#guard splitClaim key key key otherCase key == .undetermined
#guard splitClaim key key key key otherCase == .undetermined

#guard (show Option Bool from do
  let db ← (History.registryFor inputs41).toOption
  let a ← (db.atEdition (article41.key `seekCompensation) .enacted1982).toOption
  let b ← (db.atEdition (article41.key `handlePetitions) .enacted1982).toOption
  let t ← (a.term `seekCompensation.compensationTerm).toOption
  let h ← (query b `handlePetitions.petitionAppeal).toOption
  let [name] := h.node.row.grammar.references.filterMap (fun link => match link with | .exported n => some n | _ => none) | none
  let ref ← (h.cursor.resolve name).toOption
  return t.spelling == "赔偿" && ref.origin.spelling == "申诉" && h.node.row.exports.isEmpty).getD false
#print axioms CompensationDemands41.evaluate

#guard (sentences.filter (·.source.provision.paragraph == "1")).length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 12
#guard (sentences.filter (·.source.provision.paragraph == "3")).length == 6


#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites inputs41 article41 (fun site index =>
  if site.source.provision.paragraph == "1" then (CnLaw.Semantics.Constitution.Tests.Sources.Geometry.ofIndex index).any fun geo =>
    geo.positions.any fun critique =>
      (geo.text critique).endsWith "有提出批评和建议的权利" &&
      geo.positions.any (fun petition =>
        (geo.text petition).endsWith "有向有关国家机关提出申诉、控告或者检举的权利" &&
        petition.parent == critique.parent) &&
      geo.positions.any (fun limitation =>
        (geo.text limitation).startsWith "但是不得" && limitation.parent == critique.parent)
  else true)).isSome
#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites inputs41 article41 (fun site index =>
  if site.source.provision.paragraph == "3" then (CnLaw.Semantics.Constitution.Tests.Sources.Geometry.ofIndex index).any fun geo =>
    geo.positions.any fun claimant =>
      (geo.text claimant).endsWith "受到损失的人" &&
      geo.positions.any (fun cause =>
        (geo.text cause).startsWith "由于" && (geo.text cause).endsWith "受到损失的")
  else true)).isSome

open CnLaw.Semantics.Constitution
#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites inputs41 article41 (fun site index =>
  (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.childSpellings index).any fun groups =>
    let source := site.source.provision
    match source.paragraph with
    | "1" => groups.contains ["任何", "国家机关和国家工作人员"] &&
        groups.contains ["任何国家机关和国家工作人员", "的"] &&
        groups.contains ["任何国家机关和国家工作人员的", "违法失职行为"] &&
        groups.contains ["捏造或者歪曲", "事实"] && groups.contains ["批评", "和", "建议"] &&
        groups.contains ["申诉", "、", "控告", "或者", "检举"]
    | "2" => if site.source.quotation.startsWith "对于" then
        groups.contains ["公民的", "申诉、控告或者检举"] &&
        groups.contains ["必须", "查清事实，负责处理"] && groups.contains ["查清事实", "，", "负责处理"]
      else groups.contains ["压制", "和", "打击报复"]
    | "3" => groups.contains ["由于", "国家机关和国家工作人员侵犯公民权利"] &&
        groups.contains ["国家机关和国家工作人员", "侵犯", "公民权利"] &&
        groups.contains ["依照法律规定取得赔偿的", "权利"]
    | _ => false
)).isSome

private def author41 : ObjectId := ⟨"author"⟩
private def official41 : ObjectId := ⟨"official"⟩
private def organ41 : ObjectId := ⟨"organ"⟩
private def case41 : ObjectId := ⟨"case"⟩
private def factA : ObjectId := ⟨"A"⟩
private def factB : ObjectId := ⟨"B"⟩
private def states41 : List FactStatus := [.established, .negated, .undetermined]
private def classify41 (who kind : ObjectId) : FactStatus :=
  if (who == author41 && kind == (citizen)) ||
     (who == official41 && (kind == (criticizedOfficial) || kind == (id41 "person"))) ||
     (who == organ41 && kind == (criticizedOrgan)) then .established else .undetermined
private def related41 (organ event kind : ObjectId) : FactStatus :=
  if organ == organ41 && event == case41 && kind == (relevant) then .established else .undetermined
private def opinionCase41 (person target : ObjectId) (scope : FactStatus)
    (citizenship : ObjectId → ObjectId → ObjectId → FactStatus)
    (classify : ObjectId → ObjectId → FactStatus) : Option (List (ObjectId × FactStatus)) := do
  let result ← rightMembers41 false scope (fun source =>
    if source.field == `oversight.holder then (source.qualifications.head?.map (fun country => citizenship person country source.identity)).getD .undetermined
    else classify target source.identity)
  return result.2.map (·,result.1)
private def filingCase41 (person respondent matter receiver : ObjectId) (scope : FactStatus)
    (classify : ObjectId → ObjectId → FactStatus) (related : ObjectId → ObjectId → ObjectId → FactStatus)
    (alleged : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) : Option (List (ObjectId × FactStatus)) := do
  let result ← rightMembers41 true scope (fun source =>
    if source.field == `oversight.holder then classify person source.identity
    else if [`oversight.reportedOrgan,`oversight.reportedOfficial].contains source.field then classify respondent source.identity
    else if source.field == `oversight.receivingOrgan then (classify receiver source.identity).and ((source.qualifications.head?.map (related receiver matter)).getD .undetermined)
    else (source.qualifications.head?.map (fun actual => alleged respondent matter actual source.identity)).getD .undetermined)
  return result.2.map (·,result.1)

#guard opinionCase41 author41 official41 .established
    (fun who state kind => if state == (state)
      then classify41 who kind else .undetermined) classify41 ==
    some [(criticism, .established), (suggestion, .established)]
#guard (forms) == [(id41 "appeal"), (id41 "accusation"), (id41 "report")] &&
  (show Option Bool from do
    let db ← (History.registryFor inputs41).toOption
    let selected ← (db.atEdition (article41.key `handlePetitions) .amended2018).toOption
    let group ← (query selected `handlePetitions.petitions).toOption
    let members ← group.cursor.nominalSelections.toOption
    let ids ← members.mapM (fun m => m.head.objectId.toOption)
    return ids == forms).getD false
#guard [unlawful, dereliction].all fun ground =>
  let run := fun (target receiver : ObjectId) =>
    filingCase41 author41 target case41 receiver .established classify41 related41 fun who event object kind =>
      if who == official41 && event == case41 && object == conduct then one ground .established kind
      else .undetermined
  run official41 organ41 == some (forms.map (fun form => (form, .established))) &&
  run organ41 organ41 == some (forms.map (fun form => (form, .undetermined))) &&
  run official41 official41 == some (forms.map (fun form => (form, .undetermined)))

-- Equal legal identity does not collapse the source role of a complaint's
-- receiver with the respondent class. Wrong source linkage with identical
-- printed text must not validate the generated applicability model.
#guard (show Option Bool from do
  let db ← (History.registryFor inputs41).toOption
  let s ← (db.atEdition (article41.key `oversight) .enacted1982).toOption
  let h ← (query s `oversight.receivingOrgan).toOption
  let group ← h.cursor.parent?
  let changed := s.record.tree.rows.zipIdx.map (fun (row,i) => if i == group.id then {row with grammar := {row.grammar with dependency := some .obj}} else row)
  let cert ← certify changed
  return cert.index.text == s.record.tree.index.text && !validate s s.record.site changed).getD false

private def abuse41 (person incident fact : ObjectId) (other : FactStatus) :=
  abuseStatus41 .established (classify41 person citizen) (fun action =>
    if person != author41 || incident != case41 then .undetermined
    else if action == maliciousAccusation then (if fact == factB then .established else other)
    else if action == fabricate && fact == factA then .established else .negated)
#guard abuse41 author41 case41 factA .negated == .negated &&
  abuse41 author41 case41 factB .negated == .negated &&
  abuse41 author41 factB factA .established == .undetermined &&
  abuse41 official41 case41 factA .established == .undetermined &&
  states41.all fun status => abuse41 author41 case41 factA status == status

private def handlingGeometry41 : Option (List (ObjectId × ObjectId)) := do
  let db ← (History.registryFor inputs41).toOption
  let s ← (db.atEdition (article41.key `handlePetitions) .amended2018).toOption
  let first ← (query s `handlePetitions.investigate).toOption
  let second ← (query s `handlePetitions.responsibility).toOption
  let handling ← (query s `handlePetitions.handle).toOption
  let p ← first.cursor.predicateContentFor none |>.toOption
  let q ← second.cursor.predicateContentFor none |>.toOption
  let someSubject ← p.subject
  let otherSubject ← q.subject
  let target ← p.object
  let control ← q.directControl.toOption
  guard (p.modal.any (·.modality == some .duty) && q.modal.map (·.id) == p.modal.map (·.id) && someSubject.id == otherSubject.id &&
    control.subject.id == someSubject.id && control.action.id == handling.id && control.governor.id == second.id && control.modal.map (·.id) == p.modal.map (·.id))
  let evidence ← (control.performanceDemand (someSubject.id,handling.id)).toOption
  let .controlledPerformance actual := evidence.role | none
  guard (actual.action.occurrence == handling.id && actual.governor.occurrence == second.id)
  return [(← first.cursor.actionIdentity.toOption,← target.objectId.toOption),(← handling.cursor.actionIdentity.toOption,← second.cursor.actionIdentity.toOption)]
#guard handlingGeometry41 == some [(investigate,submittedFacts),(handle,responsibility)]
private def dutiesReport41 (who event organ : ObjectId) (scope : FactStatus)
    (classify : ObjectId → ObjectId → FactStatus)
    (related : ObjectId → ObjectId → ObjectId → FactStatus)
    (submitted : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
    (performed : ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) : Option (List (ObjectId × FactStatus × FactStatus)) := do
  let geometry ← handlingGeometry41
  let due ← (handlingStatus41 scope (classify who citizen) ((classify organ criticizedOrgan).and (related organ event relevant)) (submitted who event organ)).toOption
  return geometry.map fun (action,basis) => (action,due,performed organ event who action basis)

#guard states41.all fun investigated => states41.all fun handled =>
  let run := fun record =>
    dutiesReport41 author41 case41 organ41 .established classify41 related41
      (fun _ _ _ _ => .established)
      (fun actor event who act basis =>
        if (actor, event, who) != (organ41, record, author41) then .undetermined
        else if (act, basis) == (investigate, submittedFacts) then investigated
        else if (act, basis) == (handle, responsibility) then handled
        else .undetermined)
  run case41 == some [(investigate, .established, investigated), (handle, .established, handled)] &&
  run factB == some [(investigate, .established, .undetermined), (handle, .established, .undetermined)]

#guard petitions.all fun form =>
  let run := fun (record : ObjectId) =>
    dutiesReport41 author41 case41 organ41 .established classify41 related41
      (fun person event recipient kind =>
        if person == author41 && event == record && recipient == organ41 then one form .established kind
        else .undetermined)
      (fun actor event who action object =>
        if actor != organ41 || event != case41 || who != author41 then .undetermined
        else if action == investigate && object == submittedFacts then .established
        else if action == handle && object == responsibility then .negated else .undetermined)
  run case41 == some [(investigate, .established, .established), (handle, .established, .negated)] &&
  run factB == some [(investigate, .undetermined, .established), (handle, .undetermined, .negated)]
#guard [suppress, retaliate].all fun action =>
  let observe := fun who event target kind =>
    if who == official41 && event == case41 && target == author41 then
      one action .established kind else .undetermined
  let run := fun actor event target => retaliationStatus41 .established (classify41 actor)
    (observe actor event target)
  run official41 case41 author41 == .ok .established &&
    run official41 case41 organ41 == .ok .undetermined &&
    run official41 factB author41 == .ok .undetermined

private def compensation41 (who incident injured claimant harm : ObjectId) (cause : FactStatus) := (show Option FactStatus from do
  let wanted : CompensationKey := ⟨incident,injured,claimant,harm⟩
  let actual : CompensationKey := ⟨case41,author41,key.claimant,factA⟩
  let d ← compensationDemands41 wanted who
  let recorded ← compensationDemands41 actual official41
  let people := recorded.actor.map fun k => (k,match k.role with | .qualifiedMembership _ category _ => classify41 who category.identity | _ => .undetermined)
  let actorFacts := if who == official41 then people else []
  return d.evaluate ([(recorded.claimant,.established),(recorded.infringement,.established),(recorded.damage,.established),(recorded.causation,cause),(recorded.basis,.established)] ++ actorFacts)).getD .undetermined
private def received41 (incident claimant harm : ObjectId) (status : FactStatus) := (show Option FactStatus from do
  let requested : CompensationKey := ⟨incident,author41,claimant,harm⟩
  let recorded : CompensationKey := ⟨case41,author41,key.claimant,factA⟩
  let db ← (History.registryFor inputs41).toOption
  let s ← (db.atEdition (article41.key `seekCompensation) .amended2018).toOption
  let h ← (query s `seekCompensation.receive).toOption
  let obj ← (query s `seekCompensation.compensation).toOption
  let actual : FactKey CompensationKey := ⟨s.record.site,h.id,recorded,.relation key.claimant receive (← obj.cursor.objectId.toOption)⟩
  let wanted : FactKey CompensationKey := ⟨s.record.site,h.id,requested,.relation claimant receive compensation⟩
  return wanted.read [(actual,status)]).getD .undetermined
#guard states41.all fun status =>
  compensation41 official41 case41 author41 key.claimant factA status == status &&
  received41 case41 key.claimant factA status == status
#guard [(organ41, case41, author41, key.claimant, factA), (official41, factB, author41, key.claimant, factA),
  (official41, case41, key.claimant, author41, factA), (official41, case41, author41, key.claimant, factB)].all
  fun (who, e, injured, claimant, harm) => compensation41 who e injured claimant harm .established == .undetermined

-- Exactly the second paragraph binds the actual filing which conditions both duties.
-- Misconduct alleged in paragraph one is not a case prerequisite here.
#guard [Edition.enacted1982,.amended2004,.amended2018].all fun edition => (show Option Bool from do
  let db ← (History.registryFor inputs41).toOption
  let s ← (db.atEdition (article41.key `handlePetitions) edition).toOption
  let root ← (query s `handlePetitions).toOption
  let p ← (interpret root).toOption
  let prior ← (db.atEdition (article41.key `oversight) edition).toOption
  let different := if edition == .enacted1982 then Edition.amended2018 else .enacted1982
  let other ← (db.atEdition (article41.key `handlePetitions) different).toOption
  return s.record.site.source.provision.paragraph == "2" &&
    p.evaluate (fun name => if name == `handlePetitions.handlingOrgan || name == `handlePetitions.applicant || name == `handlePetitions.petitionAppeal then .established else .undetermined) == .established &&
    !validate s prior.record.site s.record.tree.rows && s.record.site.source.quotation == other.record.site.source.quotation && !validate s other.record.site s.record.tree.rows).getD false
CNLAW-END-TESTS -/
