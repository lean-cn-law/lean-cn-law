import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«027-PublicService»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«038-PersonalityDignity»

/-!
# 宪法第二章：批评建议、申诉控告检举、处理与赔偿

批评建议不以证明违法为前提。申诉等指向所述违法失职行为，不要求
提交前取得实体裁判。捏造或歪曲事实进行诬告陷害是另行判断的禁止。
赔偿依赖侵权、损失和因果关系，不从投诉或机关处理义务直接推出。
-/
namespace CnLaw.Semantics.Constitution.CivicSupervision

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.PrivateProperty (protectListedOwnership)
open CnLaw.Semantics.Constitution.PersonalityDignity
open CnLaw.Semantics.Constitution.PublicService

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
    | VERB model criticismRule  -- AI 层级原文：动词短语｜对于任何国家机关和国家工作人员，有提出批评和建议的权利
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
    | VERB model filingRule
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
    | VERB  -- AI 层级原文：动词短语｜但是不得捏造或者歪曲事实进行诬告陷害
      | CCONJ "但是", { explanation := "行权不排除本项禁令。", value := .term oversight.abuseBan }
      | AUX "不得" =>
          model abuseBan : NKind := .prohibition =>
            { explanation := "禁止独立于有权提出批评或申诉，不能因证据不足自动推出违反。" }
      | VERB  -- AI 层级原文：动词短语｜捏造或者歪曲事实
        | VERB as alterations  -- AI 层级原文：动词短语｜捏造或者歪曲
          | VERB "捏造" =>
              model fabricate : ObjectId := ⟨"cn.constitution.art41.fabricate"⟩ =>
                { explanation := "捏造事实，与歪曲是两个可独立满足的分支。" }
          | CCONJ "或者" =>
              model eitherAlteration := FactStatus.any =>
                { explanation := "捏造、歪曲任一行为即可满足该分支，仍须核同一事实上的诬告陷害。" }
          | VERB "歪曲" =>
              model distort : ObjectId := ⟨"cn.constitution.art41.distort"⟩ =>
                { explanation := "歪曲事实，不等同于证据不足。" }
        | NOUN "事实" =>
            model factsItem : ObjectId := ⟨"cn.constitution.art41.factsItem"⟩ =>
              { explanation := "捏造或歪曲的对象，须与本次诬告陷害相连。" }
      | VERB "进行" =>
          model performsAbuse := FactStatus.and =>
            { explanation := "同一行为中以捏造或歪曲的事实进行诬告陷害。" }
      | VERB "诬告陷害" =>
          model maliciousAccusation := prohibitedDignityActs.falseAccusation =>
            { explanation := "承接第三十八条行为；本句另外写明使用捏造或歪曲的事实。" }
      , { formalization := fun node =>
          -- 底层输入限同一主体、同一事件、同一事实项，不能先逐行为跨项取或。
          model abuseRule :=
            (scopedRule oversight.abuseBan
              (fun (actor, observe) => FactStatus.and actor
                (oversight.performsAbuse (oversight.eitherAlteration (oversight.alterations.map observe)) (observe oversight.maliciousAccusation)))) =>
          model abuseAt :=
            (fun (person event item : ObjectId) (scope : FactStatus)
                (classify : ObjectId → ObjectId → FactStatus)
                (evidence : ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) =>
              abuseRule.activeStatus (scope, classify person holder, evidence person event item factsItem)) => node }
    | PUNCT "。"
  | S handlePetitions source 41 "2" model handlingRule := handlePetitions.dutyModality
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
                { explanation := "此处读作同一机关负责去处理，本身不认定投诉成立。" }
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
    | VERB model retaliationRule := prohibitRetaliation.ban  -- AI 层级原文：动词短语｜不得压制和打击报复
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
    | NOUN  -- AI 层级原文：名词短语｜由于国家机关和国家工作人员侵犯公民权利而受到损失的人
      | VERB .adjunction  -- AI 层级原文：动词短语·修饰｜由于国家机关和国家工作人员侵犯公民权利而受到损失的
        | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜由于国家机关和国家工作人员侵犯公民权利
          | ADP "由于", { explanation := "受损必须可归因于该侵权。", value := .term seekCompensation.infringement }
          | S  -- AI 层级原文：从句｜国家机关和国家工作人员侵犯公民权利
            | NOUN as liableActors  -- AI 层级原文：名词短语｜国家机关和国家工作人员
              | NOUN "国家机关" =>
                  model responsibleOrgan := oversight.criticizedOrgan =>
                    { explanation := "国家机关是这一短语所列的主体类别之一。" }
              | CCONJ "和"
              | NOUN "国家工作人员" =>
                  model responsibleOfficial := oversight.criticizedOfficial =>
                    { explanation := "与国家机关并列，不等同于所有个人。" }
            | VERB "侵犯" =>
                model infringement : ObjectId := ⟨"cn.constitution.art41.infringement"⟩ =>
                  { explanation := "须核国家机关或国家工作人员侵犯公民权利。" }
            | NOUN  -- AI 层级原文：名词短语｜公民权利
              | NOUN "公民" =>
                  use_term protectListedOwnership.citizenTerm =>
                    model protectedCitizen := protectListedOwnership.citizen =>
                      { explanation := "沿用公民身份术语。" }
              | NOUN "权利" =>
                  model protectedRight : ObjectId := ⟨"cn.constitution.art41.protectedRight"⟩ =>
                    { explanation := "与受侵害事实对应的公民权利。" }
        | CCONJ "而", { explanation := "损失与该侵害之间有因果关联。", value := .term seekCompensation.loss }
        | AUX "受到", { explanation := "损失由请求人承受。", value := .term seekCompensation.sufferer }
        | NOUN "损失" =>
            model loss : ObjectId := ⟨"cn.constitution.art41.loss"⟩ =>
              { explanation := "所主张损失必须由该侵害造成。" }
        | PART "的", { explanation := "限定请求人。", value := .term seekCompensation.sufferer }
      | NOUN "人" =>
          model sufferer : ObjectId := ⟨"cn.constitution.art41.sufferer"⟩ =>
            { explanation := "请求权主体是因此受到损失的人，不另加国籍条件。" }
    | PUNCT "，"
    | VERB  -- AI 层级原文：动词短语｜有依照法律规定取得赔偿的权利
      | VERB "有" => model compensationModality : NKind := .right => { explanation := "依法律规定取得赔偿的权利。" }
      | NOUN  -- AI 层级原文：名词短语｜依照法律规定取得赔偿的权利
        | VERB .adjunction  -- AI 层级原文：动词短语·修饰｜依照法律规定取得赔偿的
          | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜依照法律规定
            | ADP "依照", { explanation := "赔偿须依照法律规定。", value := .term seekCompensation.rule }
            | NOUN  -- AI 层级原文：名词短语｜法律规定
              | NOUN "法律" =>
                  use_term constitutionalSupremacy.nationalLawTerm as law =>
                    { explanation := "适用法律另核。" }
              | VERB "规定" =>
                  model rule : ObjectId := ⟨"cn.constitution.art41.rule"⟩ =>
                    { explanation := "核对赔偿适用的法律规定。" }
          | VERB "取得" =>
              model receive : ObjectId := ⟨"cn.constitution.art41.receive"⟩ =>
                { explanation := "确认可依法取得，不直接计算金额。" }
          | NOUN "赔偿" export_term compensationTerm =>
              model compensation : ObjectId := ⟨"cn.constitution.art41.compensation"⟩ =>
                { explanation := "侵权所致损失的赔偿，不同于第十三条征收征用的补偿。" }
          | PART "的", { explanation := "取得赔偿是权利。", value := .term seekCompensation.entitlement }
        | NOUN "权利" =>
            model entitlement : ObjectId := ⟨"cn.constitution.art41.entitlement"⟩ =>
              { explanation := "返还或支付的具体请求另依法律。" }
      , { formalization := fun node =>
          model compensationRule :=
            (scopedRule (seekCompensation.compensationModality, seekCompensation.compensation)
              (fun (observe, a, b, c, d) => FactStatus.and (FactStatus.any (seekCompensation.liableActors.map observe))
                (FactStatus.and a (FactStatus.and b (FactStatus.and c d))))) =>
          model compensationFor :=
            (fun {Key : Type} (key : Key) scope actor infringement damage caused legalBasis =>
              Observation.ruleAtCase compensationRule key
                (scope, actor, infringement, damage, caused, legalBasis)) =>
          model claimAt :=
            (fun (event actor injured claimant harm : ObjectId) (scope : FactStatus)
                (classify : ObjectId → ObjectId → FactStatus)
                (violated : ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
                (suffered : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
                (cause : ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
                (basis : ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) =>
              compensationFor event (fun _ => scope) (fun _ => classify actor)
                (fun e => (classify injured protectedCitizen).and
                  (violated e actor injured infringement protectedRight))
                (fun _ => suffered claimant harm sufferer loss)
                (fun e => cause e actor injured claimant harm)
                (fun e => basis e claimant harm law rule)) =>
          model receivedAt :=
            (fun (event claimant harm : ObjectId)
                (evidence : ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) =>
              evidence event claimant harm receive compensation) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.CivicSupervision

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Query.SourceQueries.PredicateCases
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«041-CivicSupervision»
import CnLawNational.N.Constitution.S001.Part001

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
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
private def sentences := article41.reviewProjection.get.sentences

#guard sentences.length == 24
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.map (·.source.quotation)).eraseDups == independentWritten
#guard independentWritten.all (fun q => (sentences.filter (·.source.quotation == q)).length == 6)
private def rightMembers41 (filing : Bool) (scope : FactStatus)
    (facts : SourceConditionEvidence) : Option (FactStatus × List ObjectId) := do
  let request : NormativeMemberCase SourceConditionEvidence :=
    ⟨scope,facts,.dependency .obj,fun _ _ _ => .established⟩
  let answer ← if filing then
      (oversight.filingRule.queryAt .enacted1982).bind (fun query => (query.evaluate request).toOption)
    else (oversight.criticismRule.queryAt .enacted1982).bind (fun query => (query.evaluate request).toOption)
  let (status, [(.right, [members])]) := answer | none
  let ids ← members.mapM (fun member => member.member.value)
  return (status, ids)

open oversight in
private def positionalCriticism41 (scope citizen : FactStatus) (observe : ObjectId → FactStatus) :=
  (rightMembers41 false scope (⟨fun source =>
    if source.binding.declaration == ``holder then citizen
    else if source.binding.declaration == ``criticizedOrgan || source.binding.declaration == ``criticizedOfficial
      then observe source.binding.value else .undetermined⟩ : SourceConditionEvidence)).map Prod.fst

open oversight in
private def positionalFiling41 (scope citizen : FactStatus) (observe : ObjectId → FactStatus)
    (receiver : FactStatus) (allegation : ObjectId → FactStatus) :=
  (rightMembers41 true scope (⟨fun source =>
    if source.binding.declaration == ``holder then citizen
    else if source.binding.declaration == ``reportedOrgan || source.binding.declaration == ``reportedOfficial
      then observe source.binding.value
    else if source.binding.declaration == ``receivingOrgan then receiver
    else if source.binding.declaration == ``unlawful || source.binding.declaration == ``dereliction
      then allegation source.binding.value else .undetermined⟩ : SourceConditionEvidence)).map Prod.fst

#guard (earlier ++ response ++ recovery).map (·.kind) ==
  [NKind.right, oversight.abuseRule.effect, handlePetitions.dutyModality,
    prohibitRetaliation.retaliationRule.effect, seekCompensation.compensationRule.effect.1]
#guard [CnLaw.Semantics.Constitution.Edition.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018].all fun edition =>
  (oversight.criticismRule.queryAt edition).any (fun query =>
    query.value.effect.positions.map (·.modality.value) == [.right] &&
    query.value.effect.positions.map (·.modality.referent) == [some (.object oversight.criticismEntitlement.identity)]) &&
  (oversight.filingRule.queryAt edition).any (fun query =>
    query.value.effect.positions.map (·.modality.value) == [.right] &&
    query.value.effect.positions.map (·.modality.referent) == [some (.object oversight.filingEntitlement.identity)])

private def one (id : ObjectId) (status : FactStatus := .established) : ObjectId → FactStatus :=
  fun k => if k == id then status else .negated
#guard positionalCriticism41 .established .established (one oversight.criticizedOfficial) == some .established
#guard positionalCriticism41 .established .undetermined (one oversight.criticizedOrgan) == some .undetermined
#guard positionalFiling41 .established .established (one oversight.reportedOrgan) .established (one oversight.dereliction) == some .established
#guard positionalFiling41 .established .established (one oversight.reportedOrgan) .negated (one oversight.dereliction) == some .negated
#guard positionalFiling41 .established .established (one oversight.reportedOrgan) .established (fun _ => .undetermined) == some .undetermined
#guard positionalFiling41 .established .established (one oversight.reportedOrgan) .established (fun _ => .negated) == some .negated

#guard oversight.abuseRule.activeStatus (.established, .established, one oversight.fabricate) == .negated
#guard oversight.abuseRule.activeStatus (.established, .established, one oversight.maliciousAccusation) == .negated
#guard oversight.abuseRule.activeStatus (.established, .established, fun k =>
  if k == oversight.distort || k == oversight.maliciousAccusation then .established else .negated) == .established
#guard oversight.abuseRule.activeStatus (.established, .established, fun k =>
  if k == oversight.maliciousAccusation then .established else .undetermined) == .undetermined

private def handlingStatus41 (scope applicant organ : FactStatus) (submitted : ObjectId → FactStatus) :=
  (handlePetitions.handlingRule.query.evaluate (RuleCase.mk scope
    (⟨fun condition =>
      if condition.role == .nsubj then organ
      else if condition.role == .nmod then applicant
      else submitted condition.binding.value⟩ : SourceConditionEvidence))).map ConditionalConclusion.status

#guard (rightMembers41 true .established (⟨fun _ => .established⟩ : SourceConditionEvidence)).any
  (fun answer => answer.2 == [oversight.appeal, oversight.accusation, oversight.report])
#guard oversight.forms.length == 3
#guard oversight.forms.all (fun form =>
  handlingStatus41 .established .established .established (one form) == .ok .established &&
  handlingStatus41 .established .established .undetermined (one form) == .ok .undetermined)
#guard handlingStatus41 .established .established .established (one oversight.criticism) == .ok .negated

-- The shared person qualification and local alternative actions are read
-- with the same source-aware condition compiler that generated the rule.
private def retaliationStatus41 (scope : FactStatus) (person action : ObjectId → FactStatus) :=
  (prohibitRetaliation.retaliationRule.query.evaluate
    ({ scope, subject := person, localFacts := action } :
      SubjectRuleCase (ObjectId → FactStatus))).map (·.status)

#guard retaliationStatus41 .established (fun _ => .established) (one prohibitRetaliation.suppress) == .ok .established
#guard retaliationStatus41 .established (fun _ => .established) (one prohibitRetaliation.retaliate) == .ok .established
#guard retaliationStatus41 .established (fun _ => .established) (one prohibitRetaliation.retaliate .undetermined) == .ok .undetermined

#guard
  let values := [FactStatus.established,.negated,.undetermined]
  values.all fun actor => values.all fun suppress => values.all fun retaliate =>
      retaliationStatus41 .established (one prohibitRetaliation.person actor)
        (fun key => if key == prohibitRetaliation.suppress then suppress
          else if key == prohibitRetaliation.retaliate then retaliate else .negated) ==
        .ok (actor.and (suppress.or retaliate))

#guard
  let q := prohibitRetaliation.retaliationRule.query
  (q.tree.ruleOccurrence ``prohibitRetaliation.retaliationRule).toOption.any fun (_,_,subject) =>
    subject.any fun (address,_) => (q.tree.subtreeAt address).any fun nominal =>
      (ClauseTree.nominalFrames nominal).any fun frames =>
        frames.length == 1 && frames.all fun frame =>
          frame.head == prohibitRetaliation.person &&
            (frame.quantifierAt? frame.headBinding.source).any (· == .universal)

private def key : CompensationKey := ⟨⟨"infringement"⟩, ⟨"citizen"⟩, ⟨"claimant"⟩, ⟨"loss"⟩⟩
private def claim (k : CompensationKey) (why : FactStatus := .established)
    (basis : FactStatus := .established) : FactStatus :=
  seekCompensation.compensationFor k (fun _ => .established)
    (fun _ kind => one seekCompensation.responsibleOfficial .established kind)
    (fun _ => .established) (fun _ => .established)
    (fun c => if c == key then why else .undetermined) (fun _ => basis)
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
private def splitClaim (actorCase infringementCase damageCase causeCase basisCase : CompensationKey) :=
  seekCompensation.compensationFor key (sameCase key)
    (fun observed kind => if kind == seekCompensation.responsibleOfficial
      then sameCase actorCase .established observed else .negated)
    (sameCase infringementCase) (sameCase damageCase) (sameCase causeCase) (sameCase basisCase)

#guard splitClaim key key key key key == .established
#guard splitClaim otherCase key key key key == .undetermined
#guard splitClaim key otherCase key key key == .undetermined
#guard splitClaim key key otherCase key key == .undetermined
#guard splitClaim key key key otherCase key == .undetermined
#guard splitClaim key key key key otherCase == .undetermined

#guard seekCompensation.termEntries.get.any (fun t => t.spelling == "赔偿" && t.declaresTerm)
#guard handlePetitions.termEntries.get.any (fun t => t.spelling == "申诉" && !t.declaresTerm)
#print axioms seekCompensation.compensationFor

#guard (sentences.filter (·.source.provision.paragraph == "1")).length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 12
#guard (sentences.filter (·.source.provision.paragraph == "3")).length == 6

private def spanText (row : SentenceProjection) (span : Nat × Nat) : String :=
  ((row.source.quotation.drop span.1).take (span.2 - span.1)).toString

#guard (sentences.filter (·.source.provision.paragraph == "1")).all fun row =>
  row.tree.constituentSpans.any fun critique =>
    (spanText row critique.span).endsWith "有提出批评和建议的权利" &&
    row.tree.constituentSpans.any (fun petition =>
      (spanText row petition.span).endsWith "有向有关国家机关提出申诉、控告或者检举的权利" &&
      petition.parent == critique.parent) &&
    row.tree.constituentSpans.any (fun limitation =>
      (spanText row limitation.span).startsWith "但是不得" && limitation.parent == critique.parent)
#guard (sentences.filter (·.source.provision.paragraph == "3")).all fun row =>
  row.tree.constituentSpans.any fun claimant =>
    (spanText row claimant.span).endsWith "受到损失的人" &&
    row.tree.constituentSpans.any (fun cause =>
      (spanText row cause.span).startsWith "由于" && (spanText row cause.span).endsWith "受到损失的")

open CnLaw.Semantics.Constitution
#guard sentences.all fun row =>
  let source := row.source.provision
  let groups := row.tree.subtrees.map fun n => n.children.map (String.join ∘ Tree.tokens)
  match source.paragraph with
  | "1" => groups.contains ["任何", "国家机关和国家工作人员"] &&
      groups.contains ["任何国家机关和国家工作人员", "的"] &&
      groups.contains ["任何国家机关和国家工作人员的", "违法失职行为"] &&
      groups.contains ["捏造或者歪曲", "事实"] && groups.contains ["批评", "和", "建议"] &&
      groups.contains ["申诉", "、", "控告", "或者", "检举"]
  | "2" => if row.source.quotation.startsWith "对于" then
      groups.contains ["公民的", "申诉、控告或者检举"] &&
      groups.contains ["必须", "查清事实，负责处理"] && groups.contains ["查清事实", "，", "负责处理"]
    else groups.contains ["压制", "和", "打击报复"]
  | "3" => groups.contains ["由于", "国家机关和国家工作人员侵犯公民权利"] &&
      groups.contains ["国家机关和国家工作人员", "侵犯", "公民权利"] &&
      groups.contains ["依照法律规定取得赔偿的", "权利"]
  | _ => false

private def author41 : ObjectId := ⟨"author"⟩
private def official41 : ObjectId := ⟨"official"⟩
private def organ41 : ObjectId := ⟨"organ"⟩
private def case41 : ObjectId := ⟨"case"⟩
private def factA : ObjectId := ⟨"A"⟩
private def factB : ObjectId := ⟨"B"⟩
private def states41 : List FactStatus := [.established, .negated, .undetermined]
private def classify41 (who kind : ObjectId) : FactStatus :=
  if (who == author41 && kind == oversight.holder) ||
     (who == official41 && (kind == oversight.criticizedOfficial || kind == prohibitRetaliation.person)) ||
     (who == organ41 && kind == oversight.criticizedOrgan) then .established else .undetermined
private def related41 (organ event kind : ObjectId) : FactStatus :=
  if organ == organ41 && event == case41 && kind == oversight.relevant then .established else .undetermined
open oversight in
private def opinionCase41 (person target : ObjectId) (scope : FactStatus)
    (citizen : ObjectId → ObjectId → ObjectId → FactStatus)
    (classify : ObjectId → ObjectId → FactStatus) : Option (List (ObjectId × FactStatus)) := do
  let result ← rightMembers41 false scope (⟨fun source =>
    if source.binding.declaration == ``holder then
      match source.content with
      | .nominal nominal => (nominal.modifierAt? .nmod).map (fun state => citizen person state.value nominal.head) |>.getD .undetermined
      | _ => .undetermined
    else if source.binding.declaration == ``criticizedOrgan || source.binding.declaration == ``criticizedOfficial
      then classify target source.binding.value else .undetermined⟩ : SourceConditionEvidence)
  return result.2.map (·, result.1)

open oversight in
private def filingCase41 (person respondent matter receiver : ObjectId) (scope : FactStatus)
    (classify : ObjectId → ObjectId → FactStatus) (related : ObjectId → ObjectId → ObjectId → FactStatus)
    (alleged : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) : Option (List (ObjectId × FactStatus)) := do
  let result ← rightMembers41 true scope (⟨fun source =>
    if source.binding.declaration == ``holder then classify person source.binding.value
    else if source.binding.declaration == ``reportedOrgan || source.binding.declaration == ``reportedOfficial
      then classify respondent source.binding.value
    else if source.binding.declaration == ``receivingOrgan then
      let observeReceiver (nominal : SourceNominalFrame) : FactStatus :=
        if source.role != .obl || nominal.headBinding != source.binding then .undetermined else
          (nominal.modifierAt? .amod).map (fun relation =>
            (classify receiver nominal.head).and (related receiver matter relation.value)) |>.getD .undetermined
      match source.content with
      | .nominal nominal => observeReceiver nominal
      | .predicate frame =>
        match frame.argumentAt? .obl with
        | some argument =>
          match argument.nominalFrames.filter (fun nominal => nominal.headBinding == source.binding) with
          | [nominal] => observeReceiver nominal
          | _ => .undetermined
        | none => .undetermined
      | _ => .undetermined
    else if source.binding.declaration == ``unlawful || source.binding.declaration == ``dereliction then
      match source.governed with
      | [owner] => alleged respondent matter owner.value source.binding.value
      | _ => .undetermined
    else .undetermined⟩ : SourceConditionEvidence)
  return result.2.map (·, result.1)

open oversight in
#guard opinionCase41 author41 official41 .established
    (fun who state kind => if state == GeneralPrinciple.stateNature.subject
      then classify41 who kind else .undetermined) classify41 ==
    some [(criticism, .established), (suggestion, .established)]
#guard oversight.forms == [oversight.appeal, oversight.accusation, oversight.report] &&
  handlePetitions.petitions == oversight.forms
open oversight in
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
open oversight in
#guard (filingRule.queryAt .enacted1982).any fun query =>
  let wrong : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := query.tree.fold fun label children =>
    let node : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := RoseTree.node label children
    if label.cat.dependency == some .obl &&
        (ClauseTree.components node).map (·.text) == ["有关", "国家机关"] then node.withDependency .obj else node
  query.tree.components.map (·.text) == wrong.components.map (·.text) &&
    ({query with tree := wrong, originCertificate := none}.validatedNormativeFrame .established
      (⟨fun _ => .established⟩ : SourceConditionEvidence)).toOption.isNone

-- 同主体、同事件，甲项只有捏造，乙项只有诬告。不能把两项合为一次违反。
open oversight in
private def abuse41 (who event item : ObjectId) (other : FactStatus) :=
  abuseAt who event item .established classify41 fun person incident fact object action =>
    if person != author41 || incident != case41 || object != factsItem then .undetermined
    else if action == maliciousAccusation then (if fact == factB then .established else other)
    else if action == fabricate && fact == factA then .established else .negated
#guard abuse41 author41 case41 factA .negated == .negated &&
  abuse41 author41 case41 factB .negated == .negated &&
  abuse41 author41 factB factA .established == .undetermined &&
  abuse41 official41 case41 factA .established == .undetermined &&
  states41.all fun status => abuse41 author41 case41 factA status == status

open handlePetitions in
#guard frames.map (fun frame => (frame.predicate,
  (frame.membersFor? (.dependency .obj)).map (List.map (·.value)),
  (frame.membersFor? (.dependency .xcomp)).map (List.map (·.value)))) ==
  [(some investigate,some [some submittedFacts],none),
   (some responsibility,none,some [some handle])] &&
  frames.all (fun frame => frame.modality? == some .duty &&
    frame.subjectBinding?.bind (·.value) == some handlingOrgan)

-- Each observation is a case fact tied to its source predicate/complement
-- and the same petition. The applicability comes from the generated native
-- condition query, never from the success or failure of its implementation.
private def dutiesReport41 (who event organ : ObjectId) (scope : FactStatus)
    (classify : ObjectId → ObjectId → FactStatus)
    (related : ObjectId → ObjectId → ObjectId → FactStatus)
    (submitted : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
    (performed : ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) :
    Option (List (ObjectId × FactStatus × FactStatus)) := do
  let q := handlePetitions.handlingRule.query
  let evidence : SourceConditionEvidence := ⟨fun condition =>
    if condition.role == .nsubj then
      match condition.content with
      | .nominal frame =>
        match frame.directQualifications with
        | [edge] => (classify organ frame.head).and
            (related organ event edge.modifier.value)
        | _ => .undetermined
      | _ => .undetermined
    else if condition.role == .nmod then classify who condition.binding.value
    else submitted who event organ condition.binding.value⟩
  let answer ← (q.evaluate (RuleCase.mk scope evidence)).toOption
  handlePetitions.frames.mapM fun frame => do
    let predicate ← frame.predicate
    let some subject := frame.subjectBinding? | none
    guard (subject.value.isSome)
    -- A whole controlled action and a direct object use the same actual
    -- argument selector; the control verb is not an invented second duty.
    let (action, key) ←
      if let some [member] := frame.membersFor? (.dependency .obj) then do
        let object ← member.value
        pure (predicate,object)
      else do
        let some [member] := frame.membersFor? (.dependency .xcomp) | none
        let object ← member.value
        pure (object,predicate)
    return (action,answer.status,performed organ event who action key)

open handlePetitions in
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

open handlePetitions in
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
open prohibitRetaliation in
#guard [suppress, retaliate].all fun action =>
  let observe := fun who event target kind =>
    if who == official41 && event == case41 && target == author41 then
      one action .established kind else .undetermined
  let run := fun actor event target => retaliationStatus41 .established (classify41 actor)
    (observe actor event target)
  run official41 case41 author41 == .ok .established &&
    run official41 case41 organ41 == .ok .undetermined &&
    run official41 factB author41 == .ok .undetermined

open seekCompensation in
private def compensation41 (who incident injured claimant harm : ObjectId) (cause : FactStatus) :=
  claimAt incident who injured claimant harm .established classify41
    (fun e actor citizen act right =>
      if e == case41 && actor == official41 && citizen == author41 &&
        act == infringement && right == protectedRight then .established else .undetermined)
    (fun person damage role kind =>
      if person == key.claimant && damage == factA && role == sufferer && kind == loss
      then .established else .undetermined)
    (fun e actor citizen person damage =>
      if e == case41 && actor == official41 && citizen == author41 &&
        person == key.claimant && damage == factA then cause else .undetermined)
    (fun e person damage source provision =>
      if e == case41 && person == key.claimant && damage == factA &&
        source == RuleOfLaw.constitutionalSupremacy.nationalLaw && provision == rule
      then .established else .undetermined)
#guard states41.all fun status =>
  compensation41 official41 case41 author41 key.claimant factA status == status &&
  seekCompensation.receivedAt case41 key.claimant factA (fun e person damage act obj =>
    if e == case41 && person == key.claimant && damage == factA &&
      act == seekCompensation.receive && obj == seekCompensation.compensation then status else .undetermined) == status
#guard [(organ41, case41, author41, key.claimant, factA), (official41, factB, author41, key.claimant, factA),
  (official41, case41, key.claimant, author41, factA), (official41, case41, author41, key.claimant, factB)].all
  fun (who, e, injured, claimant, harm) => compensation41 who e injured claimant harm .established == .undetermined

-- Exactly the second paragraph binds the actual filing which conditions both duties.
-- Misconduct alleged in paragraph one is not a case prerequisite here.
#guard [CnLaw.Semantics.Constitution.Edition.enacted1982, CnLaw.Semantics.Constitution.Edition.amended2004, CnLaw.Semantics.Constitution.Edition.amended2018].all fun edition =>
  (handlePetitions.handlingRule.queryAt edition).any fun q =>
    let prior := (article41.nativeSourcesAt edition).find? (fun src => src.reading.source.provision.paragraph == "1")
    let different := if edition == .enacted1982 then CnLaw.Semantics.Constitution.Edition.amended2018 else CnLaw.Semantics.Constitution.Edition.enacted1982
    let other := handlePetitions.handlingRule.queryAt different
    let evidence : SourceConditionEvidence := ⟨fun c =>
      if c.role == .nsubj || c.role == .nmod then .established
      else if c.role == .obl && c.binding.value == handlePetitions.petitionAppeal then .established
      else .undetermined⟩
    let caseInput := RuleCase.mk .established evidence
    q.reading.source.provision.paragraph == "2" &&
    (q.evaluate caseInput).toOption.any (·.status == .established) &&
    prior.any (fun before =>
      (({q with originCertificate := none, reading := before.reading}).evaluate caseInput).toOption.isNone) &&
    other.any (fun sameText =>
      q.reading.source.quotation == sameText.reading.source.quotation &&
      q.reading.source.provision != sameText.reading.source.provision &&
      (({q with originCertificate := none, reading := sameText.reading}).evaluate caseInput).toOption.isNone)
CNLAW-END-TESTS -/
