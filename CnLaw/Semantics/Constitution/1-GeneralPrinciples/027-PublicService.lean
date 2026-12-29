import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 宪法总纲：国家机关、人民监督和宪法宣誓

前两款涵盖机构运行、服务和监督；2018 年另增就职公开宣誓的宪法义务。
宣誓义务、依法适用的具体程序、履行事实和任职效力分别处理。
-/
namespace CnLaw.Semantics.Constitution.PublicService
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article27
  retained_from .enacted1982
  where
  | S accountableAdministration source 27 "1"
    -- AI 层级原文：句子｜一切国家机关实行精简的原则，实行工作责任制，实行工作人员的培训和考核制度，不断提高工作质量和工作效率，反对官僚主义。
    | NOUN .nsubj condition stateOrgan  -- AI 层级原文：名词短语｜一切国家机关
      | DET "一切" .det =>
          model allOrgans : ScopeQuantifier := .universal =>
            { explanation := "各国家机关均适用，不把培训对象当作机构职责主体。" }
      | NOUN use_term complianceDuty.stateAuthorityTerm  -- AI 层级原文：名词短语｜国家机关
        | NOUN "国家" .nmod => model organsState := complianceDuty.organState => { explanation := "限定国家机关的归属。" }
        | NOUN "机关" =>
            model stateOrgan := complianceDuty.stateOrgans =>
              { explanation := "复用第五条机关类型，不把工作人员当作机关。" }
    | VERB as administrationActions model governance := NKind.duty
      -- AI 层级原文：动词短语｜实行精简的原则，实行工作责任制，实行工作人员的培训和考核制度，不断提高工作质量和工作效率，反对官僚主义
      | VERB  -- AI 层级原文：动词短语｜实行精简的原则
        | VERB "实行" =>
            model applyPrinciple : ObjectId := ⟨"cn.constitution.art27.applyStreamlining"⟩ =>
              { explanation := "实行精简原则和下列两项制度各分开核对。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜精简的原则
          | ADJ .adjunction .amod  -- AI 层级原文：形容词短语·修饰｜精简的
            | ADJ "精简" =>
                model conciseOperation : ObjectId := ⟨"cn.constitution.art27.streamlinedOperation"⟩ =>
                  { explanation := "限定原则，不单独认定具体机关必须裁员。" }
            | PART "的" .case, { explanation := "精简限定原则。" }
          | NOUN "原则" =>
              model streamlining : ObjectId := ⟨"cn.constitution.art27.streamlining"⟩ =>
                { explanation := "精简原则，与其他制度独立。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜实行工作责任制
        | VERB "实行" =>
            model applyResponsibility : ObjectId := ⟨"cn.constitution.art27.operateWorkResponsibility"⟩ =>
              { explanation := "工作责任制的实行，不是个案处罚。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜工作责任制
          | NOUN "工作" .nmod =>
              model responsibilityWork : ObjectId := ⟨"cn.constitution.art27.workResponsibilityDomain"⟩ =>
                { explanation := "本款规范机关所承担的工作。" }
          | NOUN "责任制" =>
              model responsibility : ObjectId := ⟨"cn.constitution.art27.responsibility"⟩ =>
                { explanation := "实行工作责任制，并非个案问责。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜实行工作人员的培训和考核制度
        | VERB "实行" =>
            model applyStaffSystem : ObjectId := ⟨"cn.constitution.art27.operateStaffSystem"⟩ =>
              { explanation := "培训和考核都落在同一项制度。" }
        | NOUN .obj as staffTarget  -- AI 层级原文：名词短语｜工作人员的培训和考核制度
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜工作人员的
            | NOUN  -- AI 层级原文：名词短语｜工作人员
              | NOUN "工作" .compound =>
                  model staffWork : ObjectId := ⟨"cn.constitution.art27.personnelWork"⟩ =>
                    { explanation := "限定工作人员角色，不自动要求其为国家机关本身。" }
              | NOUN "人员" =>
                  model staff : ObjectId := ⟨"cn.constitution.art27.personnel"⟩ =>
                    { explanation := "是该制度覆盖的对象。" }
            | PART "的" .case,
              { explanation := "培训和考核制度共同针对工作人员。" }
          | NOUN  -- AI 层级原文：名词短语｜培训和考核制度
            | NOUN .compound  -- AI 层级原文：名词短语·修饰｜培训和考核
              | NOUN "培训" =>
                  model training : ObjectId := ⟨"cn.constitution.art27.training"⟩ =>
                    { explanation := "制度对工作人员的培训方面。" }
              | CCONJ "和"
              | NOUN "考核" .conj =>
                  model evaluation : ObjectId := ⟨"cn.constitution.art27.evaluation"⟩ =>
                    { explanation := "同一制度还涵盖考核方面。" }
            | NOUN "制度" =>
                model staffSystem : ObjectId := ⟨"cn.constitution.art27.personnelTrainingAndAssessmentSystem"⟩ =>
                  { explanation := "培训和考核共享制度中心词。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜不断提高工作质量和工作效率
        | ADV "不断" .advmod =>
            model continual : ObjectId := ⟨"cn.constitution.art27.continual"⟩ =>
              { explanation := "持续提高同时限定工作质量和工作效率。" }
        | VERB "提高" =>
            model raisePerformance : ObjectId := ⟨"cn.constitution.art27.raisePerformance"⟩ =>
              { explanation := "同时支配质量和效率，不要求二者同一个指标。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜工作质量和工作效率
          | NOUN  -- AI 层级原文：名词短语｜工作质量
            | NOUN "工作" .nmod =>
                model qualityWork : ObjectId := ⟨"cn.constitution.art27.workOutput"⟩ =>
                  { explanation := "工作质量的限定，不是任意质量。" }
            | NOUN "质量" =>
                model quality : ObjectId := ⟨"cn.constitution.art27.quality"⟩ =>
                  { explanation := "提高工作质量，不以效率证据替代。" }
          | CCONJ "和"
          | NOUN .conj  -- AI 层级原文：名词短语｜工作效率
            | NOUN "工作" .nmod =>
                model efficiencyWork : ObjectId := ⟨"cn.constitution.art27.workOutput"⟩ =>
                  { explanation := "工作效率的限定，不是任意效率。" }
            | NOUN "效率" =>
                model efficiency : ObjectId := ⟨"cn.constitution.art27.efficiency"⟩ =>
                  { explanation := "另外核工作效率。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜反对官僚主义
        | VERB "反对" =>
            model opposition : NKind := .purpose =>
              { explanation := "反对官僚主义是机构运行的导向，不是对个人直接设定处罚。" }
        | NOUN "官僚主义" .obj =>
            model bureaucracy : ObjectId := ⟨"cn.constitution.art27.bureaucracy"⟩ =>
              { explanation := "反对官僚主义是导向，不直接产生处罚。" }
      , { description := "主体是国家机关；工作人员是培训考核的对象，不是本款统辖各项制度的主体。" }
    | PUNCT "。"

  | S serveAndAnswer source 27 "2"
    -- AI 层级原文：句子｜一切国家机关和国家工作人员必须依靠人民的支持，经常保持同人民的密切联系，倾听人民的意见和建议，接受人民的监督，努力为人民服务。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜一切国家机关和国家工作人员
      , { description := "列举机关和工作人员两类；对任一类别均适用，不要求同一个主体兼具二者。" }
      | DET "一切" .det =>
          model allServiceActors : ScopeQuantifier := .universal =>
            { explanation := "对国家机关和国家工作人员均适用，不是两类身份必须同时成立。" }
      | NOUN .any as coveredPersons  -- AI 层级原文：名词短语｜国家机关和国家工作人员
        | NOUN condition stateOrgan use_term complianceDuty.stateAuthorityTerm  -- AI 层级原文：名词短语｜国家机关
          | NOUN "国家" .nmod =>
              model organState := complianceDuty.organState =>
                { explanation := "机关的国家归属与工作人员的任职关系分开。" }
          | NOUN "机关" => model stateOrgan := complianceDuty.stateOrgans => { explanation := "第一类职责主体。" }
        | CCONJ "和",
          { explanation := "机关与工作人员均受必须支配。" }
        | NOUN .conj condition stateStaff use_term widerEducation.stateWorkerTerm  -- AI 层级原文：名词短语｜国家工作人员
          | NOUN "国家" .nmod => model staffState := widerEducation.staffState => { explanation := "限定第二类人员。" }
          | NOUN "工作" .compound => model staffWork := widerEducation.publicWork => { explanation := "承接工作人员的工作身份。" }
          | NOUN "人员" =>
              model stateStaff := widerEducation.stateStaff =>
                { explanation := "复用第十九条国家工作人员。" }
    | VERB as publicActions
      -- AI 层级原文：动词短语｜必须依靠人民的支持，经常保持同人民的密切联系，倾听人民的意见和建议，接受人民的监督，努力为人民服务
      | AUX "必须" .aux => model obligatory : NKind := .duty => { explanation := "统辖后续五组义务。" }
      | VERB
        -- AI 层级原文：动词短语｜依靠人民的支持，经常保持同人民的密切联系，倾听人民的意见和建议，接受人民的监督，努力为人民服务
        | VERB  -- AI 层级原文：动词短语｜依靠人民的支持
          | VERB "依靠" =>
              model relyOnPeople : ObjectId := ⟨"cn.constitution.art27.relyOnPeople"⟩ =>
                { explanation := "依靠人民支持是义务，不断言人民已做出具体支持。" }
          | NOUN .obj  -- AI 层级原文：名词短语｜人民的支持
            | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜人民的
              | NOUN "人民" => use_term popularSovereignty.peopleTerm as supporters => { explanation := "支持的来源。" }
              | PART "的" .case, { explanation := "支持来自人民。" }
            | NOUN "支持" =>
                model support : ObjectId := ⟨"cn.constitution.art27.publicSupport"⟩ =>
                  { explanation := "指依靠的人民支持，不能由其他主体的支持代替。" }
        | PUNCT "，"
        | VERB .conj  -- AI 层级原文：动词短语｜经常保持同人民的密切联系
          | ADV "经常" .advmod =>
              model regularly : ObjectId := ⟨"cn.constitution.art27.regularContact"⟩ =>
                { explanation := "只限定保持联系，不自行确定次数。" }
          | VERB "保持" =>
              model maintainContact : ObjectId := ⟨"cn.constitution.art27.maintainContact"⟩ =>
                { explanation := "经常保持密切联系，定性要求不自定频率。" }
          | NOUN .obj  -- AI 层级原文：名词短语｜同人民的密切联系
            | ADP .adjunction .nmod  -- AI 层级原文：介词短语·修饰｜同人民的
              | ADP "同", { explanation := "联系的另一方是人民。" }
              | NOUN "人民" .obl =>
                  use_term popularSovereignty.peopleTerm as contactPeople =>
                    { explanation := "联系的另一方。" }
              | PART "的" .case, { explanation := "同人民限定密切联系。" }
            | ADJ "密切" .amod =>
                model closeContact : ObjectId := ⟨"cn.constitution.art27.closeContact"⟩ =>
                  { explanation := "只限定联系，不替倾听和服务设附加条件。" }
            | NOUN "联系" =>
                model contact : ObjectId := ⟨"cn.constitution.art27.publicContact"⟩ =>
                  { explanation := "经常保持联系的关系对象。" }
        | PUNCT "，"
        | VERB .conj  -- AI 层级原文：动词短语｜倾听人民的意见和建议
          | VERB "倾听" =>
              model listen : ObjectId := ⟨"cn.constitution.art27.listen"⟩ =>
                { explanation := "同一行为有意见和建议两个对象。" }
          | NOUN .obj  -- AI 层级原文：名词短语｜人民的意见和建议
            | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜人民的
              | NOUN "人民" =>
                  use_term popularSovereignty.peopleTerm as speakers =>
                    { explanation := "意见和建议的提出者。" }
              | PART "的" .case, { explanation := "意见和建议都来自人民。" }
              , { description := "共同限定意见和建议的提出者。", adjunctDistribution := .distributive }
            | NOUN  -- AI 层级原文：名词短语｜意见和建议
              | NOUN "意见" =>
                  model opinions : ObjectId := ⟨"cn.constitution.art27.opinions"⟩ =>
                    { explanation := "倾听的对象之一。" }
              | CCONJ "和"
              | NOUN "建议" .conj =>
                  model suggestions : ObjectId := ⟨"cn.constitution.art27.suggestions"⟩ =>
                    { explanation := "倾听的另一对象，不从中推定采纳义务。" }
        | PUNCT "，"
        | VERB .conj  -- AI 层级原文：动词短语｜接受人民的监督
          | VERB "接受" =>
              model acceptOversight : ObjectId := ⟨"cn.constitution.art27.acceptOversight"⟩ =>
                { explanation := "接受人民监督，不在本款设每一种程序。" }
          | NOUN .obj  -- AI 层级原文：名词短语｜人民的监督
            | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜人民的
              | NOUN "人民" =>
                  use_term popularSovereignty.peopleTerm as supervisors =>
                    { explanation := "监督的主体。" }
              | PART "的" .case, { explanation := "监督来自人民。" }
            | NOUN "监督" =>
                model supervision : ObjectId := ⟨"cn.constitution.art27.publicSupervision"⟩ =>
                  { explanation := "接收人民监督的对象，不认定个案监督程序。" }
        | PUNCT "，"
        | VERB .conj  -- AI 层级原文：动词短语｜努力为人民服务
          | ADV "努力" .advmod =>
              model effort : ObjectId := ⟨"cn.constitution.art27.effortToServe"⟩ =>
                { explanation := "只限定服务，不能据此判断结果已经实现。" }
          | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜为人民
            | ADP "为" => model serviceRecipient : ArgumentStructure.ThetaRole := .goal => { explanation := "服务指向人民，不表示已发生财物转移。" }
            | NOUN "人民" .obl => use_term popularSovereignty.peopleTerm as beneficiaries => { explanation := "服务对象。" }
          | VERB "服务" =>
              model servePeople : ObjectId := ⟨"cn.constitution.art27.servePeople"⟩ =>
                { explanation := "努力限定服务方式，不预断结果。" }
      , { description := "五项动作共享两类主体；「经常」限定联系，「努力」限定服务，不当成已完成的事实。" }
    | PUNCT "。"

  | S constitutionalOath source 27 "3" retained_from .amended2018
    -- AI 层级原文：句子｜国家工作人员就职时应当依照法律规定公开进行宪法宣誓。
    | NOUN .nsubj condition stateWorker use_term widerEducation.stateWorkerTerm  -- AI 层级原文：名词短语｜国家工作人员
      | NOUN .compound  -- AI 层级原文：名词短语·修饰｜国家工作
        | NOUN "国家" .compound =>
            model staffState := widerEducation.staffState =>
              { explanation := "限定国家工作人员身份，不直接指定某一职务。" }
        | NOUN "工作" =>
            model staffWork := widerEducation.publicWork =>
              { explanation := "与国家工作人员的工作限定一致。" }
      | NOUN "人员" =>
          model stateWorker := widerEducation.stateStaff =>
            { explanation := "复用第十九条，不另起一组适用人员。" }
    | VERB  -- AI 层级原文：动词短语｜就职时应当依照法律规定公开进行宪法宣誓
      | NOUN .adjunction .advmod condition takingOffice  -- AI 层级原文：名词短语·修饰｜就职时
        , { description := "明确时间条件是就职时，不把任何在职期间都当作发生了新的宣誓义务。" }
        | VERB "就职" .compound =>
            model takingOffice : ObjectId := ⟨"cn.constitution.art27.takingOffice"⟩ =>
              { explanation := "宪法义务的时点条件，不是全体在职者每一时刻都宣誓。" }
        | NOUN "时" =>
            model officeMoment : ObjectId := ⟨"cn.constitution.art27.takingOfficeTime"⟩ =>
              { explanation := "约束的是就职时点，而不是任职期间任一时刻。" }
      | AUX "应当" .aux =>
          model dutyKind : NKind := .duty =>
            { explanation := "公开宣誓是就职义务，不由此认定未宣誓的任职效力。" }
      | ADP .adjunction .advmod  -- AI 层级原文：介词短语·修饰｜依照法律规定
        , { description := "办理程序及适用的任命途径取决于当时有效的具体法源；此款不直接补齐程序。" }
        | ADP "依照" =>
            model sourceBasis : NormativeBasis := .sourceRequired =>
              { explanation := "按当时有效的程序依据和适用任命途径办理。" }
        | NOUN .obl  -- AI 层级原文：名词短语｜法律规定
          | NOUN "法律" .nmod =>
              model statute : ObjectId := ⟨"cn.constitution.art27.oathProcedureStatute"⟩ =>
                { explanation := "具体程序依据在适用的法律中查证，不以宪法条文代替程序细则。" }
          | NOUN "规定" =>
              model procedureSource : ObjectId := ⟨"cn.constitution.art27.procedureSource"⟩ =>
                { explanation := "依法适用的程序依据与任命途径分别核定。" }
      | ADV "公开" .advmod =>
          model publicly : ObjectId := ⟨"cn.constitution.art27.publicly"⟩ =>
            { explanation := "履行方式，不是义务发生的前提。" }
      | VERB "进行" =>
          model perform : ObjectId := ⟨"cn.constitution.art27.performOath"⟩ =>
            { explanation := "与实际公开宣誓事实关联，不能用另一人的行为充数。" }
      | NOUN .obj export_term constitutionalOathTerm  -- AI 层级原文：名词短语｜宪法宣誓
        | NOUN "宪法" .compound =>
            model constitution : ObjectId := ⟨"cn.constitution.art27.constitutionForOath"⟩ =>
              { explanation := "是宣誓所指的宪法，不等同于规范办事程序的依据。" }
        | VERB "宣誓" =>
            model swearOath : ObjectId := ⟨"cn.constitution.art27.swearOath"⟩ =>
              { explanation := "依法公开完成的宣誓事实，另于义务判断。" }
      , { description := "公开是履行要求，不是义务成立的条件；未证公开不等同于宣誓或任职无效。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.PublicService

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Semantics.ScopeEvidence
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«019-Education»
import CnLaw.Semantics.Constitution.History
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Kernel.Syntax.Query.SourceQueries.PredicateCases
import CnLaw.Kernel.Syntax.Query.SourceQueries.EffectCases
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«027-PublicService»

namespace SelectedScope27
open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Semantics.Constitution
open PublicService

private def states : List FactStatus := [.established,.negated,.undetermined]

private def check27 (epoch : Edition) : Option Bool := do
  let db ← (History.registryFor [article27]).toOption
  let s ← (db.atEdition (article27.key `serveAndAnswer) epoch).toOption
  let region ← (query s `serveAndAnswer.coveredPersons).toOption
  let endpoint ← (query s `serveAndAnswer.obligatory).toOption
  guard (endpoint.cursor.modality == some .duty)
  let plan ← (interpret region).toOption
  guard (plan.inputs == [`serveAndAnswer.stateOrgan, `serveAndAnswer.stateStaff])
  guard (states.all fun a => states.all fun b =>
    plan.evaluate (fun key =>
      if key == `serveAndAnswer.stateOrgan then a else
      if key == `serveAndAnswer.stateStaff then b else
      .undetermined) == a.or b)
  return true
#guard History.supportedEditions.all fun e => check27 e == some true
end SelectedScope27

open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.Tests

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.Education
open CnLaw.Semantics.Constitution.PublicService

private def sentences := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article27] article27).getD []
#guard sentences.length == 13
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "3")).map (·.source.provision.edition) == ["2018-03-11"]

#guard accountableAdministration.governance.effect == .duty
#guard accountableAdministration.opposition == .purpose

#guard constitutionalOath.oath.effect.positions.map (·.modality.value) == [.duty]
#guard constitutionalOath.oath.query.subjectTriggerStatus .negated (fun _ => .established) (fun _ => .established) == .ok .negated
#guard constitutionalOath.oath.query.subjectTriggerStatus .established (fun _ => .established) (fun _ => .established) == .ok .established
#guard constitutionalOath.oath.query.subjectTriggerStatus .established (fun _ => .established) (fun _ => .negated) == .ok .negated

-- These are evidence-interface checks, not a registry for the separate oath decisions.
-- The 2015 decision took effect on 2016-01-01, the constitutional paragraph
-- on 2018-03-11, and the revised decision on 2018-03-12.
-- The revised procedure is unavailable under that decision on March 11;
-- this says nothing about duties under the original decision.
-- The shared performance interface retains a source's procedure evidence
-- independently of legal duty and actual performance.
private def oathResult (scope : FactStatus) (evidence : SourceConditionEvidence)
    (procedure : SourcePredicateFrame → SourceBinding ObjectId → FactStatus)
    (performed : SourcePredicateFrame → FactStatus) :
    Except ConditionError (FactStatus × FactStatus × FactStatus) := do
  let (duty, positions) ← constitutionalOath.oath.query.evaluate
    (NormativePerformanceCase.mk scope evidence procedure performed)
  let [(.duty,[report])] := positions | throw .invalidScope
  return (duty, report.procedure, report.fulfilled)

private def oathProcedureCheck (applicable route : FactStatus) :=
  oathResult .established ⟨fun _ => .established⟩
    (fun frame basis => if frame.legalProvision? == some (constitutionalOath.statute,constitutionalOath.procedureSource)
      && basis.value == constitutionalOath.procedureSource then applicable.and route else .undetermined)
    (fun _ => .established)
#guard [FactStatus.established,.negated,.undetermined].all fun source =>
  [FactStatus.established,.negated,.undetermined].all fun route =>
    oathProcedureCheck source route == .ok (.established, source.and route, source.and route)

private def asCategory (key : ObjectId) (actual : ObjectId) : FactStatus :=
  if key == actual then .established else .negated

private def selected27 (paragraph : String) (edition : Edition := .amended2018) :
    Option NativeSentenceSource :=
  ((article27.nativeSourcesAt edition).filter
    (fun source => source.reading.source.provision.paragraph == paragraph)).head?

private def actualKind27 (frame : SourcePredicateFrame) : Option NKind :=
  frame.modality?.orElse (fun _ => match frame.scopedModalities.map (·.value) with
    | [kind] => some kind | _ => none)

private def universalSubject27 (frame : SourcePredicateFrame) : Bool :=
  (frame.argumentAt? .nsubj).any fun argument =>
    !argument.nominalFrames.isEmpty && argument.nominalFrames.all (fun member =>
      member.quantifierAt? member.headBinding.source == some .universal)

private def administrationStatus27 (scope : FactStatus) (classify : ObjectId → FactStatus) :=
  (accountableAdministration.governance.query.evaluate (RuleCase.mk scope classify)).map (·.status)

private def serviceStatus27 (scope : FactStatus) (classify : ObjectId → FactStatus) :=
  ScopeEvidence.assess article27 `serveAndAnswer `serveAndAnswer.coveredPersons
    scope (fun _ => classify) [RuleOfLaw.article5, Education.article19]

-- Real source facts: the actor, condition, actions, target selection and
-- each target's local evidence stay independent. The case sees actual
-- qualification edges, including their nested participants.
private def administrativeRows27 (scope : FactStatus) (actor : ObjectId)
    (classify : ObjectId → ObjectId → ObjectId → FactStatus)
    (conduct qualifies : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) :
    Option (List SourcePredicateObservationReport) := do
  let some source := selected27 "1" | none
  let facts : NativePredicateObservationCase := {
    party := .observed fun frame => Id.run do
      let some argument := frame.argumentAt? .nsubj | return .undetermined
      let [nominal] := argument.nominalFrames | return .undetermined
      let [state] := nominal.qualifications | return .undetermined
      return classify actor state.modifier.value nominal.head
    scope := scope
    context := fun _ _ _ => .established
    performed := fun frame _ => if frame.predicate.isSome then .established else .undetermined
    qualification := fun frame target edge => Id.run do
      let some action := frame.predicate | return .undetermined
      let aspects := target.directQualifications.filter (·.role == .compound)
      let participants := target.directQualifications.filter (·.role == .nmod)
      let modifiers := (frame.arguments.filter (·.role == .advmod)).flatMap (·.bindings)
      let keys := modifiers.filterMap (·.value)
      let nested := if aspects.contains edge then participants.flatMap (fun participant =>
        target.qualifications.filterMap fun child =>
          if child.governed == participant.modifier then
            some (qualifies actor edge.modifier.value child.modifier.value participant.modifier.value)
          else none) else []
      return (conduct actor action target.head edge.modifier.value).and
        (FactStatus.all (nested ++ keys.map (qualifies actor action target.head))) }
  (source.predicateObservations facts).toOption

private def administrativeEvidence27 (scope : FactStatus) (actor : ObjectId)
    (classify : ObjectId → ObjectId → ObjectId → FactStatus)
    (conduct qualifies : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) :=
  (administrativeRows27 scope actor classify conduct qualifies).map fun reports =>
    reports.flatMap fun report =>
      report.targets.flatMap fun target => match report.frame.predicate with
      | none => []
      | some action =>
        let aspects := target.target.directQualifications.filter (·.role == .compound)
        let modifiers := if aspects.isEmpty then target.target.directQualifications else aspects
        modifiers.filterMap fun edge => do
          let [row] := target.qualifications.filter (fun observed =>
            observed.member == edge.modifier.optionalObject) | none
          let manner := report.frame.arguments.any (fun arg => arg.role == .advmod)
          return (action, if manner then target.target.head else edge.modifier.value,row.status)

private def administrativeResponsibilities27 (scope : FactStatus) (classify : ObjectId → FactStatus) : Option (List (NKind × ObjectId × FactStatus)) := do
  let some source := selected27 "1" | none
  let frames ← source.predicateFrames?
  guard (frames.all universalSubject27)
  let due ← (administrationStatus27 scope classify).toOption
  let rows ← frames.mapM fun frame => do
    let kind ← actualKind27 frame
    let argument ← frame.argumentAt? .obj
    return argument.nominalFrames.flatMap fun target =>
      let aspects := target.directQualifications.filter (·.role == .compound)
      if aspects.isEmpty then [(kind,target.head,due)]
      else aspects.map (fun edge => (kind,edge.modifier.value,due))
  return rows.flatten

private def serviceRows27 (scope : FactStatus) (actor : ObjectId)
    (classify : ObjectId → ObjectId → FactStatus)
    (conduct : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
    (qualifies : ObjectId → ObjectId → ObjectId → FactStatus) :
    Option (List SourcePredicateObservationReport) := do
  let some source := selected27 "2" | none
  let active ← (serviceStatus27 .established (classify actor)).toOption
  let facts : NativePredicateObservationCase := {
    party := .observed fun _ => active
    scope := scope
    context := fun _ _ _ => .established
    selector := fun frame => if frame.predicate == some serveAndAnswer.servePeople then .thematic .goal else .dependency .obj
    performed := fun frame target => Id.run do
      let some action := frame.predicate | return .undetermined
      let participant := match target.directQualifications.filter (·.role == .nmod) with
        | [] => if (frame.argumentFor? (.thematic .goal)).isSome then some target.head else none
        | [owner] => some owner.modifier.value
        | _ => none
      let some participant := participant | return .undetermined
      let manners := (frame.arguments.filter (·.role == .advmod)).flatMap (·.bindings)
      let keys := manners.filterMap (·.value) ++
        (target.directQualifications.filter (·.role == .amod)).map (·.modifier.value)
      return (conduct actor action target.head participant).and
        (FactStatus.all (keys.map (qualifies actor action)))
    qualification := fun _ _ _ => .established }
  (source.predicateObservations facts).toOption

private def serviceEvidence27 (scope : FactStatus) (actor : ObjectId)
    (classify : ObjectId → ObjectId → FactStatus)
    (conduct : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
    (qualifies : ObjectId → ObjectId → ObjectId → FactStatus) :=
  (serviceRows27 scope actor classify conduct qualifies).map fun reports =>
    reports.flatMap fun report => report.targets.filterMap fun target => do
      let action ← report.frame.predicate
      return (action,target.target.head,target.observation)

private def serviceResponsibilities27 (scope : FactStatus) (classify : ObjectId → FactStatus) :
    Option (List (NKind × ObjectId × FactStatus)) := do
  let some source := selected27 "2" | none
  let frames ← source.predicateFrames?
  guard (frames.all universalSubject27)
  let due ← (serviceStatus27 scope classify).toOption
  let rows ← frames.mapM fun frame => do
    let kind ← actualKind27 frame
    let action ← frame.predicate
    if let some [_] := frame.membersAt? .obj then return [(kind,action,due)]
    else if let some targets := frame.membersAt? .obj then
      return targets.map (fun target => (kind,target,due))
    else
      let some [_] := frame.membersFor? (.thematic .goal) | none
      return [(kind,action,due)]
  return rows.flatten

#guard (administrativeResponsibilities27 .established
  (asCategory widerEducation.stateStaff)).any (fun rows => rows.length == 7 && rows.all (·.2.2 == .negated))
#guard (administrativeResponsibilities27 .established
  (asCategory complianceDuty.stateOrgans)).any (fun rows =>
    rows.any (fun row => row == (.purpose, accountableAdministration.bureaucracy, .established)))
#guard [complianceDuty.stateOrgans, widerEducation.stateStaff].all fun category =>
  (serviceResponsibilities27 .established (asCategory category)).any fun rows =>
    rows.length == 6 && rows.all (fun result => result.1 == .duty && result.2.2 == .established)

private def oathEvidence (inForce office law publicProof : FactStatus) :=
  oathResult inForce
    ⟨fun condition => if condition.role == .nsubj then asCategory widerEducation.stateStaff condition.binding.value
      else if condition.binding.value == constitutionalOath.takingOffice then office else .negated⟩
    (fun frame _ => if frame.legalProvision? == some (constitutionalOath.statute,constitutionalOath.procedureSource)
      then law else .undetermined)
    (fun frame => if frame.predicate == some constitutionalOath.perform &&
      frame.membersAt? .obj == some [constitutionalOath.swearOath] &&
      (frame.arguments.filter (·.role == .advmod)).any (fun arg =>
        arg.bindings.any (fun binding => binding.value == some constitutionalOath.publicly))
      then publicProof else .undetermined)

#guard oathEvidence .established .established .established .undetermined ==
  .ok (.established, .established, .undetermined)
#guard oathEvidence .established .established .undetermined .established ==
  .ok (.established, .undetermined, .undetermined)
#guard oathEvidence .established .negated .established .established ==
  .ok (.negated, .established, .negated)
#guard oathEvidence .negated .established .established .established ==
  .ok (.negated, .established, .negated)
#guard oathEvidence .established .established .established .established ==
  .ok (.established, .established, .established)
#guard constitutionalOath.termEntries.get.any (fun t => t.declaresTerm && t.spelling == "宪法宣誓" &&
  t.source.provision.edition == "2018-03-11")

#guard
  (selected27 "2").any fun source => (source.predicateFrames?).any fun frames =>
    (frames.flatMap fun frame => (frame.arguments.filter (·.role == .advmod)).flatMap
      (fun argument => argument.bindings.filterMap (fun binding => do
        let action ← frame.predicate
        let manner ← binding.value
        return (action,manner)))) ==
    [(serveAndAnswer.maintainContact, serveAndAnswer.regularly),
     (serveAndAnswer.servePeople, serveAndAnswer.effort)]

private def inspectedOrgan : ObjectId := ⟨"case.organ"⟩
#guard (administrativeEvidence27 .established inspectedOrgan
  (fun id state category =>
    if id == inspectedOrgan && state == accountableAdministration.organsState &&
      category == accountableAdministration.stateOrgan then .established else .negated)
  (fun _ action key element =>
    if action == accountableAdministration.applyStaffSystem && key == accountableAdministration.staffSystem &&
      element == accountableAdministration.evaluation then .undetermined else .established)
  (fun _ _ _ _ => .established)).map (List.filter (·.2.2 == .undetermined))
  == some [(accountableAdministration.applyStaffSystem, accountableAdministration.evaluation, .undetermined)]
#guard (serviceEvidence27 .established inspectedOrgan
  (fun id kind => if id == inspectedOrgan && kind == serveAndAnswer.stateOrgan then .established else .negated)
  (fun _ _ _ _ => .established)
  (fun _ action qual =>
    if action == serveAndAnswer.maintainContact && qual == serveAndAnswer.closeContact then .undetermined
    else .established)).map (List.filter (·.2.2 == .undetermined))
  == some [(serveAndAnswer.maintainContact, serveAndAnswer.contact, .undetermined)]

private def official : ObjectId := ⟨"case.public-official"⟩
private def thisAppointment : ObjectId := ⟨"case.exact-thisAppointment"⟩
private def otherAppointment : ObjectId := ⟨"case.unrelated-thisAppointment"⟩

-- Boundary adapter for case evidence only. The actual subject qualifications,
-- temporal governing occurrence, legal provision and local manner are resolved
-- from the selected source and never supplied to the kernel as an author list.
private def occurrenceOath (scope : FactStatus) (actor event : ObjectId)
    (classify : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
    (occurred authorized : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
    (performed : ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
    (qualified : ObjectId → ObjectId → ObjectId → FactStatus) :=
  oathResult scope
    ⟨fun condition => Id.run do
      if condition.role == .nsubj then
        let .nominal nominal := condition.content | return .undetermined
        let [work] := nominal.directQualifications | return .undetermined
        let [state] := nominal.qualifications.filter (fun edge => edge.governed == work.modifier) |
          return .undetermined
        return classify actor state.modifier.value work.modifier.value nominal.head
      else
        let [moment] := condition.governed | return .undetermined
        return occurred actor event condition.binding.value moment.value⟩
    (fun frame _ => match frame.legalProvision? with
      | some (law,provision) => authorized actor event law provision
      | none => .undetermined)
    (fun frame => Id.run do
      let some action := frame.predicate | return .undetermined
      let some target := frame.qualifiedObject? | return .undetermined
      let [document] := target.directQualifications | return .undetermined
      let manners := (frame.arguments.filter (·.role == .advmod)).flatMap (·.bindings)
      -- A true local manner has a bound lexical modifier, not the whole
      -- temporal trigger or the interpreted adposition introducing a law.
      let [publicity] := manners.filter (fun binding =>
        binding.dependency == some .advmod && binding.value.isSome) | return .undetermined
      let some publicId := publicity.value | return .undetermined
      return (performed actor event action target.head document.modifier.value).and
        (qualified actor event publicId))

private def verifiedOath (forAppointment : ObjectId) (publicEvidence : FactStatus) :=
  occurrenceOath .established official thisAppointment
    (fun who whereId job cls => if who == official && whereId == constitutionalOath.staffState &&
      job == constitutionalOath.staffWork && cls == constitutionalOath.stateWorker then .established else .negated)
    (fun who key act time => if who == official && key == thisAppointment && act == constitutionalOath.takingOffice &&
      time == constitutionalOath.officeMoment then .established else .negated)
    (fun _ _ law rule => if law == constitutionalOath.statute && rule == constitutionalOath.procedureSource
      then .established else .negated)
    (fun who key performance oath document => if who == official && key == forAppointment &&
      performance == constitutionalOath.perform && oath == constitutionalOath.swearOath &&
      document == constitutionalOath.constitution then .established else .negated)
    (fun who key method => if who == official && key == forAppointment && method == constitutionalOath.publicly
      then publicEvidence else .negated)

#guard verifiedOath thisAppointment .established == .ok (.established, .established, .established)
#guard verifiedOath thisAppointment .undetermined == .ok (.established, .established, .undetermined)
#guard verifiedOath otherAppointment .established == .ok (.established, .established, .negated)

#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article27] article27 (fun site index =>
  (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.childSpellings index).any fun groups =>
    match site.source.provision.paragraph with
    | "1" => groups.contains ["工作人员的", "培训和考核制度"] &&
        groups.contains ["不断", "提高", "工作质量和工作效率"]
    | "2" => groups.contains ["一切", "国家机关和国家工作人员"] &&
        groups.contains ["人民的", "意见和建议"] &&
        groups.contains ["经常", "保持", "同人民的密切联系"] &&
        groups.contains ["努力", "为人民", "服务"]
    | "3" => groups.contains ["就职时", "应当", "依照法律规定", "公开", "进行", "宪法宣誓"]
    | _ => false
)).isSome

open accountableAdministration in
#guard staffTarget.head == staffSystem &&
  (staffTarget.directQualifications.filter (·.role == .compound)).map (·.modifier.value) ==
    [training, evaluation] &&
  (staffTarget.directQualifications.filter (·.role == .nmod)).map (·.modifier.value) == [staff] &&
  staffTarget.qualifications.any (fun edge => edge.governed.value == staff &&
    edge.modifier.value == staffWork && edge.role == .compound) &&
  !(staffTarget.directQualifications.any (fun edge => edge.modifier.value == staffWork))

#guard
  let original := accountableAdministration.syntax
  let changed : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := original.fold fun label children =>
    let node : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``accountableAdministration.evaluation then node.withDependency .obj else node
  changed.components.map (·.text) == original.components.map (·.text) &&
    (changed.nominalFrameFor? ``accountableAdministration.staffTarget).isNone

open accountableAdministration in
#guard
  let run := fun actor => administrativeEvidence27 .established actor
    (fun id _ kind => if id == inspectedOrgan && kind == stateOrgan then .established else .negated)
    (fun _ _ _ _ => .established)
    (fun who act target key =>
      if who != inspectedOrgan then .negated
      else if act == raisePerformance && key == continual then
        if target == efficiency then .undetermined else .established
      else if target == staffWork && key == staff && act == training then .established else .negated)
  (run official).any (fun rows => rows.length == 6 && rows.all (·.2.2 == .negated)) &&
    (run inspectedOrgan).map (List.map (·.2.2)) ==
      some [.established, .established, .established, .negated, .established, .undetermined]

open serveAndAnswer in
#guard
  let run := fun actor => serviceEvidence27 .established actor
    (fun who kind => asCategory (if who == official then stateStaff else stateOrgan) kind)
    (fun who act target people =>
      if who != official || people != CnLaw.Semantics.Constitution.GeneralPrinciple.popularSovereignty.holder then .negated
      else if act == listen && target == suggestions then .undetermined
      else if act == servePeople && target != people then .negated else .established)
    (fun who act key =>
      if who == official && act == servePeople && key == effort then .undetermined else .established)
  (run inspectedOrgan).any (fun rows => rows.length == 6 && rows.all (·.2.2 == .negated)) &&
    (run official).map (List.map (·.2.2)) ==
      some [.established, .established, .established, .undetermined, .established, .undetermined]

#guard (do
  let db ← (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.registryFor [article27]).toOption
  let windows := articlePreparedWindows.windowIndex article27.domain.editions
  let id := article27.key `constitutionalOath
  let current ← (CnLaw.Syntax.Static.select db id (windows.selectionAtLegalDay 20180311)).toOption
  return (CnLaw.Syntax.Static.select db id (windows.selectionAtLegalDay 20180310)).toOption.isNone &&
    current.record.site.source.provision.paragraph == "3" &&
    sentences.any (fun row => row.source == current.record.site.source)).getD false

open constitutionalOath in
#guard
  let test := fun actor office route => occurrenceOath .established actor thisAppointment
    (fun who _ _ cls => if who == official && cls == widerEducation.stateStaff then .established else .negated)
    (fun _ _ _ _ => office) (fun who key _ _ => if who == official && key == thisAppointment then route else .negated)
    (fun _ _ _ _ _ => .established) (fun _ _ _ => .established)
  (test inspectedOrgan .established .established).toOption.any (fun result => result.1 == .negated) &&
    (test official .undetermined .established).toOption.any (fun result => result.1 == .undetermined) &&
    test official .established .undetermined == .ok (.established, .undetermined, .undetermined)


open CnLaw.Syntax CnLaw.Organization in
#guard (constitutionalOath.syntax.fieldOccurrence? ``constitutionalOath.oath).any fun (_, part) =>
  part.value.cat.conditionGrouping == some .all &&
  (ClauseTree.compileTuple part `stateWorker [`takingOffice]).toOption.any fun plan =>
    let states := [FactStatus.established, .negated, .undetermined]
    states.all fun worker => states.all fun start =>
      plan.evaluate (worker, start) == worker.and start &&
        constitutionalOath.oath.query.subjectTriggerStatus .established (fun _ => worker) (fun _ => start) == .ok (worker.and start)
-- The condition anchor remains at its actual leaf; moving only the
-- enclosing temporal phrase to an unrelated role invalidates the query.
#guard
  let original := constitutionalOath.syntax
  let changed : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := original.fold fun label children =>
    let node : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := RoseTree.node label children
    if label.cat.dependency == some .advmod then node.withDependency .amod else node
  let query := { constitutionalOath.oath.query with originCertificate := none, tree := changed }
  changed.components.map (·.text) == original.components.map (·.text) &&
    (query.subjectTriggerStatus .established (fun _ => .established) (fun _ => .established)).toOption.isNone

-- The normative auxiliary belongs to the actual governing predicate;
-- the lexical action and the object do not themselves assert its modality.
#guard
  let original := constitutionalOath.syntax
  (original.fieldOccurrence? ``constitutionalOath.perform).any fun (path, _) =>
    (original.predicateFrameAt? ⟨path.toList.dropLast⟩).any fun frame =>
      frame.predicate == some constitutionalOath.perform &&
      frame.membersAt? .obj == some [constitutionalOath.swearOath] &&
      (frame.modalityBinding?).any (fun modality =>
        modality.declaration == ``constitutionalOath.dutyKind &&
        constitutionalOath.oath.effect.positions.any (fun position => position.modality == modality) && modality.dependency == some .aux)

#guard
  let original := constitutionalOath.syntax
  let changed : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := original.fold fun label children =>
    let node : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``constitutionalOath.dutyKind then node.withDependency .advmod else node
  changed.components.map (·.text) == original.components.map (·.text) &&
    (changed.fieldOccurrence? ``constitutionalOath.perform).any fun (path, _) =>
      (changed.predicateFrameAt? ⟨path.toList.dropLast⟩).any fun frame =>
        frame.predicate == some constitutionalOath.perform && frame.modality?.isNone

#guard (selected27 "2").any fun source => source.predicateFrames?.any fun frames =>
  frames.length == 5 && frames.all (fun frame => universalSubject27 frame && frame.modality? == some .duty &&
    frame.membersAt? .nsubj == some [serveAndAnswer.stateOrgan,serveAndAnswer.stateStaff]) &&
  (frames.getLast?).any (fun frame =>
    frame.predicate == some serveAndAnswer.servePeople &&
    (frame.argumentAt? .obj).isNone &&
    (frame.membersFor? (.thematic .goal)).any (fun b => b.map (·.value) ==
      [some serveAndAnswer.beneficiaries]))
#guard (selected27 "1").any fun source => source.predicateFrames?.any fun frames =>
  frames.length == 5 && frames.all universalSubject27 && (frames.getLast?).any (fun frame =>
    frame.modality? == some .purpose && frame.predicate.isNone &&
      frame.membersAt? .obj == some [accountableAdministration.bureaucracy])

#guard Id.run do
  let some src := selected27 "2" | return false
  let wrong : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := src.tree.fold fun label children =>
    let node : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``serveAndAnswer.beneficiaries then node.withDependency .nmod else node
  let facts : NativePredicateObservationCase := {
    party := .observed (fun _ => .established)
    scope := .established
    selector := fun frame => if frame.predicate == some serveAndAnswer.servePeople then .thematic .goal else .dependency .obj
    context := fun _ _ _ => .established
    performed := fun _ _ => .established
    qualification := fun _ _ _ => .established }
  return src.tree.components.map (·.text) == wrong.components.map (·.text) &&
    (({src with originCertificate := none, tree := wrong}).predicateObservations facts).toOption.isNone

CNLAW-END-TESTS -/
