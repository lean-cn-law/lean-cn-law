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
    | VERB as administrationActions
      -- AI 层级原文：动词短语｜实行精简的原则，实行工作责任制，实行工作人员的培训和考核制度，不断提高工作质量和工作效率，反对官僚主义
      | VERB model governance := NKind.duty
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
import CnLaw.Kernel.Syntax.Tree.ClassifiedDuty
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.Tests.Semantics.ScopeEvidence
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«019-Education»
import CnLaw.Semantics.Constitution.History
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«027-PublicService»
import CnLaw.Kernel.Syntax.Tree.Qualification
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

open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax CnLaw.Syntax.Static CnLaw.LegalModel
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.Tests.Sources
open CnLaw.Semantics.Constitution.Tests
open CnLaw.Semantics.Constitution.PublicService
private def articles27 := [GeneralPrinciple.article1,GeneralPrinciple.article2,RuleOfLaw.article5,Education.article19,article27]
private def sites27 := (HistoricalCorpus.checkedSites articles27 article27).getD []
#guard sites27.length == 13
#guard (sites27.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sites27.filter (·.source.provision.paragraph == "3")).map (·.source.provision.edition) == ["2018-03-11"]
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

private def field27 (e : Edition) (owner name : Lean.Name) : Option ObjectId := do
  let db ← (History.registryFor articles27).toOption
  let s ← (db.atEdition (article27.key owner) e).toOption
  let q ← (query s name).toOption
  q.cursor.identity.orElse (fun _ => q.cursor.objectId.toOption)
private def present27 (e : Edition) (owner name : Lean.Name) : Bool := (show Option Bool from do
  let db ← (History.registryFor articles27).toOption
  let s ← (db.atEdition (article27.key owner) e).toOption
  return (query s name).toOption.isSome).getD false
private def term27 (e : Edition) (owner name : Lean.Name) : Option (String × String) := do
  let db ← (History.registryFor articles27).toOption
  let s ← (db.atEdition (article27.key owner) e).toOption
  let term ← (s.term name).toOption
  return (term.spelling,s.record.site.source.provision.edition)
private def damaged27 (e : Edition) (owner name : Lean.Name) : Bool := (show Option Bool from do
  let db ← (History.registryFor articles27).toOption
  let s ← (db.atEdition (article27.key owner) e).toOption
  let q ← (query s name).toOption
  let rows := s.record.tree.rows.zipIdx.map fun (r,i) =>
    if i == q.id then {r with value := none, names := [], grammar.references := []} else r
  let tree ← certify rows
  return tree.index.text == s.record.tree.index.text && !validate s s.record.site rows).getD false


-- Follow-on to the actual selected-source/input-location reader. Procedure,
-- the trigger and performance are distinct evidence keys for the same event.
private def official27 : ObjectId := ⟨"case.public-official"⟩
private def organ27 : ObjectId := ⟨"case.organ"⟩
private def appointment27 : ObjectId := ⟨"case.exact-thisAppointment"⟩
private def otherAppointment27 : ObjectId := ⟨"case.unrelated-thisAppointment"⟩
private def state27 : List FactStatus := [.established,.negated,.undetermined]
private def oath27 (edition : Edition) (actor event observationEvent : ObjectId)
    (force worker office source route performance publicity : FactStatus) :
    Option (FactStatus × FactStatus × FactStatus) := do
  let db ← (History.registryFor [GeneralPrinciple.article1,GeneralPrinciple.article2,RuleOfLaw.article5,Education.article19,article27]).toOption
  let s ← (db.atEdition (article27.key `constitutionalOath) edition).toOption
  let field := fun name => (query s name).toOption.map (·.cursor)
  let root ← (query s `constitutionalOath).toOption
  let verb ← field `constitutionalOath.perform
  let frame ← verb.predication.toOption
  let [target] ← frame.targets.toOption | none
  let modal ← frame.modal
  let planned ← root.conditionInputs.toOption
  let [staff,trigger] := planned.2 | none
  let (workerClass,staffQualifications) ← staff.owner.qualifiedConditionObject.toOption
  let time ← field `constitutionalOath.officeMoment
  let appointment ← field `constitutionalOath.takingOffice
  let (act,document) ← target.member.qualifiedConditionObject.toOption
  let publicityNode ← field `constitutionalOath.publicly
  let manner ← publicityNode.objectOccurrence.toOption
  let lawMarker ← field `constitutionalOath.sourceBasis
  let lawScope ← lawMarker.parent?
  let (actualMarker,lawPhrase) ← lawScope.adposition .obl
  let (provision,lawQualifications) ← lawPhrase.qualifiedConditionObject.toOption
  let [law] := lawQualifications.filter (·.relation == .nmod) | none
  let op ← verb.predicateOccurrence.toOption
  guard (frame.modality == some .duty && modal.node.row.grammar.dependency == some .aux &&
    staff.owner.id == frame.subject.id && trigger.owner.node.row.grammar.dependency == some .advmod &&
    trigger.owner.node.start ≤ appointment.id && appointment.id ≤ trigger.owner.id &&
    trigger.owner.node.start ≤ time.id && time.id ≤ trigger.owner.id &&
    publicityNode.node.row.grammar.dependency == some .advmod &&
    actualMarker.id == lawMarker.id && lawMarker.binding.bind (·.meaning) == some (.legalBasis .sourceRequired) &&
    workerClass.occurrence == staff.binding.id && (staffQualifications.map (·.relation)).contains .compound &&
    document.length == 1 && (document.map (·.relation)) == [.compound])
  let site := s.record.site
  let triggerId ← appointment.objectId.toOption
  let timeId ← time.objectId.toOption
  let keyWorker : FactKey ObjectId := ⟨site,staff.owner.id,event,.qualifiedMembership actor workerClass staffQualifications⟩
  let keyOffice : FactKey ObjectId := ⟨site,trigger.owner.id,event,.qualifiedRelation actor triggerId timeId actor⟩
  let keySource : FactKey ObjectId := ⟨site,lawPhrase.id,event,.normativeBasis law.member provision op⟩
  let keyRoute : FactKey ObjectId := ⟨site,lawPhrase.id,event,.applicability law.member.identity (some (.named provision.identity)) (← verb.objectId.toOption) actor act.identity⟩
  let keyPerform : FactKey ObjectId := ⟨site,verb.id,event,.qualifiedCondition actor op act document⟩
  let keyPublic : FactKey ObjectId := ⟨site,publicityNode.id,event,.qualifiedCondition actor op act [⟨verb.id,publicityNode.id,.advmod,manner,none⟩]⟩
  let observations := [(keyWorker,worker),(keyOffice,office),(keySource,source),(keyRoute,route),
    ({keyPerform with instanceId := observationEvent},performance),({keyPublic with instanceId := observationEvent},publicity)]
  let due ← ScopeEvidence.observe planned.1 force [(staff.name,keyWorker.read observations),(trigger.name,keyOffice.read observations)]
  let proc := (keySource.read observations).and (keyRoute.read observations)
  let completed := (keyPerform.read observations).and (keyPublic.read observations)
  return (due,proc,due.and (proc.and completed))
private def oathCase27 (force worker office source route performed publicEvidence : FactStatus) :=
  oath27 .amended2018 official27 appointment27 appointment27 force worker office source route performed publicEvidence
#guard state27.all fun source => state27.all fun route =>
  oathCase27 .established .established .established source route .established .established ==
    some (.established,source.and route,source.and route)
#guard state27.all fun worker => state27.all fun office =>
  oathCase27 .established worker office .established .established .established .established ==
    some (worker.and office,.established,worker.and office)
#guard oathCase27 .established .established .established .established .established .established .undetermined == some (.established,.established,.undetermined)
#guard oathCase27 .established .established .established .established .undetermined .established .established == some (.established,.undetermined,.undetermined)
#guard oathCase27 .established .established .negated .established .established .established .established == some (.negated,.established,.negated)
#guard oathCase27 .negated .established .established .established .established .established .established == some (.negated,.established,.negated)
#guard oathCase27 .established .established .established .established .established .established .established == some (.established,.established,.established)
-- Unrelated event provides no proof. The original negative control explicitly
-- supplies a negated observation for the relevant event; missing stays unknown.
#guard oath27 .amended2018 official27 appointment27 otherAppointment27 .established .established .established .established .established .established .established == some (.established,.established,.undetermined)
#guard oathCase27 .established .established .established .established .established .negated .negated == some (.established,.established,.negated)
#guard oath27 .amended2018 organ27 appointment27 appointment27 .established .negated .established .established .established .established .established == some (.negated,.established,.negated)
#guard oathCase27 .established .established .undetermined .established .established .established .established == some (.undetermined,.established,.undetermined)
#guard History.supportedEditions.dropLast.all fun e =>
  (oath27 e official27 appointment27 appointment27 .established .established .established .established .established .established .established).isNone
#guard (term27 .amended2018 `constitutionalOath `constitutionalOath.constitutionalOathTerm).any
  (fun term => term.1 == "宪法宣誓" && term.2 == "2018-03-11")
#guard (show Option Bool from do
  let db ← (HistoricalCorpus.registryFor [article27]).toOption
  let windows := articlePreparedWindows.windowIndex article27.domain.editions
  let id := article27.key `constitutionalOath
  let current ← (CnLaw.Syntax.Static.select db id (windows.selectionAtLegalDay 20180311)).toOption
  return (CnLaw.Syntax.Static.select db id (windows.selectionAtLegalDay 20180310)).toOption.isNone &&
    current.record.site.source.provision.paragraph == "3" &&
    sites27.any (fun row => row.source == current.record.site.source)).getD false


-- Actual service-class applicability remains the shared input plan, not an
-- identity comparison between a concrete official and a category.
private def serviceRowsNative27 (edition : Edition) (scope : FactStatus) (actor : ObjectId)
    (classify : ObjectId → ObjectId → FactStatus)
    (conduct : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
    (qualifies : ObjectId → ObjectId → ObjectId → FactStatus) :
    Option (List (ObjectId × ObjectId × FactStatus)) := do
  let db ← (History.registryFor [GeneralPrinciple.article1,GeneralPrinciple.article2,RuleOfLaw.article5,Education.article19,article27]).toOption
  let s ← (db.atEdition (article27.key `serveAndAnswer) edition).toOption
  let region ← (query s `serveAndAnswer.coveredPersons).toOption
  let (plan,inputs) ← region.conditionInputs.toOption
  let observations ← inputs.mapM fun input => do
    let category ← input.binding.objectId.toOption
    return (input.name,classify actor category)
  let applies ← ScopeEvidence.observe plan scope observations
  let field := fun name => (query s (`serveAndAnswer ++ name)).toOption.map (·.cursor)
  let mut rows := []
  for name in [`relyOnPeople,`maintainContact,`listen,`acceptOversight,`servePeople] do
    let verb ← field name
    let frame ← (verb.predicateContentFor none).toOption
    let mode ← frame.modal
    let subject ← frame.subject
    let classes ← subject.subjectClasses.toOption
    guard (mode.modality == some .duty && classes.length == 2)
    let action ← verb.objectId.toOption
    let parent ← verb.parent?
    let parts ← parent.children
    let manners ← (parts.filter (fun c => !c.node.row.grammar.adjunction && c.node.row.grammar.dependency == some .advmod)).mapM fun c => c.objectId.toOption
    let targets ← if let some obj := frame.object then do
      obj.nominalGroupQualifications.toOption
    else do
      let ts ← (frame.thematicTargets .goal).toOption
      ts.mapM fun target => target.member.qualifiedConditionObject.toOption
    for (target,edges) in targets do
      let origins := (edges.filter (fun edge => edge.governor == target.occurrence && edge.relation == .nmod)).map (·.member.identity)
      let participant ← match origins with
        | [origin] => some origin
        | [] => if frame.object.isNone then some target.identity else none
        | _ => none
      let localFacts := manners ++ (edges.filter (fun edge => edge.governor == target.occurrence && edge.relation == .amod)).map (·.member.identity)
      let result := applies.and ((conduct actor action target.identity participant).and
        (FactStatus.all (localFacts.map (qualifies actor action))))
      rows := rows ++ [(action,target.identity,result)]
  return rows
private def id27 (s : String) : ObjectId := ⟨"cn.constitution.art27." ++ s⟩
#guard History.supportedEditions.all fun e =>
  [field27 e `serveAndAnswer `serveAndAnswer.stateOrgan,field27 e `serveAndAnswer `serveAndAnswer.stateStaff].all fun cls =>
    (serviceRowsNative27 e .established official27 (fun _ k => .ofBool (cls == some k))
      (fun _ _ _ _ => .established) (fun _ _ _ => .established)).any fun rows => rows.length == 6 && rows.all (·.2.2 == .established)
#guard (serviceRowsNative27 .amended2018 .established organ27 (fun _ k =>
  .ofBool (field27 .amended2018 `serveAndAnswer `serveAndAnswer.stateOrgan == some k))
  (fun _ _ _ _ => .established)
  (fun _ action qual => if action == id27 "maintainContact" && qual == id27 "closeContact" then .undetermined else .established)).map
  (List.filter (·.2.2 == .undetermined)) == some [(id27 "maintainContact",id27 "publicContact",.undetermined)]
#guard (serviceRowsNative27 .amended2018 .established official27 (fun _ k =>
  .ofBool (field27 .amended2018 `serveAndAnswer `serveAndAnswer.stateStaff == some k))
  (fun who act target people =>
    if who != official27 || field27 .amended2018 `serveAndAnswer `serveAndAnswer.supporters != some people then .negated
    else if act == id27 "listen" && target == id27 "suggestions" then .undetermined
    else if act == id27 "servePeople" && target != people then .negated else .established)
  (fun who act key => if who == official27 && act == id27 "servePeople" && key == id27 "effortToServe" then .undetermined else .established)).map
  (List.map (·.2.2)) == some [.established,.established,.established,.undetermined,.established,.undetermined]
#guard (serviceRowsNative27 .amended2018 .established organ27 (fun _ _ => .established)
  (fun who _ _ _ => .ofBool (who == official27)) (fun _ _ _ => .established)).any
  (fun rows => rows.length == 6 && rows.all (·.2.2 == .negated))
#guard (show Option Bool from do
  let db ← (History.registryFor articles27).toOption
  let s ← (db.atEdition (article27.key `serveAndAnswer) .amended2018).toOption
  let maintain := (← (query s `serveAndAnswer.maintainContact).toOption).cursor
  let serve := (← (query s `serveAndAnswer.servePeople).toOption).cursor
  let rows ← [maintain,serve].mapM fun verb => do
    let parent ← verb.parent?
    let parts ← parent.children
    let [manner] := parts.filter (·.node.row.grammar.dependency == some .advmod) | none
    return (← verb.objectId.toOption,← manner.objectId.toOption)
  return rows == [(id27 "maintainContact",id27 "regularContact"),(id27 "servePeople",id27 "effortToServe")]).getD false


-- Administration: one actual universal qualified subject. Four duty actions
-- share an actual modality node; final opposition has the explicit separate
-- policy-purpose modality (see local source-scope candidate).
private def adminRowsNative27 (e : Edition) (scope : FactStatus) (actor : ObjectId)
    (classify : ObjectId → ObjectId → ObjectId → FactStatus)
    (conduct qualifies : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) :
    Option (List (NKind × ObjectId × ObjectId × FactStatus)) := do
  let db ← (History.registryFor [GeneralPrinciple.article1,GeneralPrinciple.article2,RuleOfLaw.article5,Education.article19,article27]).toOption
  let s ← (db.atEdition (article27.key `accountableAdministration) e).toOption
  let field := fun name => (query s (`accountableAdministration ++ name)).toOption.map (·.cursor)
  let mut rows := []
  for name in [`applyPrinciple,`applyResponsibility,`applyStaffSystem,`raisePerformance,`opposition] do
    let verb ← field name
    let frame ← verb.predication.toOption
    let kind ← frame.modality
    guard (kind == (if name == `opposition then .purpose else .duty))
    let subject ← frame.subject.subjectClasses.toOption
    let [cls] := subject | none
    let state ← field `organsState
    let polity ← state.objectId.toOption
    let active := scope.and (classify actor polity cls.category)
    let targets ← frame.object.nominalGroupQualifications.toOption
    if name == `opposition then
      let [object] := targets | none
      rows := rows ++ [(kind,object.1.identity,object.1.identity,active)]
      continue
    let act ← verb.objectId.toOption
    let parent ← verb.parent?
    let parts ← parent.children
    let manners ← (parts.filter (fun c => c.node.row.grammar.dependency == some .advmod &&
      !c.node.row.grammar.adjunction)).mapM (·.objectId.toOption)
    for (target,edges) in targets do
      let facets := edges.filter (fun edge => edge.governor == target.occurrence && edge.relation == .compound)
      let owners := edges.filter (fun edge => edge.governor == target.occurrence && edge.relation == .nmod)
      let selected := if facets.isEmpty then edges.filter (·.governor == target.occurrence) else facets
      for q in selected do
        let nested := if facets.contains q then owners.flatMap fun owner => edges.filter (·.governor == owner.member.occurrence) else []
        let additional := nested.map (fun edge => qualifies actor q.member.identity edge.member.identity
          ((owners.find? (fun owner => edge.governor == owner.member.occurrence)).map (·.member.identity) |>.getD target.identity))
        let status := active.and ((conduct actor act target.identity q.member.identity).and
          (FactStatus.all (additional ++ manners.map (qualifies actor act target.identity))))
        rows := rows ++ [(kind,act,if manners.isEmpty then q.member.identity else target.identity,status)]
  return rows
#guard (adminRowsNative27 .amended2018 .established official27
  (fun _ _ category => .ofBool (field27 .amended2018 `serveAndAnswer `serveAndAnswer.stateStaff == some category))
  (fun _ _ _ _ => .established) (fun _ _ _ _ => .established)).any
  (fun rows => rows.length == 7 && rows.all (·.2.2.2 == .negated))
#guard (adminRowsNative27 .amended2018 .established organ27
  (fun _ _ category => .ofBool (field27 .amended2018 `accountableAdministration `accountableAdministration.stateOrgan == some category))
  (fun _ _ _ _ => .established) (fun _ _ _ _ => .established)).any
  (fun rows => rows.contains (.purpose,id27 "bureaucracy",id27 "bureaucracy",.established))
#guard (adminRowsNative27 .amended2018 .established organ27
  (fun who polity category => .ofBool (who == organ27 && field27 .amended2018 `accountableAdministration `accountableAdministration.organsState == some polity &&
    field27 .amended2018 `accountableAdministration `accountableAdministration.stateOrgan == some category))
  (fun _ action target facet => if action == id27 "operateStaffSystem" && target == id27 "personnelTrainingAndAssessmentSystem" && facet == id27 "evaluation" then .undetermined else .established)
  (fun _ _ _ _ => .established)).map (fun rows => (rows.filter (·.2.2.2 == .undetermined)).map (·.2)) ==
  some [(id27 "operateStaffSystem",id27 "evaluation",.undetermined)]
#guard (show Option Bool from do
  let db ← (History.registryFor articles27).toOption
  let s ← (db.atEdition (article27.key `accountableAdministration) .amended2018).toOption
  let target := (← (query s `accountableAdministration.staffTarget).toOption).cursor
  let (head,edges) ← target.qualifiedConditionObject.toOption
  return head.identity == id27 "personnelTrainingAndAssessmentSystem" &&
    ((edges.filter (fun q => q.governor == head.occurrence && q.relation == .compound)).map (·.member.identity)) == [id27 "training",id27 "evaluation"] &&
    ((edges.filter (fun q => q.governor == head.occurrence && q.relation == .nmod)).map (·.member.identity)) == [id27 "personnel"] &&
    edges.any (fun q => q.governor != head.occurrence && q.relation == .compound && q.member.identity == id27 "personnelWork")).getD false
#guard (show Option Bool from do
  let db ← (History.registryFor articles27).toOption
  let s ← (db.atEdition (article27.key `accountableAdministration) .amended2018).toOption
  let q ← (query s `accountableAdministration.evaluation).toOption
  let changed := s.record.tree.rows.zipIdx.map fun (r,i) =>
    if i == q.id then {r with grammar.dependency := some .obj} else r
  let tree ← certify changed
  return tree.index.text == s.record.tree.index.text && !validate s s.record.site changed).getD false


-- The old event callback explicitly negates a mismatched appointment; this is
-- different from simply supplying a positive record for an unrelated event.
private def verifiedOathNative27 (record : ObjectId) (publicEvidence : FactStatus) :=
  oathCase27 .established .established .established .established .established
    (FactStatus.ofBool (record == appointment27))
    ((FactStatus.ofBool (record == appointment27)).and publicEvidence)
#guard verifiedOathNative27 appointment27 .established == some (.established,.established,.established)
#guard verifiedOathNative27 appointment27 .undetermined == some (.established,.established,.undetermined)
#guard verifiedOathNative27 otherAppointment27 .established == some (.established,.established,.negated)
#guard (show Option Bool from do
  let db ← (History.registryFor articles27).toOption
  let s ← (db.atEdition (article27.key `constitutionalOath) .amended2018).toOption
  let verb ← (query s `constitutionalOath.perform).toOption
  let mode ← (query s `constitutionalOath.dutyKind).toOption
  let frame ← verb.cursor.predication.toOption
  let modal ← frame.modal
  let [target] ← frame.targets.toOption | none
  let oath ← (query s `constitutionalOath.swearOath).toOption
  guard (modal.id == mode.id && modal.node.row.grammar.dependency == some .aux &&
    frame.modality == some .duty && target.head.id == oath.id)
  let temporal := s.record.tree.rows.map fun r => if r.grammar.dependency == some .advmod then
    {r with grammar.dependency := some .amod} else r
  let auxiliary := s.record.tree.rows.zipIdx.map fun (r,id) => if id == mode.id then
    {r with grammar.dependency := some .advmod} else r
  let t ← certify temporal
  let a ← certify auxiliary
  return t.index.text == s.record.tree.index.text && a.index.text == s.record.tree.index.text &&
    !validate s s.record.site temporal && !validate s s.record.site auxiliary).getD false
#guard (show Option Bool from do
  let db ← (History.registryFor articles27).toOption
  let s ← (db.atEdition (article27.key `serveAndAnswer) .amended2018).toOption
  let q ← (query s `serveAndAnswer.beneficiaries).toOption
  let wrong := s.record.tree.rows.zipIdx.map fun (r,id) => if id == q.id then
    {r with grammar.dependency := some .nmod} else r
  let bad ← certify wrong
  return bad.index.text == s.record.tree.index.text && !validate s s.record.site wrong).getD false


-- Old Article 27 #30: actual six duty rows; the non-coercive purpose row is
-- a separate question and does not alias one of those six obligations.
#guard
  let run := fun actor => adminRowsNative27 .amended2018 .established actor
    (fun who _ kind => FactStatus.ofBool (who == organ27 &&
      field27 .amended2018 `accountableAdministration `accountableAdministration.stateOrgan == some kind))
    (fun _ _ _ _ => .established)
    (fun who act target key =>
      if who != organ27 then .negated
      else if act == id27 "raisePerformance" && key == id27 "continual" then
        if target == id27 "efficiency" then .undetermined else .established
      else if target == id27 "personnelWork" && key == id27 "personnel" && act == id27 "training" then .established else .negated)
  (run official27).any (fun rows => (rows.filter (·.1 == .duty)).length == 6 &&
    (rows.filter (·.1 == .duty)).all (·.2.2.2 == .negated)) &&
  (run organ27).map (fun rows => (rows.filter (·.1 == .duty)).map (·.2.2.2)) ==
    some [.established,.established,.established,.negated,.established,.undetermined]

-- Old #28: actual nested edge belongs to the staff, not to any other child.
#guard (show Option Bool from do
  let db ← (History.registryFor articles27).toOption
  let s ← (db.atEdition (article27.key `accountableAdministration) .amended2018).toOption
  let target := (← (query s `accountableAdministration.staffTarget).toOption).cursor
  let (head,edges) ← target.qualifiedConditionObject.toOption
  let staff ← (query s `accountableAdministration.staff).toOption
  let work ← (query s `accountableAdministration.staffWork).toOption
  return edges.any (fun q => q.governor == staff.id && q.member.occurrence == work.id && q.relation == .compound) &&
    !(edges.any (fun q => q.governor == head.occurrence && q.member.occurrence == work.id))).getD false

-- Old #38 and #39: inspect the exact source subject categories and the five
-- governing predicate occurrences, including the subjectless *object* gap
-- of thematic 服务, not merely the number of resulting observations.
#guard History.supportedEditions.all fun e => (show Option Bool from do
  let db ← (History.registryFor articles27).toOption
  let s ← (db.atEdition (article27.key `serveAndAnswer) e).toOption
  let organ ← (query s `serveAndAnswer.stateOrgan).toOption
  let staff ← (query s `serveAndAnswer.stateStaff).toOption
  let expected ← [organ.cursor,staff.cursor].mapM (·.objectId.toOption)
  let predicates ← [`relyOnPeople,`maintainContact,`listen,`acceptOversight,`servePeople].mapM fun n => do
    let q ← (query s (`serveAndAnswer ++ n)).toOption
    (q.cursor.predicateContentFor none).toOption
  guard (predicates.length == 5)
  let classes ← predicates.mapM fun frame => do
    let subject ← frame.subject
    let cs ← subject.subjectClasses.toOption
    let modal ← frame.modal
    guard (modal.modality == some .duty)
    pure (cs.map (·.category))
  let last ← predicates.getLast?
  let [goal] ← (last.thematicTargets .goal).toOption | none
  let beneficiary ← (query s `serveAndAnswer.beneficiaries).toOption
  return classes.all (· == expected) && last.object.isNone &&
    goal.head.id == beneficiary.id && last.predicate.identity == some (id27 "servePeople")).getD false
#guard History.supportedEditions.all fun e => (show Option Bool from do
  let db ← (History.registryFor articles27).toOption
  let s ← (db.atEdition (article27.key `accountableAdministration) e).toOption
  let verbs ← [`applyPrinciple,`applyResponsibility,`applyStaffSystem,`raisePerformance,`opposition].mapM fun n => do
    let q ← (query s (`accountableAdministration ++ n)).toOption
    q.cursor.predication.toOption
  let last ← verbs.getLast?
  let [target] ← last.targets.toOption | none
  let classHit ← (query s `accountableAdministration.stateOrgan).toOption
  let category ← classHit.cursor.objectId.toOption
  let modalities := verbs.map (·.modality)
  let subjects ← verbs.mapM (fun frame => frame.subject.subjectClasses.toOption)
  return modalities == [some .duty,some .duty,some .duty,some .duty,some .purpose] &&
    subjects.all (fun cs => cs.map (·.category) == [category]) &&
    last.predicate.identity.isNone && target.head.identity == some (id27 "bureaucracy")).getD false

-- Old #24–26 exact legal roles of same appointment evidence, independently
-- of the success status supplied by the test oracle.
#guard (show Option Bool from do
  let db ← (History.registryFor articles27).toOption
  let s ← (db.atEdition (article27.key `constitutionalOath) .amended2018).toOption
  let origin ← (db.atEdition (Education.article19.key `widerEducation) .amended2018).toOption
  let field := fun name => (query s (`constitutionalOath ++ name)).toOption.map (·.cursor)
  let original := fun name => (query origin (`widerEducation ++ name)).toOption.map (·.cursor)
  let state ← field `staffState
  let work ← field `staffWork
  let worker ← field `stateWorker
  let expectedState ← original `staffState
  let expectedWork ← original `publicWork
  let expectedWorker ← original `stateStaff
  let verb ← field `perform
  let frame ← verb.predication.toOption
  let (cls,qualifications) ← frame.subject.qualifiedConditionObject.toOption
  let time ← field `officeMoment
  let taking ← field `takingOffice
  let [target] ← frame.targets.toOption | none
  let (head,docs) ← target.member.qualifiedConditionObject.toOption
  let [document] := docs | none
  let law ← field `statute
  let procedure ← field `procedureSource
  let marker ← field `sourceBasis
  let scope ← marker.parent?
  let (_,legal) ← scope.adposition .obl
  let (basis,edges) ← legal.qualifiedConditionObject.toOption
  let [authority] := edges | none
  let publicity ← field `publicly
  return cls.occurrence == worker.id && worker.objectId.toOption == expectedWorker.objectId.toOption &&
    state.objectId.toOption == expectedState.objectId.toOption && work.objectId.toOption == expectedWork.objectId.toOption &&
    qualifications.any (fun q => q.member.occurrence == work.id && q.relation == .compound) &&
    qualifications.any (fun q => q.member.occurrence == state.id && q.governor == work.id && q.relation == .compound) &&
    time.identity == some (id27 "takingOfficeTime") && taking.identity == some (id27 "takingOffice") &&
    verb.identity == some (id27 "performOath") && head.identity == id27 "swearOath" &&
    document.member.identity == id27 "constitutionForOath" && document.relation == .compound &&
    basis.occurrence == procedure.id && basis.identity == id27 "procedureSource" &&
    authority.member.occurrence == law.id && authority.member.identity == id27 "oathProcedureStatute" &&
    publicity.identity == some (id27 "publicly") && publicity.node.row.grammar.dependency == some .advmod).getD false


-- Local grammar diagnostics, in addition to authoritative source validation.
private def rawGeometry27 (mode : Nat) : Bool := (show Option Bool from do
  let db ← (History.registryFor articles27).toOption
  let e := Edition.amended2018
  let owner := if mode == 0 then `accountableAdministration else if mode == 3 then `serveAndAnswer else `constitutionalOath
  let key := article27.key owner
  let s ← (db.atEdition key e).toOption
  let name := if mode == 0 then `accountableAdministration.evaluation else if mode == 3 then
    `serveAndAnswer.beneficiaries else if mode == 2 then `constitutionalOath.dutyKind else `constitutionalOath.takingOffice
  let field ← (query s name).toOption
  let id ← if mode == 1 then do
    let owner ← field.cursor.parent?
    guard (owner.node.row.grammar.dependency == some .advmod)
    pure owner.id else pure field.id
  let badDep := if mode == 0 then UD.DepRel.obj else if mode == 1 then .amod else if mode == 2 then .advmod else .nmod
  let changed := s.record.tree.rows.zipIdx.map fun (r,j) => if j == id then {r with grammar.dependency := some badDep} else r
  let tree ← certify changed
  guard (tree.index.text == s.record.tree.index.text && !validate s s.record.site changed)
  let override (p : ProvisionId) (epoch : Edition) : Except Failure (CnLaw.Syntax.Static.Record Label Bindings) :=
    if p == key && epoch == e then .ok ⟨s.record.site,tree⟩ else db.record p epoch
  let modified : Registry Edition := {db with record := override}
  let bad ← (modified.atEdition key e).toOption
  if mode == 0 then
    let old ← (query s `accountableAdministration.staffTarget).toOption
    let current ← (query bad `accountableAdministration.staffTarget).toOption
    guard old.cursor.qualifiedConditionObject.toOption.isSome
    return current.cursor.qualifiedConditionObject.toOption.isNone
  if mode == 3 then
    let old ← (query s `serveAndAnswer.servePeople).toOption
    let current ← (query bad `serveAndAnswer.servePeople).toOption
    let prior ← (old.cursor.predicateContentFor none).toOption
    guard (prior.thematicTargets .goal).toOption.isSome
    return ((current.cursor.predicateContentFor none).toOption.bind (fun frame => (frame.thematicTargets .goal).toOption)).isNone
  let old ← (query s `constitutionalOath.perform).toOption
  let current ← (query bad `constitutionalOath.perform).toOption
  if mode == 2 then
    let original ← old.cursor.predication.toOption
    guard (original.modality == some .duty)
    return ((current.cursor.predication.toOption).bind (·.modality)).isNone
  let root ← old.cursor.parent?
  let badRoot ← current.cursor.parent?
  let plan ← (root.predicationAssessment old.cursor).toOption
  guard (plan.inputs.contains `constitutionalOath.stateWorker && plan.inputs.contains `constitutionalOath.takingOffice)
  return (badRoot.predicationAssessment current.cursor).toOption.isNone).getD false
#guard rawGeometry27 0
#guard rawGeometry27 1
#guard rawGeometry27 2
#guard rawGeometry27 3
CNLAW-END-TESTS -/
