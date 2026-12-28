import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«021-HealthAndSports»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«042-LaborAndEmployment»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«044-RetirementAndSupport»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»

/-!
# 宪法第二章：物质帮助、优抚和残疾公民的安排

首句三种情形择一，不设本条之外的年龄、病种或给付数额。相关事业的
发展是国家的另一项职责，不是首句另加的资格条件。第二款三类对象
各自对应一种措施，第三款的「其他」保留列举之外的对象。
法条原字照录；说明采用中性表述。
-/
namespace CnLaw.Semantics.Constitution.MaterialAssistance

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.PrivateProperty (protectListedOwnership)
open CnLaw.Semantics.Constitution.HealthAndSports
open CnLaw.Semantics.Constitution.LaborAndEmployment
open CnLaw.Semantics.Constitution.RetirementAndSupport
open CnLaw.Semantics.Constitution.EthnicRelations

formalized_article article45
  retained_from .enacted1982
  where
  | S materialAssistance source 45 "1"
    -- AI 层级原文：句子｜中华人民共和国公民在年老、疾病或者丧失劳动能力的情况下，有从国家和社会获得物质帮助的权利。
    model rightToAssistance
    | NOUN .nsubj condition citizen  -- AI 层级原文：名词短语｜中华人民共和国公民
      | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as country =>
          { explanation := "按我国公民身份取证。" }
      | NOUN "公民" =>
          use_term protectListedOwnership.citizenTerm =>
            model citizen := protectListedOwnership.citizen =>
              { explanation := "复用公民身份；不把劳动资格等同于国籍。" }
    | ADP .adjunction .advmod  -- AI 层级原文：介词短语·修饰｜在年老、疾病或者丧失劳动能力的情况下
      | ADP "在", { explanation := "引出资格条件。", value := .term materialAssistance.conditions }
      | NOUN .obl  -- AI 层级原文：名词短语｜年老、疾病或者丧失劳动能力的情况
        | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜年老、疾病或者丧失劳动能力的
          | NOUN .any  -- AI 层级原文：名词短语｜年老、疾病或者丧失劳动能力
            | ADJ  -- AI 层级原文：形容词短语｜年老
              | ADJ "年老" =>
                  model oldAge : ObjectId := ⟨"cn.constitution.art45.oldAge"⟩ =>
                  { explanation := "年龄属于本条保护的情形；确切适用标准另核。" }
            | PUNCT "、"
            | NOUN .conj  -- AI 层级原文：名词短语｜疾病
              | NOUN "疾病" =>
                  model illness : ObjectId := ⟨"cn.constitution.art45.illness"⟩ =>
                  { explanation := "疾病是一项独立情形，不要求同时年老。" }
            | CCONJ "或者", { explanation := "三项择一，不要求共同成立。", value := .term materialAssistance.rightToAssistance }
            | VERB .conj  -- AI 层级原文：动词短语｜丧失劳动能力
              | VERB "丧失" =>
                  model lost : ObjectId := ⟨"cn.constitution.art45.lost"⟩ =>
                    { explanation := "本项核劳动能力丧失，而非仅处于失业。" }
              | NOUN .obj  -- AI 层级原文：名词短语｜劳动能力
                | NOUN "劳动" .nmod =>
                    use_term laborRights.laborTerm as labor =>
                      { explanation := "沿用第四十二条劳动概念。" }
                | NOUN "能力" => model ability := capableLabor.capacity => { explanation := "沿用第四十二条劳动能力。" }
          | PART "的", { explanation := "三种情形择一。", value := .term materialAssistance.conditions }
        | NOUN "情况" =>
            model conditions : ObjectId := ⟨"cn.constitution.art45.conditions"⟩ =>
              { explanation := "三类状态构成首项给付权的适用条件。" }
      | ADP "下" .«case», { explanation := "条件范围止于此。", value := .term materialAssistance.conditions }
    | PUNCT "，"
    | VERB  -- AI 层级原文：动词短语｜有从国家和社会获得物质帮助的权利
      | VERB "有" =>
          model ascription : NormativeAscription := .ascribes =>
            { explanation := "确认获得物质帮助的权利，不等于已获给付。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜从国家和社会获得物质帮助的权利
        | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜从国家和社会获得物质帮助的
          | VERB  -- AI 层级原文：动词短语｜从国家和社会获得物质帮助
            | ADP .adjunction .advmod  -- AI 层级原文：介词短语·修饰｜从国家和社会
              | ADP "从" => model providerRole : ArgumentStructure.ThetaRole := .source => { explanation := "引出物质帮助来源。" }
              | NOUN .obl  -- AI 层级原文：名词短语｜国家和社会
                | NOUN "国家" => use_term protectionAndRelations.stateActorTerm as providerState =>
                    { explanation := "国家作为所列责任或保障来源之一。" }
                | CCONJ "和", { explanation := "国家和社会都是帮助来源。", value := .term materialAssistance.receive }
                | NOUN "社会" .conj =>
                    model providerSociety := protectRetiredLife.society =>
                      { explanation := "社会作为另一来源，不预先指定某一社会组织或给付数额。" }
            | VERB "获得" =>
                model receive : ObjectId := ⟨"cn.constitution.art45.receive"⟩ =>
                  { explanation := "记载可以从所列来源获得帮助。" }
            | NOUN .obj export_term materialAssistanceTerm  -- AI 层级原文：名词短语｜物质帮助
              | NOUN "物质" .nmod =>
                  model material : ObjectId := ⟨"cn.constitution.art45.material"⟩ =>
                    { explanation := "限定帮助的内容。" }
              | NOUN "帮助" =>
                  model assistance : ObjectId := ⟨"cn.constitution.art45.assistance"⟩ =>
                    { explanation := "物质帮助是权利客体，本条未列具体金额和方式。" }
          | PART "的", { explanation := "获得物质帮助是权利内容。", value := .term materialAssistance.entitlement }
        | NOUN "权利" =>
            model entitlement : NKind := .right =>
              { explanation := "以法定情形和公民身份为前提。" }
    | PUNCT "。"
  | S developAssistanceSystems source 45 "1"
    -- AI 层级原文：句子｜国家发展为公民享受这些权利所需要的社会保险、社会救济和医疗卫生事业。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜国家
      | NOUN "国家" => use_term protectionAndRelations.stateActorTerm as stateActor =>
          { explanation := "国家是本句的规范主体，不由此指定具体实施机关。" }
    | VERB as developmentRule  -- AI 层级原文：动词短语｜发展为公民享受这些权利所需要的社会保险、社会救济和医疗卫生事业
      | VERB "发展" =>
          model development : NKind := .duty =>
            { explanation := "国家发展三项保障事业，区别给付权的取得条件。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜为公民享受这些权利所需要的社会保险、社会救济和医疗卫生事业
        | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜为公民享受这些权利所需要的
          | ADP .adjunction .advmod  -- AI 层级原文：介词短语·修饰｜为公民享受这些权利
            | ADP "为", { explanation := "三项事业的共同目的。" }
            | S .advcl as enjoyFrame  -- AI 层级原文：从句｜公民享受这些权利
              | NOUN "公民" .nsubj =>
                  use_term protectListedOwnership.citizenTerm =>
                    model recipient := protectListedOwnership.citizen =>
                      { explanation := "复用公民身份；不把劳动资格等同于国籍。" }
              | VERB  -- AI 层级原文：动词短语｜享受这些权利
                | VERB "享受" =>
                    model enjoy : ObjectId := ⟨"cn.constitution.art45.enjoy"⟩ =>
                      { explanation := "以公民能够享受权利为目标。" }
                | NOUN .obj  -- AI 层级原文：名词短语｜这些权利
                  | DET "这些" .det, { explanation := "回指前句权利。" }
                  | NOUN "权利" =>
                      model supportedRight := materialAssistance.assistance =>
                        { explanation := "承接首句物质帮助的权利。" }
          | PART "所", { explanation := "连接需要与事业。" }
          | VERB "需要" =>
              model needed : ObjectId := ⟨"cn.constitution.art45.needed"⟩ =>
                { explanation := "三项事业共同服务于实现该项权利。" }
          | PART "的" .case, { explanation := "修饰全部三项事业。" }
          , { description := "三项事业均受共同需要关系限定。", adjunctDistribution := .distributive }
        | NOUN  -- AI 层级原文：名词短语｜社会保险、社会救济和医疗卫生事业
          | NOUN "社会保险" export_term socialInsuranceTerm =>
              model insurance : ObjectId := ⟨"cn.constitution.art45.insurance"⟩ =>
                { explanation := "社会保险是一项独立事业，不能与社会救济相互替代。" }
          | PUNCT "、"
          | NOUN "社会救济" .conj export_term socialReliefTerm =>
              model relief : ObjectId := ⟨"cn.constitution.art45.relief"⟩ =>
                { explanation := "社会救济是另一项事业，不被社会保险吸收。" }
          | CCONJ "和", { explanation := "并列第三项事业。" }
          | NOUN .conj use_term promotePublicHealth.healthServicesTerm  -- AI 层级原文：名词短语｜医疗卫生事业
            | NOUN .compound  -- AI 层级原文：名词短语｜医疗卫生
              | NOUN "医疗" =>
                  model medicalCare := promotePublicHealth.serviceCare => { explanation := "沿用医疗方面。" }
              | NOUN "卫生" .conj =>
                  model medicalHygiene := promotePublicHealth.serviceHygiene => { explanation := "沿用卫生方面。" }
            | NOUN "事业" =>
                model medical := promotePublicHealth.healthServices =>
                  { explanation := "医疗卫生事业整体承接第二十一条。" }
    | PUNCT "。"
  | S servicesForMilitaryFamilies source 45 "2"
    -- AI 层级原文：句子｜国家和社会保障残废军人的生活，抚恤烈士家属，优待军人家属。
    | NOUN .nsubj as serviceProviders  -- AI 层级原文：名词短语｜国家和社会
      | NOUN "国家" => use_term protectionAndRelations.stateActorTerm as supporterState =>
          { explanation := "国家作为所列责任或保障来源之一。" }
      | CCONJ "和", { explanation := "两方共同对应三项职责。" }
      | NOUN "社会" .conj =>
          model supporterSociety := protectRetiredLife.society =>
            { explanation := "社会作为另一来源，不预先指定某一社会组织或给付数额。" }
    | VERB as services model serviceDuty : NKind := .duty  -- AI 层级原文：动词短语｜保障残废军人的生活，抚恤烈士家属，优待军人家属
      | VERB  -- AI 层级原文：动词短语｜保障残废军人的生活
        | VERB "保障" =>
            model support : ObjectId := ⟨"cn.constitution.art45.support"⟩ =>
              { explanation := "保障相应群体生活。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜残废军人的生活
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜残废军人的
            | NOUN "残废军人" =>
                model disabledServiceMember : ObjectId := ⟨"cn.constitution.art45.disabledServiceMember"⟩ =>
                  { explanation := "法条原文。此处指相关有残疾的军人，不由本条认定具体资格。" }
            | PART "的" .case, { explanation := "保障对象是该类人员的生活。" }
          | NOUN "生活" =>
              model livelihood : ObjectId := ⟨"cn.constitution.art45.livelihood"⟩ =>
                { explanation := "生活是保障的对象，不在本句给出定额。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜抚恤烈士家属
        | VERB "抚恤" =>
            model bereavementSupport : ObjectId := ⟨"cn.constitution.art45.bereavementSupport"⟩ =>
              { explanation := "抚恤这一措施单独指向烈士家属。" }
        | NOUN "烈士家属" .obj =>
            model martyrFamily : ObjectId := ⟨"cn.constitution.art45.martyrFamily"⟩ =>
              { explanation := "资格须依法核定，不以军人家属身份直接替代。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜优待军人家属
        | VERB "优待" =>
            model preferentialCare : ObjectId := ⟨"cn.constitution.art45.preferentialCare"⟩ =>
              { explanation := "本项是对军人家属的优待。" }
        | NOUN "军人家属" .obj =>
            model serviceFamily : ObjectId := ⟨"cn.constitution.art45.serviceFamily"⟩ =>
              { explanation := "与前一项的烈士家属区分，不假定互斥。" }
    | PUNCT "。"
  | S disabilitySupport source 45 "3"
    -- AI 层级原文：句子｜国家和社会帮助安排盲、聋、哑和其他有残疾的公民的劳动、生活和教育。
    | NOUN  -- AI 层级原文：名词短语｜国家和社会
      | NOUN "国家" => use_term protectionAndRelations.stateActorTerm as supporterState =>
          { explanation := "国家作为所列责任或保障来源之一。" }
      | CCONJ "和", { explanation := "两方均承担帮助职责。", value := .term disabilitySupport.assistance }
      | NOUN "社会" .conj =>
          model supporterSociety := protectRetiredLife.society =>
            { explanation := "社会作为另一来源，不预先指定某一社会组织或给付数额。" }
    | VERB model arrangementRule :=
        (disabilitySupport.assistance, disabilitySupport.supporterState,
         disabilitySupport.supporterSociety, disabilitySupport.areas)
      -- AI 层级原文：动词短语｜帮助安排盲、聋、哑和其他有残疾的公民的劳动、生活和教育
      | VERB "帮助" =>
          model assistance : NKind := .duty =>
            { explanation := "提供安排上的帮助，不替当事人决定职业、学习或居住。" }
      | VERB "安排" =>
          model arrange : ObjectId := ⟨"cn.constitution.art45.arrange"⟩ =>
            { explanation := "三项帮助分别作用于劳动、生活与教育。" }
      | NOUN  -- AI 层级原文：名词短语｜盲、聋、哑和其他有残疾的公民的劳动、生活和教育
        | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜盲、聋、哑和其他有残疾的公民的
          | NOUN  -- AI 层级原文：名词短语｜盲、聋、哑和其他有残疾的公民
            | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜盲、聋、哑和其他有残疾的
              | NOUN .any as disabilities condition  -- AI 层级原文：名词短语｜盲、聋、哑和其他有残疾
                | NOUN "盲" =>
                    model visualDisability : ObjectId := ⟨"cn.constitution.art45.visualDisability"⟩ =>
                      { explanation := "法条原字；表示视觉方面的残疾。" }
                | PUNCT "、"
                | NOUN "聋" .conj =>
                    model hearingDisability : ObjectId := ⟨"cn.constitution.art45.hearingDisability"⟩ =>
                      { explanation := "法条原字；表示听觉方面的残疾。" }
                | PUNCT "、"
                | NOUN "哑" .conj =>
                    model speechDisability : ObjectId := ⟨"cn.constitution.art45.speechDisability"⟩ =>
                      { explanation := "法条原字；表示言语方面的残疾。" }
                | CCONJ "和", { explanation := "并列列举与其他残疾。", value := .term disabilitySupport.beneficiary }
                | VERB .conj condition otherDisability  -- AI 层级原文：动词短语｜其他有残疾
                  | DET "其他",
                    { explanation := "仅指列举之外的残疾。", value := .term disabilitySupport.otherDisability }
                  | VERB "有" =>
                      model has : ObjectId := ⟨"cn.constitution.art45.has"⟩ =>
                        { explanation := "核同一公民的残疾证据。" }
                  | NOUN "残疾" =>
                      model otherDisability : ObjectId := ⟨"cn.constitution.art45.otherDisability"⟩ =>
                        { explanation := "其他残疾独立纳入，不取决于是否属于列举三类。" }
              | PART "的", { explanation := "修饰公民。", value := .term disabilitySupport.beneficiary }
            | NOUN condition  -- AI 层级原文：名词短语｜公民
              | NOUN "公民" =>
                  use_term protectListedOwnership.citizenTerm =>
                    model beneficiary := protectListedOwnership.citizen =>
                      { explanation := "复用公民身份；不把劳动资格等同于国籍。" }
          | PART "的", { explanation := "以下三项共用受助对象。", value := .term disabilitySupport.arrange }
        | NOUN as areas  -- AI 层级原文：名词短语｜劳动、生活和教育
          | NOUN "劳动" =>
              use_term laborRights.laborTerm as labor =>
                { explanation := "帮助安排劳动，复用第四十二条。" }
          | PUNCT "、"
          | NOUN "生活" =>
              model life : ObjectId := ⟨"cn.constitution.art45.life"⟩ =>
                { explanation := "帮助安排生活是另一项。" }
          | CCONJ "和", { explanation := "教育与劳动、生活并列。", value := .term disabilitySupport.arrange }
          | NOUN "教育" =>
              model education : ObjectId := ⟨"cn.constitution.art45.education"⟩ =>
                { explanation := "帮助安排教育与劳动和生活并列。" }
      , { formalization := fun node =>
          model arrangementsAt :=
            (fun (event person : ObjectId) scope citizenship disability helped =>
              (fun (_, stateActor, society, targets) =>
                (fun (due : FactStatus) =>
                  targets.map fun target =>
                    (target, Observation.independentReports (event, person) due
                      ((Sum.inl stateActor : Sum ObjectId ObjectId), arrange, target) helped
                      ((Sum.inr society : Sum ObjectId ObjectId), arrange, target) helped))
                  (arrangementRule.activeStatus
                    (scope, (fun key => Observation.inOccurrence (event, person) (has, key) disability),
                     Observation.read (person, beneficiary) citizenship))) arrangementRule.effect) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.MaterialAssistance

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Query.SourceQueries.PredicateCases
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«045-MaterialAssistance»
import CnLawNational.N.Constitution.S001.Part001

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.MaterialAssistance

private def sentences := article45.reviewProjection.get.sentences
private def national := CnLawNational.N.Constitution.S001.i_105.rules ++
  CnLawNational.N.Constitution.S001.i_106.rules ++ CnLawNational.N.Constitution.S001.i_107.rules
private def right := materialAssistance.model.expected.rightToAssistance
private def systems := developAssistanceSystems.developmentRule
private def arrangements := disabilitySupport.model.expected.arrangementRule

#guard sentences.length == 24
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.map (·.source.quotation)).eraseDups == national.map (·.quote)
#guard national.map (·.kind) == right.effect.positions.map (·.modality.value) ++
  systems.modality?.toList ++ [servicesForMilitaryFamilies.serviceDuty, arrangements.effect.1]
#guard right.effect.positions.any (fun position => position.contents.any (fun content =>
  content.membersAt? .obj == developAssistanceSystems.enjoyFrame.membersAt? .obj))
#guard (systems.membersAt? .obj).any (fun members => members.eraseDups.length == 3)
#guard materialAssistance.oldAge.key == "cn.constitution.art45.oldAge"
#guard servicesForMilitaryFamilies.martyrFamily.key == "cn.constitution.art45.martyrFamily"

private def one (id : ObjectId) (status : FactStatus := .established) : ObjectId → FactStatus :=
  fun k => if k == id then status else .negated
private def claim (condition : ObjectId) (eligibility citizen : FactStatus) : FactStatus :=
  right.activeStatus (.established, fun k =>
    if k == materialAssistance.citizen then citizen else one condition eligibility k)

-- Missing observations remain linked to the actual rule. A resolved
-- disjunction does not ask for evidence of its unused branches.
open CnLaw.Organization in
#guard
  let states : List FactStatus := [.negated, .established, .undetermined]
  states.all fun c => states.all fun age => states.all fun sick => states.all fun loss =>
    let observe := fun k =>
      if k == materialAssistance.citizen then c
      else if k == materialAssistance.oldAge then age
      else if k == materialAssistance.illness then sick
      else if k == materialAssistance.lost then loss else .undetermined
    let expected := c.and (age.or (sick.or loss))
    (materialAssistance.syntax.queryRule materialAssistance.model
      (clause_field materialAssistance.model.Shape.rightToAssistance)
      .established observe).toOption.any fun answer =>
        answer.status == expected &&
        answer.established?.isSome == (expected == .established) &&
        answer.pending.isEmpty == (expected != .undetermined) &&
        answer.observations == [(`citizen, c), (`oldAge, age), (`illness, sick), (`lost, loss)] &&
        answer.pending == (if expected != .undetermined then [] else
          (if c == .undetermined then [`citizen] else []) ++
          (if age.or (sick.or loss) != .undetermined then [] else
            [(`oldAge, age), (`illness, sick), (`lost, loss)].filterMap fun (key, state) =>
              if state == .undetermined then some key else none))

-- The candidate belongs to the supplied instance. Scope and exception
-- uncertainty are not missing observations on the qualification leaves.
open CnLaw.Organization in
#guard
  let selected := materialAssistance.model
  let observed : ObjectId → FactStatus := fun _ => .established
  let effect := { right.effect with positions := right.effect.positions.map (fun position =>
    { position with modality := { position.modality with value := .permission, meaning := some (.modality .permission) } }) }
  let modified := { right with effect := effect, blocked := fun _ => .undetermined }
  let alternative := { selected with expected := { selected.expected with rightToAssistance := modified } }
  (materialAssistance.syntax.queryRule alternative
    (clause_field materialAssistance.model.Shape.rightToAssistance) .established observed).toOption.any fun answer =>
      answer.candidate.expected.positions.map (·.modality.value) == [.permission] && answer.status == .undetermined &&
      answer.exception == .undetermined && answer.pending.isEmpty && answer.established?.isNone

#guard
  let selected := materialAssistance.model
  let inconsistent := { right with applies := fun _ => .negated }
  let changed := { selected with expected := { selected.expected with rightToAssistance := inconsistent } }
  match materialAssistance.syntax.queryRule changed
    (clause_field materialAssistance.model.Shape.rightToAssistance)
    .established (fun (_ : ObjectId) => FactStatus.established) with
  | .error .incompatibleEffects => true
  | _ => false


-- The same missing qualification is reportable only while this reading applies.
#guard (materialAssistance.retainedBinding .enacted1982).any fun binding =>
  let context := (⟨binding.model.reading, fun _ _ _ => true, fun _ _ _ _ => true,
    fun actual _ (facts : ObjectId → FactStatus) =>
      (materialAssistance.syntax.queryRule { binding.model with expected := actual }
        (clause_field materialAssistance.model.Shape.rightToAssistance)
        .established facts).toOption⟩ :
      Terminology.QueryContext materialAssistance.model.Shape (ObjectId → FactStatus) Nat _)
  let ask := fun day => binding.queryUseAt context article45.sourceWindow TemporalValidity.dateClock day
    (fun k => if k == materialAssistance.citizen then .established else .undetermined)
  (ask 19821203).isNone && (ask 19880412).isNone &&
    (ask 19821204).any fun answer =>
      answer.candidate.reading.source == binding.model.reading.source &&
      (answer.conditions? binding.model materialAssistance.syntax).isSome &&
      (materialAssistance.retainedBinding .amended1988).any (fun other =>
        other.model.reading.source.quotation == binding.model.reading.source.quotation &&
        (answer.conditions? other.model materialAssistance.syntax).isNone) &&
      ({ answer with path := ⟨[999]⟩ }.conditions? binding.model materialAssistance.syntax).isNone &&
      answer.status == .undetermined && answer.pending == [`oldAge, `illness, `lost]

-- Independent positional check against the same source subtree. Identity
-- and a qualifying circumstance must refer to the same observation.
private def possibilities : List FactStatus := [.negated, .established, .undetermined]
#guard (materialAssistance.syntax.fieldOccurrence? ``materialAssistance.rightToAssistance).any fun (_, part) =>
  (part.compileTuple `citizen [`oldAge, `illness, `lost]).toOption.any fun plan =>
    possibilities.all fun c => possibilities.all fun age =>
      possibilities.all fun sick => possibilities.all fun loss =>
        let observe := fun k =>
          if k == materialAssistance.citizen then c
          else if k == materialAssistance.oldAge then age
          else if k == materialAssistance.illness then sick
          else if k == materialAssistance.lost then loss else .undetermined
        let result := right.activeStatus (.established, observe)
        result == plan.evaluate (c, age, sick, loss) &&
          result == c.and (age.or (sick.or loss))

#guard [materialAssistance.oldAge, materialAssistance.illness, materialAssistance.lost].all (fun reason =>
  claim reason .established .established == .established &&
  claim reason .negated .established == .negated &&
  claim reason .undetermined .established == .undetermined &&
  claim reason .established .undetermined == .undetermined)
#guard claim materialAssistance.ability .established .established == .negated
private def systemsApplicability (scope : FactStatus) (actor : ObjectId → FactStatus) :=
  (developAssistanceSystems.developmentRule.query.evaluate (⟨fun frame _ => scope.and
    ((frame.subjectBinding?.bind (·.value)).map actor |>.getD .undetermined),
    fun _ _ _ => .undetermined⟩ : PredicateQualificationCase)).toOption.map (fun rows =>
      rows.flatMap fun row => row.2.map (·.applicability))
#guard systemsApplicability .established (fun who =>
  if who == CnLaw.Semantics.Constitution.RetirementAndSupport.protectRetiredLife.society then .established else .undetermined) == some [.undetermined,.undetermined,.undetermined]
#guard systemsApplicability .established (fun who =>
  .ofBool (who == CnLaw.Semantics.Constitution.GeneralPrinciple.stateNature.subject)) == some [.established,.established,.established]
#guard systemsApplicability .established (fun _ => .established) == some [.established,.established,.established]
#guard systemsApplicability .established (fun _ => .undetermined) == some [.undetermined,.undetermined,.undetermined]

-- Independent test oracle: a directly attached possessor is the
-- recipient of the supported property; otherwise the target is the recipient.
private def serviceRecipient (frame : SourcePredicateFrame)
    (member : SourceBinding (Option CnLaw.Objects.ObjectId)) :
    Option (CnLaw.Objects.ObjectId × Option CnLaw.Objects.ObjectId) := do
  let target ← member.value
  let nominal ← frame.qualifiedObject?
  guard (nominal.headBinding.source == member.source && nominal.head == target)
  match nominal.directQualifications with
  | [] => some (target, none)
  | [edge] =>
    if edge.role == .nmod then some (edge.modifier.value, some target) else none
  | _ => none

private def serviceAssessment (scope : FactStatus) (eligible : CnLaw.Objects.ObjectId → FactStatus)
    (performed : CnLaw.Objects.ObjectId → CnLaw.Objects.ObjectId → CnLaw.Objects.ObjectId →
      Option CnLaw.Objects.ObjectId → FactStatus) :=
  (servicesForMilitaryFamilies.services.query.evaluate
    (⟨.dependency .obj,
      fun frame member => match serviceRecipient frame member with
        | some (recipient, _) => scope.and (eligible recipient)
        | none => .undetermined,
      fun frame provider member =>
        match frame.predicate, provider.value, serviceRecipient frame member with
        | some action, some who, some (recipient, target) => performed who action recipient target
        | _, _, _ => .undetermined⟩ : PredicateParticipationCase)).toOption

private def supports (scope : FactStatus) (eligible : CnLaw.Objects.ObjectId → FactStatus) :=
  ((serviceAssessment scope eligible (fun _ _ _ _ => .undetermined)).map fun rows =>
    rows.flatMap fun (frame, members) =>
      members.filterMap fun member => frame.predicate.map (fun action => (action, member.applicability))).getD []
#guard (supports .established (one servicesForMilitaryFamilies.disabledServiceMember)).map Prod.snd ==
  [.established, .negated, .negated]
#guard (supports .established (one servicesForMilitaryFamilies.martyrFamily)).map Prod.snd ==
  [.negated, .established, .negated]
#guard (supports .established (one servicesForMilitaryFamilies.serviceFamily .undetermined)).map Prod.snd ==
  [.negated, .negated, .undetermined]

#guard arrangements.effect.2.2.2.eraseDups.length == 3
#guard (disabilitySupport.syntax.fieldOccurrence? ``disabilitySupport.arrangementRule).any fun (_, part) =>
  (part.compileTuple `visualDisability
    [`hearingDisability, `speechDisability, `otherDisability, `beneficiary]).toOption.any fun plan =>
    let statuses := [FactStatus.established, .negated, .undetermined]
    statuses.all fun citizen => statuses.all fun visual => statuses.all fun hearing =>
      statuses.all fun speech => statuses.all fun other =>
        let read := fun k =>
          if k == disabilitySupport.visualDisability then visual
          else if k == disabilitySupport.hearingDisability then hearing
          else if k == disabilitySupport.speechDisability then speech
          else if k == disabilitySupport.otherDisability then other else .undetermined
        let result := arrangements.activeStatus (.established, read, citizen)
        result == plan.evaluate (visual, hearing, speech, other, citizen) &&
          result == citizen.and (visual.or (hearing.or (speech.or other)))
#guard [disabilitySupport.visualDisability, disabilitySupport.hearingDisability,
    disabilitySupport.speechDisability, disabilitySupport.otherDisability].all (fun reason =>
  arrangements.activeStatus
    (.established, one reason .established, .established) == .established)
#guard arrangements.activeStatus
  (.established, (fun _ => .undetermined), .established) == .undetermined
#guard arrangements.activeStatus (.established, one disabilitySupport.beneficiary, .established) == .negated

#guard materialAssistance.termEntries.get.any (fun r => r.spelling == "物质帮助" && r.declaresTerm)
#guard developAssistanceSystems.termEntries.get.any (fun r => r.spelling == "社会保险" && r.declaresTerm)
#guard developAssistanceSystems.termEntries.get.any (fun r => r.spelling == "社会救济" && r.declaresTerm)
#print axioms materialAssistance.rightToAssistance

#guard (sentences.filter (·.source.provision.paragraph == "1")).length == 12
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 6
#guard (sentences.filter (·.source.provision.paragraph == "3")).length == 6
private def spanText (row : SentenceProjection) (span : Nat × Nat) : String :=
  ((row.source.quotation.drop span.1).take (span.2 - span.1)).toString
#guard (sentences.filter (·.source.quotation.startsWith "中华人民共和国公民")).all fun row =>
  row.tree.constituentSpans.any fun condition =>
    spanText row condition.span == "在年老、疾病或者丧失劳动能力的情况下" &&
    row.tree.constituentSpans.any (fun entitlement =>
      spanText row entitlement.span == "有从国家和社会获得物质帮助的权利" &&
        entitlement.parent == condition.parent)

open CnLaw.Semantics.Constitution
open LaborAndEmployment RetirementAndSupport HealthAndSports
#guard sentences.all fun row =>
  let p := row.source.provision
  let groups := row.tree.subtrees.map fun n => n.children.map (String.join ∘ Tree.tokens)
  match p.paragraph with
  | "1" => if row.source.quotation.startsWith "国家发展" then
      groups.contains ["为公民享受这些权利所需要的", "社会保险、社会救济和医疗卫生事业"] &&
      groups.contains ["医疗卫生", "事业"]
    else groups.contains ["年老", "、", "疾病", "或者", "丧失劳动能力"] &&
      groups.contains ["从国家和社会", "获得", "物质帮助"] &&
      groups.contains ["从国家和社会获得物质帮助的", "权利"]
  | "2" => groups.contains ["保障残废军人的生活", "，", "抚恤烈士家属", "，", "优待军人家属"]
  | "3" => groups.contains ["盲、聋、哑和其他有残疾的公民的", "劳动、生活和教育"] &&
      groups.contains ["其他", "有", "残疾"]
  | _ => false
#guard developAssistanceSystems.termEntries.get.any fun t =>
  !t.declaresTerm && t.term == promotePublicHealth.healthServicesTerm && t.spelling == "医疗卫生事业"
#guard [materialAssistance.termEntries.get, disabilitySupport.termEntries.get].all fun terms =>
  terms.any fun t => !t.declaresTerm && t.term == laborRights.laborTerm && t.spelling == "劳动"

private def case45 : ObjectId := ⟨"case"⟩
private def citizen45 : ObjectId := ⟨"person"⟩
private def facts45 : List FactStatus := [.established, .negated, .undetermined]
private def from45 (provider : Sum ObjectId ObjectId) : FactStatus :=
  match provider with
  | .inl g => if g == GeneralPrinciple.stateNature.subject then .established else .undetermined
  | .inr s => if s == protectRetiredLife.society then .negated else .undetermined

open materialAssistance (citizen oldAge illness lost)
private def eligibility45 (e who : ObjectId) (age sick unable : FactStatus) : SourceConditionEvidence :=
  ⟨fun source => match source.content with
    | .nominal nominal =>
      if source.role == .nsubj && source.binding.value == citizen && who == citizen45 &&
        nominal.head == citizen && nominal.qualifiers == [materialAssistance.country]
      then .established
      else if source.role == .obl && source.binding.value == illness && e == case45 && who == citizen45 then sick
      else .undetermined
    | .predicate pred =>
      if source.role != .obl || e != case45 || who != citizen45 then .undetermined
      else if pred.predicate == some oldAge then age
      else if pred.predicate == some lost && pred.qualifiedObject?.any (fun nominal =>
        nominal.head == capableLabor.capacity && nominal.qualifiers == [laborRights.labor]) then unable
      else .undetermined
    | .atomic =>
      if source.role == .obl && e == case45 && who == citizen45 && source.binding.value == illness then sick
      else .undetermined⟩
private def receipts45 (e who : ObjectId) (content : SourcePredicateFrame)
    (member : SourceBinding (Option ObjectId)) : FactStatus :=
  if e != case45 || who != citizen45 || content.predicate != some materialAssistance.receive ||
    !content.qualifiedObject?.any (fun nominal => nominal.head == materialAssistance.assistance &&
      nominal.qualifiers == [materialAssistance.material]) then .undetermined
  else if member.value == some materialAssistance.providerState then .established
  else if member.value == some materialAssistance.providerSociety then .negated
  else .undetermined
private def query45 (e who : ObjectId) (age sick unable : FactStatus) :
    Except ConditionError (FactStatus × List (NKind × List (List NormativeMemberReport))) :=
  materialAssistance.rightToAssistance.query.evaluate (NormativeMemberCase.mk .established
    (eligibility45 e who age sick unable) (.thematic .source)
    (fun _ content member => receipts45 e who content member))
private def receiptReport45 (status state society : FactStatus) :
    Option (FactStatus × List (NKind × List (List (Option ObjectId × FactStatus)))) :=
  some (status, [(.right, [[(some materialAssistance.providerState, state),
    (some materialAssistance.providerSociety, society)]])])
private def results45 (e who : ObjectId) (age sick unable : FactStatus) :
    Option (FactStatus × List (NKind × List (List (Option ObjectId × FactStatus)))) :=
  (query45 e who age sick unable).toOption.map (fun (scope, positions) =>
    (scope, positions.map (fun (position : NKind × List (List NormativeMemberReport)) =>
      (position.1, position.2.map (List.map (fun report : NormativeMemberReport => (report.member.value, report.status)))))))
#guard facts45.all fun a => facts45.all fun b => facts45.all fun c =>
  results45 case45 citizen45 a b c == receiptReport45 (a.or (b.or c)) .established .negated
#guard [(case45,case45),(citizen45,citizen45)].all fun (e,p) =>
  results45 e p .established .established .established ==
    receiptReport45 .undetermined .undetermined .undetermined

open developAssistanceSystems (insurance relief)
#guard systems.membersAt? .obj == some [insurance, relief, promotePublicHealth.healthServices]
#guard developAssistanceSystems.enjoyFrame.subjectBinding?.bind (·.value) == some citizen
#guard developAssistanceSystems.enjoyFrame.predicate == some developAssistanceSystems.enjoy
#guard developAssistanceSystems.enjoyFrame.membersAt? .obj == some [materialAssistance.assistance]
-- Each of the three actual object members shares the very same needed
-- qualification and nested purpose clause; case observations stay separate.
#guard [case45,citizen45].all fun e =>
  let reports := developAssistanceSystems.developmentRule.query.evaluate (⟨fun frame _ =>
    (frame.subjectBinding?.bind (·.value)).map (fun g => from45 (.inl g)) |>.getD .undetermined,
    fun frame subject q =>
      let enjoy := developAssistanceSystems.enjoyFrame
      if e != case45 || frame.modality? != some .duty || subject.value != some developAssistanceSystems.stateActor ||
        q.predicate.predicate != some developAssistanceSystems.needed || q.role != .acl ||
        !(q.predicate.arguments.any fun argument => argument.role == .advmod &&
          enjoy.source.take argument.source.depth == argument.source && enjoy.source != argument.source) ||
        enjoy.subjectBinding?.bind (·.value) != some citizen || enjoy.predicate != some developAssistanceSystems.enjoy ||
        enjoy.membersAt? .obj != some [materialAssistance.assistance] then .undetermined
      else if q.target.value == some insurance then .established
      else if q.target.value == some relief then .negated else .undetermined⟩ : PredicateQualificationCase)
  reports.toOption.any (fun rows =>
    let flat := rows.flatMap (·.2)
    (flat.map (·.qualification.predicate.source)).eraseDups.length == 1 &&
    flat.map (fun q => (q.qualification.target.value,q.applicability,q.participants.map (·.status))) ==
      [(some insurance,.established,[if e == case45 then .established else .undetermined]),
       (some relief,.established,[if e == case45 then .negated else .undetermined]),
       (some promotePublicHealth.healthServices,.established,[.undetermined])])

open servicesForMilitaryFamilies (support disabledServiceMember livelihood bereavementSupport martyrFamily
  preferentialCare serviceFamily)
#guard servicesForMilitaryFamilies.services.filterMap (fun frame => do
  let action ← frame.predicate
  let [member] ← frame.membersFor? (.dependency .obj) | none
  let (recipient, target) ← serviceRecipient frame member
  return (action, recipient, target)) ==
  [(support,disabledServiceMember,some livelihood),(bereavementSupport,martyrFamily,none),
   (preferentialCare,serviceFamily,none)]
#guard [disabledServiceMember, martyrFamily, serviceFamily].eraseDups.length == 3 &&
  [support, bereavementSupport, preferentialCare].eraseDups.length == 3
#guard servicesForMilitaryFamilies.services.length == 3 &&
  servicesForMilitaryFamilies.services.all (fun frame =>
    (frame.subjectBindings?.bind (List.mapM (·.value))) ==
      some [servicesForMilitaryFamilies.supporterState, servicesForMilitaryFamilies.supporterSociety] &&
    frame.subjectBinding?.isNone)

-- Independent case evidence stays indexed by the actual event/person/
-- provider/target; applicability and performed actions are separate.
private def assessServicesAt (event person : CnLaw.Objects.ObjectId) (scope : FactStatus)
    (eligible : CnLaw.Objects.ObjectId → CnLaw.Objects.ObjectId → CnLaw.Objects.ObjectId → FactStatus)
    (performed : CnLaw.Objects.ObjectId → CnLaw.Objects.ObjectId → CnLaw.Objects.ObjectId →
      CnLaw.Objects.ObjectId → CnLaw.Objects.ObjectId → Option CnLaw.Objects.ObjectId → FactStatus) :=
  ((serviceAssessment scope (eligible event person) (performed event person)).map fun rows =>
    rows.flatMap fun (frame, members) =>
      members.filterMap fun member => do
        let action ← frame.predicate
        let participants ← member.participants.mapM fun report => do
          let id ← report.member.value
          return (id, report.status)
        return (action, member.applicability, participants)).getD []

#guard assessServicesAt case45 citizen45 .established
  (fun e p group => if e == case45 && p == citizen45 then one martyrFamily .established group else .undetermined)
  (fun e p provider act group target => if e == case45 && p == citizen45 &&
    act == bereavementSupport && group == martyrFamily && target.isNone then
      if provider == servicesForMilitaryFamilies.supporterState then .established
      else if provider == servicesForMilitaryFamilies.supporterSociety then .negated else .undetermined
    else .undetermined) ==
  [(support,.negated,[(servicesForMilitaryFamilies.supporterState,.undetermined),
                     (servicesForMilitaryFamilies.supporterSociety,.undetermined)]),
   (bereavementSupport,.established,[(servicesForMilitaryFamilies.supporterState,.established),
                                    (servicesForMilitaryFamilies.supporterSociety,.negated)]),
   (preferentialCare,.negated,[(servicesForMilitaryFamilies.supporterState,.undetermined),
                              (servicesForMilitaryFamilies.supporterSociety,.undetermined)])]

open disabilitySupport (life education)
#guard disabilitySupport.arrangementsAt case45 citizen45 .established
  (fun p k => if p == citizen45 && k == citizen then .established else .undetermined)
  (fun e p act k => if e == case45 && p == citizen45 && act == disabilitySupport.has
    then one disabilitySupport.otherDisability .established k else .undetermined)
  (fun e p provider act target => if e == case45 && p == citizen45 &&
    act == disabilitySupport.arrange && target == education then from45 provider else .undetermined) ==
  [(laborRights.labor,.established,.undetermined,.undetermined),(life,.established,.undetermined,.undetermined),
    (education,.established,.established,.negated)]

-- Move the actual provider prefix outside the benefit predication while
-- preserving words, identities, and dependency labels. The separate
-- circumstance qualification stays where it was.
#guard
  let original := materialAssistance.syntax
  (original.fieldOccurrence? ``materialAssistance.providerRole).any fun (headPath, _) =>
    (original.subtreeAt (headPath.take (headPath.depth - 1))).any fun provider =>
      let changed : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := original.fold fun label children =>
        if children.any (fun child => child.value.cat.fields.contains ``materialAssistance.receive) then
          RoseTree.node label (children.filter fun child =>
            !child.children.any (fun part => part.value.cat.fields.contains ``materialAssistance.providerRole))
        else if children.any (fun child => child.value.cat.fields.contains ``materialAssistance.ascription) then
          RoseTree.node label (children.flatMap fun child =>
            if child.value.cat.fields.contains ``materialAssistance.ascription then [child, provider] else [child])
        else RoseTree.node label children
      let query := { materialAssistance.rightToAssistance.query with originCertificate := none, tree := changed }
      changed.components.map (·.text) == original.components.map (·.text) &&
        (query.evaluate (NormativeMemberCase.mk .established (eligibility45 case45 citizen45 .established .negated .negated)
          (.thematic .source) (fun _ content member => receipts45 case45 citizen45 content member))).toOption.isNone

-- The thematic role itself is independently interpreted. An otherwise
-- identical ADP with the wrong semantic role is not a provider.
#guard
  let original := materialAssistance.syntax
  let key : Lean.Name := ``materialAssistance.providerRole
  let changed : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := original.fold fun label children =>
    let updated := if label.cat.fields.contains key then
      match label with
      | .terminal cat tok => .terminal { cat with payloads := cat.payloads.map fun payload =>
        if payload.declaration == (some key) then { payload with meaning := some (.participantRole .goal) }
        else payload } tok
      | _ => label
      else label
    RoseTree.node updated children
  let query := { materialAssistance.rightToAssistance.query with originCertificate := none, tree := changed }
  changed.components.map (·.text) == original.components.map (·.text) &&
    (query.evaluate (NormativeMemberCase.mk .established (eligibility45 case45 citizen45 .undetermined .established .undetermined)
      (.thematic .source) (fun _ content member => receipts45 case45 citizen45 content member))).toOption.isNone

CNLAW-END-TESTS -/
