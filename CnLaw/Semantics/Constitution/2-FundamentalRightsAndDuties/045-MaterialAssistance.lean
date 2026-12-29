import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 宪法第二章：物质帮助、优抚和残疾公民的安排

首句三种情形择一，不设本条之外的年龄、病种或给付数额。相关事业的
发展是国家的另一项职责，不是首句另加的资格条件。第二款三类对象
各自对应一种措施，第三款的「其他」保留列举之外的对象。
法条原字照录；说明采用中性表述。
-/
namespace CnLaw.Semantics.Constitution.MaterialAssistance
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article45
  retained_from .enacted1982
  where
  | S materialAssistance source 45 "1"
    -- AI 层级原文：句子｜中华人民共和国公民在年老、疾病或者丧失劳动能力的情况下，有从国家和社会获得物质帮助的权利。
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
            | CCONJ "或者", { explanation := "三项择一，不要求共同成立。" }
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
    | NOUN .nsubj  -- AI 层级原文：名词短语｜国家和社会
      | NOUN "国家" => use_term protectionAndRelations.stateActorTerm as supporterState =>
          { explanation := "国家作为所列责任或保障来源之一。" }
      | CCONJ "和", { explanation := "两方均承担帮助职责。", value := .term disabilitySupport.assistance }
      | NOUN "社会" .conj =>
          model supporterSociety := protectRetiredLife.society =>
            { explanation := "社会作为另一来源，不预先指定某一社会组织或给付数额。" }
    | VERB
      -- AI 层级原文：动词短语｜帮助安排盲、聋、哑和其他有残疾的公民的劳动、生活和教育
      | VERB "帮助" .aux =>
          model assistance : NKind := .duty =>
            { explanation := "提供安排上的帮助，不替当事人决定职业、学习或居住。" }
      | VERB "安排" =>
          model arrange : ObjectId := ⟨"cn.constitution.art45.arrange"⟩ =>
            { explanation := "三项帮助分别作用于劳动、生活与教育。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜盲、聋、哑和其他有残疾的公民的劳动、生活和教育
        | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜盲、聋、哑和其他有残疾的公民的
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
                  | NOUN "残疾" .obj =>
                      model otherDisability : ObjectId := ⟨"cn.constitution.art45.otherDisability"⟩ =>
                        { explanation := "其他残疾独立纳入，不取决于是否属于列举三类。" }
              | PART "的", { explanation := "修饰公民。", value := .term disabilitySupport.beneficiary }
            | NOUN condition  -- AI 层级原文：名词短语｜公民
              | NOUN "公民" =>
                  use_term protectListedOwnership.citizenTerm =>
                    model beneficiary := protectListedOwnership.citizen =>
                      { explanation := "复用公民身份；不把劳动资格等同于国籍。" }
          | PART "的", { explanation := "以下三项共用受助对象。", value := .term disabilitySupport.arrange }
          , { description := "受助对象共同限定三项安排。", adjunctDistribution := .distributive }
        | NOUN .all as areas  -- AI 层级原文：名词短语｜劳动、生活和教育
          | NOUN "劳动" =>
              use_term laborRights.laborTerm as labor =>
                { explanation := "帮助安排劳动，复用第四十二条。" }
          | PUNCT "、"
          | NOUN "生活" .conj =>
              model life : ObjectId := ⟨"cn.constitution.art45.life"⟩ =>
                { explanation := "帮助安排生活是另一项。" }
          | CCONJ "和", { explanation := "教育与劳动、生活并列。", value := .term disabilitySupport.arrange }
          | NOUN "教育" .conj =>
              model education : ObjectId := ⟨"cn.constitution.art45.education"⟩ =>
                { explanation := "帮助安排教育与劳动和生活并列。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.MaterialAssistance

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Sources.Geometry
import CnLaw.Semantics.Constitution.Tests.Semantics.RestAssistanceEvidence
import CnLawNational.N.Constitution.S001.Part001

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.Tests.RestAssistanceEvidence
open MaterialAssistance
private def national := CnLawNational.N.Constitution.S001.i_105.rules ++ CnLawNational.N.Constitution.S001.i_106.rules ++ CnLawNational.N.Constitution.S001.i_107.rules
private def sentences := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites inputs article45).getD []
#guard sentences.length == 24
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.map (·.source.quotation)).eraseDups == national.map (·.quote)
#guard (sentences.filter (·.source.provision.paragraph == "1")).length == 12
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 6
#guard (sentences.filter (·.source.provision.paragraph == "3")).length == 6
#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites inputs article45 (fun site index =>
  if site.source.quotation.startsWith "中华人民共和国公民" then (CnLaw.Semantics.Constitution.Tests.Sources.Geometry.ofIndex index).any fun geo =>
    geo.positions.any fun condition =>
      geo.text condition == "在年老、疾病或者丧失劳动能力的情况下" &&
      geo.positions.any (fun entitlement =>
        geo.text entitlement == "有从国家和社会获得物质帮助的权利" &&
          entitlement.parent == condition.parent)
  else true)).isSome

open CnLaw.Semantics.Constitution
#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites inputs article45 (fun site index =>
  (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.childSpellings index).any fun groups =>
    let p := site.source.provision
    match p.paragraph with
    | "1" => if site.source.quotation.startsWith "国家发展" then
        groups.contains ["为公民享受这些权利所需要的", "社会保险、社会救济和医疗卫生事业"] &&
        groups.contains ["医疗卫生", "事业"]
      else groups.contains ["年老", "、", "疾病", "或者", "丧失劳动能力"] &&
        groups.contains ["从国家和社会", "获得", "物质帮助"] &&
        groups.contains ["从国家和社会获得物质帮助的", "权利"]
    | "2" => groups.contains ["保障残废军人的生活", "，", "抚恤烈士家属", "，", "优待军人家属"]
    | "3" => groups.contains ["盲、聋、哑和其他有残疾的公民的", "劳动、生活和教育"] &&
        groups.contains ["其他", "有", "残疾"]
    | _ => false
)).isSome
#guard History.supportedEditions.all fun e => assistanceNational e == some (national.map (·.kind))
#print axioms article45

CNLAW-END-TESTS -/
