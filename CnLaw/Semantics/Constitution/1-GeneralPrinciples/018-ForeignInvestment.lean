import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 宪法总纲：外国投资、经济合作与权益保护

首款规定依法投资和经济合作的许可；次款列明境内组织的守法义务，末句用「它们」回指该组。
不把投资许可当作准入批准，也不把首款的外国个人自动带入第二款的组织范围。
-/
namespace CnLaw.Semantics.Constitution.ForeignInvestment
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article18
  retained_from .enacted1982
  where
  | S permitInvestment source 18 "1"
    -- AI 层级原文：句子｜中华人民共和国允许外国的企业和其他经济组织或者个人依照中华人民共和国法律的规定在中国投资，同中国的企业或者其他经济组织进行各种形式的经济合作。
    | PROPN "中华人民共和国" .nsubj => use_term stateNature.prcTerm as state =>
        { explanation := "许可的规范主体，不直接指定准入审批机关。" }
    | VERB
      -- AI 层级原文：动词短语｜允许外国的企业和其他经济组织或者个人依照中华人民共和国法律的规定在中国投资，同中国的企业或者其他经济组织进行各种形式的经济合作
      | VERB "允许" =>
          model permissionKind : NKind := .permission =>
            { explanation := "这是许可，不等于已获个案准入批准。" }
      | S .ccomp as permittedConduct
        -- AI 层级原文：从句｜外国的企业和其他经济组织或者个人依照中华人民共和国法律的规定在中国投资，同中国的企业或者其他经济组织进行各种形式的经济合作
        | NOUN .nsubj  -- AI 层级原文：名词短语｜外国的企业和其他经济组织或者个人
          , { description := "本款把外国限定共同用于企业、其他经济组织和个人；分类及其涉外联系须有证据。" }
          | NOUN .adjunction condition foreignRelation  -- AI 层级原文：名词短语·修饰｜外国的
            | NOUN "外国" =>
                model foreignRelation : ObjectId := ⟨"cn.constitution.art18.foreignRelation"⟩ =>
                  { explanation := "三类申请对象都须核对涉外身份。" }
            | PART "的" ,
                { explanation := "外国限定申请主体的整个并列范围。", value := .term permitInvestment.foreignRelation }
          | NOUN .any  -- AI 层级原文：名词短语｜企业和其他经济组织或者个人
            | NOUN .any  -- AI 层级原文：名词短语｜企业和其他经济组织
              | NOUN "企业" =>
                  model investorEnterprise : ObjectId := ⟨"cn.constitution.art18.investorEnterprise"⟩ =>
                    { explanation := "许可主体的企业类别；另核涉外身份。" }
              | CCONJ "和" ,
                  { explanation := "列举可单独适用的两类组织，不要求兼具两种身份。", value := .term permitInvestment.investorOrganization }
              | NOUN .conj  -- AI 层级原文：名词短语｜其他经济组织
                | ADJ "其他" .det =>
                    model foreignOpenCategory : ObjectId := ⟨"cn.constitution.art18.otherForeignCategory"⟩ =>
                      { explanation := "企业之外的经济组织是独立备选类别。" }
                | NOUN "经济" .compound =>
                    model foreignEconomicDomain := publicOwnershipFoundation.economicDomain =>
                      { explanation := "限定其他组织须属经济组织。" }
                | NOUN "组织" =>
                    model investorOrganization : ObjectId := ⟨"cn.constitution.art18.investorOrganization"⟩ =>
                      { explanation := "许可主体的其他经济组织类别。" }
            | CCONJ "或者" ,
                { explanation := "个人与前述组织择一，不从组织身份的否定推出个人身份。", value := .term permitInvestment.investorPerson }
            | NOUN "个人" .conj =>
                use_term prohibitUndermine.personTerm =>
                  model investorPerson : ObjectId := ⟨"cn.constitution.art18.investorPerson"⟩ =>
                    { explanation := "首款许可主体之一；不因此成为第二款「它们」的指代对象。" }
        | VERB
          -- AI 层级原文：动词短语｜依照中华人民共和国法律的规定在中国投资，同中国的企业或者其他经济组织进行各种形式的经济合作
          | ADP .adjunction condition investmentLegalBasis  -- AI 层级原文：介词短语·修饰｜依照中华人民共和国法律的规定
            , { description := "共同限定投资和合作，不必逐项重写。"
                adjunctDistribution := .distributive }
            | ADP "依照",
                { explanation := "同一法律规定分别限定投资和合作，证据按行为区分。", value := .term permitInvestment.investmentLegalBasis }
            | NOUN  -- AI 层级原文：名词短语｜中华人民共和国法律的规定
              | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜中华人民共和国法律的
                | NOUN  -- AI 层级原文：名词短语｜中华人民共和国法律
                  | PROPN "中华人民共和国" => use_term stateNature.prcTerm as lawIssuer =>
                      { explanation := "中国法源与合作方属国是不同关系。" }
                  | NOUN "法律" =>
                      model statute : ObjectId := ⟨"cn.constitution.art18.prcApplicableInvestmentLaw"⟩ =>
                        { explanation := "两个分支都须有中华人民共和国适用的法律。" }
                | PART "的" ,
                      { explanation := "规定来自所引法律，不是合作方提供的规则。" }
              | NOUN "规定" =>
                  model investmentLegalBasis : ObjectId := ⟨"cn.constitution.art18.investmentLegalBasis"⟩ =>
                    { explanation := "投资和合作均须依照中国法律，依据按活动分别核对。" }
          | VERB .any  -- AI 层级原文：动词短语｜在中国投资，同中国的企业或者其他经济组织进行各种形式的经济合作
            | VERB .all  -- AI 层级原文：动词短语｜在中国投资
              | ADP .adjunction .obl condition investmentLocation  -- AI 层级原文：介词短语·修饰｜在中国
                | ADP "在" ,
                    { explanation := "投资须在中国，此地点条件不移到经济合作。", value := .term permitInvestment.investmentLocation }
                | PROPN "中国" .obl =>
                    model investmentLocation : ObjectId := ⟨"cn.constitution.art18.investmentLocation"⟩ =>
                      { explanation := "在中国这一地点条件只作用于投资分支。" }
              | VERB "投资" =>
                  model investment : ObjectId := ⟨"cn.constitution.art18.investment"⟩ =>
                    { explanation := "投资许可不等于已获个案准入批准。" }
            | PUNCT "，"
            | VERB .conj  -- AI 层级原文：动词短语｜同中国的企业或者其他经济组织进行各种形式的经济合作
              | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜同中国的企业或者其他经济组织
                | ADP "同" ,
                    { explanation := "经济合作须有符合本款的中方相对人。", value := .term permitInvestment.partnerCountry }
                | NOUN .obl  -- AI 层级原文：名词短语｜中国的企业或者其他经济组织
                  | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜中国的
                    | PROPN "中国" =>
                        model partnerCountry := stateNature.subject =>
                          { explanation := "这里限定合作相对人的属国，不是投资地点。" }
                    | PART "的" ,
                          { explanation := "中国限定两类合作相对人。" }
                  | NOUN .any  -- AI 层级原文：名词短语｜企业或者其他经济组织
                    | NOUN "企业" =>
                        model domesticEnterprise : ObjectId := ⟨"cn.constitution.art18.domesticEnterprise"⟩ =>
                          { explanation := "经济合作的一类中国方面相对人。" }
                    | CCONJ "或者" ,
                        { explanation := "中方企业与其他经济组织可分别作为相对人。", value := .term permitInvestment.domesticOrganization }
                    | NOUN .conj  -- AI 层级原文：名词短语｜其他经济组织
                      | ADJ "其他" .det =>
                          model domesticOpenCategory : ObjectId := ⟨"cn.constitution.art18.otherChineseCategory"⟩ =>
                            { explanation := "其他经济组织不是企业的同义反复。" }
                      | NOUN "经济" .compound =>
                          model domesticEconomicDomain := publicOwnershipFoundation.economicDomain =>
                            { explanation := "限定相对方的另一类型是经济组织。" }
                      | NOUN "组织" =>
                          model domesticOrganization : ObjectId := ⟨"cn.constitution.art18.domesticOrganization"⟩ =>
                            { explanation := "经济合作的另一类中国方面相对人。" }
              | VERB "进行", { explanation := "进行指向下层的经济合作，不把已发生作为一般许可前提。" }
              | NOUN .obj condition cooperation  -- AI 层级原文：名词短语｜各种形式的经济合作
                | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜各种形式的
                  | DET "各种" =>
                      model variety : ScopeQuantifier := .universal =>
                        { explanation := "形式开放；只对依法符合条件的形式逐项判断。" }
                  | NOUN "形式" =>
                      model cooperationForm : ObjectId := ⟨"cn.constitution.art18.cooperationForm"⟩ =>
                        { explanation := "形式不封闭；不满足法律条件的形式不能从各种二字取得许可。" }
                  | PART "的" ,
                        { explanation := "形式限定经济合作，不限定投资。" }
                | NOUN export_term economicCooperationTerm  -- AI 层级原文：名词短语｜经济合作
                  | NOUN "经济" =>
                      model cooperationDomain := publicOwnershipFoundation.economicDomain =>
                        { explanation := "此处许可的是经济合作。" }
                  | NOUN "合作" =>
                      model cooperation : ObjectId := ⟨"cn.constitution.art18.cooperation"⟩ =>
                        { explanation := "与中国企业或其他经济组织的经济合作；形式并不封闭。" }
          , { description := "依法的限定覆盖两个谓语；投资须核对在中国，合作须核对中国方面的企业或其他经济组织。" }
    | PUNCT "。"

  | S entitiesComply source 18 "2"
    -- AI 层级原文：句子｜在中国境内的外国企业和其他外国经济组织以及中外合资经营的企业，都必须遵守中华人民共和国的法律。
    | NOUN .nsubj .all export_term domesticEntities  -- AI 层级原文：名词短语｜在中国境内的外国企业和其他外国经济组织以及中外合资经营的企业
      | ADP .adjunction condition domesticPresence  -- AI 层级原文：介词短语·修饰｜在中国境内的
        , { description := "境内限定共用于三类组织。", adjunctDistribution := .distributive }
        | ADP "在"
        | NOUN as locatedIn  -- AI 层级原文：名词短语｜中国境内
          | PROPN "中国" .compound =>
              model territory := stateNature.subject =>
                { explanation := "与实际境内存在一同核对，不是合作相对方的国别。" }
          | NOUN "境内" =>
              model domesticPresence : ObjectId := ⟨"cn.constitution.art18.domesticPresence"⟩ =>
                { explanation := "境内限定共用于三类组织。" }
        | PART "的", { explanation := "境内地点以中国为参照。" }
      | NOUN .any  -- AI 层级原文：名词短语｜外国企业和其他外国经济组织以及中外合资经营的企业
        | NOUN condition foreignEnterprise  -- AI 层级原文：名词短语｜外国企业
          | ADJ "外国" .amod =>
              model foreignEnterpriseLink : ObjectId := ⟨"cn.constitution.art18.foreignEnterpriseLink"⟩ =>
                { explanation := "本款第一类组织须具有外国联系。" }
          | NOUN "企业" =>
              model foreignEnterprise : ObjectId := ⟨"cn.constitution.art18.foreignEnterprise"⟩ =>
                { explanation := "属于境内适用时的第一类组织。" }
        | CCONJ "和" .cc, { explanation := "连接前两类组织，均受本款所列义务约束。" }
        | NOUN .conj condition otherForeignEconomicOrg  -- AI 层级原文：名词短语｜其他外国经济组织
          | ADJ "其他" .det =>
              model otherOrganizationCategory : ObjectId := ⟨"cn.constitution.art18.otherForeignOrganizationCategory"⟩ =>
                { explanation := "第一类以外另列经济组织，不包括自然人。" }
          | ADJ "外国" .amod =>
              model foreignOrganizationLink : ObjectId := ⟨"cn.constitution.art18.foreignOrganizationLink"⟩ =>
                { explanation := "本款第二类组织也须有外国联系。" }
          | NOUN "经济" .compound =>
              model organizationDomain := publicOwnershipFoundation.economicDomain =>
                { explanation := "限定第二类须为经济组织。" }
          | NOUN "组织" =>
              model otherForeignEconomicOrg : ObjectId := ⟨"cn.constitution.art18.otherForeignEconomicOrg"⟩ =>
                { explanation := "其他外国经济组织是第二类。" }
        | CCONJ "以及" .cc, { explanation := "将中外合资经营企业列为第三类，并列适用同一义务。" }
        | NOUN .conj condition jointVenture  -- AI 层级原文：名词短语｜中外合资经营的企业
          | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜中外合资经营的
            | ADJ "中外" .advmod =>
                model counterpartCountries : ObjectId := ⟨"cn.constitution.art18.chineseAndForeignJointVenture"⟩ =>
                  { explanation := "合资的双方范围涉及中外，不等同于单一外国企业。" }
            | ADJ "合资" .advmod =>
                model jointCapital : ObjectId := ⟨"cn.constitution.art18.jointCapital"⟩ =>
                  { explanation := "限定合资经营，不能用任意一次合作代替。" }
            | VERB "经营" =>
                model jointOperation : ObjectId := ⟨"cn.constitution.art18.jointOperation"⟩ =>
                  { explanation := "共同经营方面，区别于只持有财产。" }
            | PART "的" ,
                  { explanation := "合资与经营共同限定企业，不能仅凭出资认定。" }
          | NOUN "企业" =>
              model jointVenture : ObjectId := ⟨"cn.constitution.art18.jointVenture"⟩ =>
                { explanation := "在中国境内的中外合资经营企业是第三类。" }
      , { description := "境内限定覆盖三类组织，并列不要求兼具三种身份；这里不列个人。" }
    | PUNCT "，"
    | VERB  -- AI 层级原文：动词短语｜都必须遵守中华人民共和国的法律
      | ADV "都" =>
          model allEntities : ScopeQuantifier := .universal =>
            { explanation := "三类境内组织中符合任一类别者均受该义务约束。" }
      | AUX "必须" => model kind : NKind := .duty => { explanation := "设定职责，不是实际合规的事实。" }
      | VERB "遵守" =>
          model comply : ObjectId := ⟨"cn.constitution.art18.complianceAction"⟩ =>
            { explanation := "行为是遵守中国法律，职责成立并不表示行为已完成。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜中华人民共和国的法律
        | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜中华人民共和国的
          | PROPN "中华人民共和国" => use_term stateNature.prcTerm as governingState =>
              { explanation := "指明须遵守法律的制定法域。" }
          | PART "的", { explanation := "遵守的对象为中华人民共和国的法律。" }
        | NOUN "法律" =>
            model statute : ObjectId := ⟨"cn.constitution.art18.applicablePRCLaw"⟩ =>
              { explanation := "境内组织依法遵守的是中华人民共和国法律。" }
    | PUNCT "。"

  | S protectEntities source 18 "2"  -- AI 层级原文：句子｜它们的合法的权利和利益受中华人民共和国法律的保护。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜它们的合法的权利和利益
      | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜它们的
        | PRON "它们" =>
            use_term entitiesComply.domesticEntities as entityScope =>
                { explanation := "回指本款上一句的三类境内组织，不回指首款的外国个人。" }
        | PART "的" ,
              { explanation := "归属于前句主体的权益才在本句范围内。" }
      | ADJ .adjunction .amod  -- AI 层级原文：形容词短语·修饰｜合法的
        , { adjunctDistribution := .distributive, description := "合法资格分别作用于权利、利益。" }
        | ADJ "合法" =>
            model lawfulness : ObjectId := ⟨"cn.constitution.art18.lawfulness"⟩ =>
              { explanation := "合法性限定权利和利益，须分别核实。" }
        | PART "的", { explanation := "合法分别限定权利、利益。", value := .term protectEntities.lawfulness }
      | NOUN as eachObject  -- AI 层级原文：名词短语｜权利和利益
        | NOUN "权利" =>
            model lawfulRight : ObjectId := ⟨"cn.constitution.art18.lawfulRight"⟩ =>
              { explanation := "受保护的一类客体。" }
        | CCONJ "和", { explanation := "两类对象分开核证，一项合法不推出另一项合法。" }
        | NOUN "利益" .conj =>
            model lawfulInterest : ObjectId := ⟨"cn.constitution.art18.lawfulInterest"⟩ =>
              { explanation := "与权利分开取合法性证据。" }
    | VERB  -- AI 层级原文：动词短语｜受中华人民共和国法律的保护
      | AUX "受" ,
            { explanation := "主体属于适用范围且相应权益合法才落入本句保护。" }
      | NOUN  -- AI 层级原文：名词短语｜中华人民共和国法律的保护
        | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜中华人民共和国法律的
          | NOUN  -- AI 层级原文：名词短语｜中华人民共和国法律
            | PROPN "中华人民共和国" => use_term stateNature.prcTerm as protectingState =>
                { explanation := "这里只确定保护法源的法域。" }
            | NOUN "法律" =>
                model statute : ObjectId := ⟨"cn.constitution.art18.protectivePRCLaw"⟩ =>
                  { explanation := "是权益保护的法源。" }
          | PART "的", { explanation := "法律的保护指向中华人民共和国法律。", value := .term protectEntities.statute }
        | NOUN "保护" =>
            model protectionKind : NKind := .right =>
              { explanation := "表达受保护的权利，不选择个案救济机关。" }
      , { description := "保护的是回指对象的合法权益，不以本句顶替个案的资格和权利证据。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.ForeignInvestment

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Semantics.ScopeEvidence
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«006-EconomicSystem»
import CnLaw.Semantics.Constitution.History
import CnLaw.Kernel.Syntax.Query.SourceQueries.EffectCases
import CnLaw.Kernel.Syntax.Query.SourceQueries.Cases
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«018-ForeignInvestment»

namespace SelectedScope18
open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Semantics.Constitution
open ForeignInvestment

private def states : List FactStatus := [.established,.negated,.undetermined]

private def check18 (epoch : Edition) : Option Bool := do
  let db ← (History.registryFor [article18]).toOption
  let s ← (db.atEdition (article18.key `permitInvestment) epoch).toOption
  let region ← (query s `permitInvestment.permittedConduct).toOption
  let endpoint ← (query s `permitInvestment.permissionKind).toOption
  guard (endpoint.cursor.modality == some .permission)
  let plan ← (interpret region).toOption
  guard (plan.inputs == [`permitInvestment.foreignRelation, `permitInvestment.investorEnterprise, `permitInvestment.investorOrganization, `permitInvestment.investorPerson, `permitInvestment.investmentLegalBasis, `permitInvestment.investmentLocation, `permitInvestment.investment, `permitInvestment.domesticEnterprise, `permitInvestment.domesticOrganization, `permitInvestment.cooperation])
  guard (plan.evaluate (fun key =>
    if key == `permitInvestment.foreignRelation then .established else
    if key == `permitInvestment.investorEnterprise then .negated else
    if key == `permitInvestment.investorOrganization then .negated else
    if key == `permitInvestment.investorPerson then .established else
    if key == `permitInvestment.investmentLegalBasis then .established else
    if key == `permitInvestment.investmentLocation then .established else
    if key == `permitInvestment.investment then .established else
    if key == `permitInvestment.domesticEnterprise then .negated else
    if key == `permitInvestment.domesticOrganization then .negated else
    if key == `permitInvestment.cooperation then .negated else
    .undetermined) == .established)
  guard (plan.evaluate (fun key =>
    if key == `permitInvestment.foreignRelation then .established else
    if key == `permitInvestment.investorEnterprise then .established else
    if key == `permitInvestment.investorOrganization then .negated else
    if key == `permitInvestment.investorPerson then .negated else
    if key == `permitInvestment.investmentLegalBasis then .established else
    if key == `permitInvestment.investmentLocation then .undetermined else
    if key == `permitInvestment.investment then .negated else
    if key == `permitInvestment.domesticEnterprise then .negated else
    if key == `permitInvestment.domesticOrganization then .established else
    if key == `permitInvestment.cooperation then .established else
    .undetermined) == .established)
  guard (plan.evaluate (fun key =>
    if key == `permitInvestment.foreignRelation then .undetermined else
    if key == `permitInvestment.investorEnterprise then .established else
    if key == `permitInvestment.investorOrganization then .negated else
    if key == `permitInvestment.investorPerson then .negated else
    if key == `permitInvestment.investmentLegalBasis then .established else
    if key == `permitInvestment.investmentLocation then .established else
    if key == `permitInvestment.investment then .established else
    if key == `permitInvestment.domesticEnterprise then .negated else
    if key == `permitInvestment.domesticOrganization then .negated else
    if key == `permitInvestment.cooperation then .negated else
    .undetermined) == .undetermined)
  guard (plan.evaluate (fun key =>
    if key == `permitInvestment.foreignRelation then .established else
    if key == `permitInvestment.investorEnterprise then .established else
    if key == `permitInvestment.investorOrganization then .negated else
    if key == `permitInvestment.investorPerson then .negated else
    if key == `permitInvestment.investmentLegalBasis then .undetermined else
    if key == `permitInvestment.investmentLocation then .established else
    if key == `permitInvestment.investment then .established else
    if key == `permitInvestment.domesticEnterprise then .negated else
    if key == `permitInvestment.domesticOrganization then .negated else
    if key == `permitInvestment.cooperation then .negated else
    .undetermined) == .undetermined)
  guard (plan.evaluate (fun key =>
    if key == `permitInvestment.foreignRelation then .established else
    if key == `permitInvestment.investorEnterprise then .established else
    if key == `permitInvestment.investorOrganization then .negated else
    if key == `permitInvestment.investorPerson then .negated else
    if key == `permitInvestment.investmentLegalBasis then .established else
    if key == `permitInvestment.investmentLocation then .negated else
    if key == `permitInvestment.investment then .established else
    if key == `permitInvestment.domesticEnterprise then .negated else
    if key == `permitInvestment.domesticOrganization then .negated else
    if key == `permitInvestment.cooperation then .negated else
    .undetermined) == .negated)
  let s ← (db.atEdition (article18.key `entitiesComply) epoch).toOption
  let region ← (query s `entitiesComply).toOption
  let endpoint ← (query s `entitiesComply.kind).toOption
  guard (endpoint.cursor.modality == some .duty)

  let input := (← (s.term `entitiesComply.domesticEntities).toOption).origin
  guard (input.node.row.grammar.dependency == some .nsubj)
  let pronoun ← (db.atEdition (article18.key `protectEntities) epoch).toOption
  let mention := (← (query pronoun `protectEntities.entityScope).toOption).cursor
  let cited ← (mention.resolve `entitiesComply.domesticEntities).toOption
  guard (cited.targetKey == article18.key `entitiesComply && cited.origin.id == input.id &&
    cited.target.record.site == s.record.site && cited.target.record.site != pronoun.record.site)
  guard (mention.resolve `permitInvestment.investorPerson).toOption.isNone
  guard (mention.resolve `entitiesComply.kind).toOption.isNone
  guard (mention.spelling == "它们")
  let linked ← (query cited.target `entitiesComply).toOption
  let linkedPlan ← (interpret linked).toOption
  let facts : Facts := fun k =>
    if k == `entitiesComply.domesticPresence || k == `entitiesComply.jointVenture
    then .established else .negated
  guard (linkedPlan.evaluate facts == .established)
  for other in History.supportedEditions do
    let actual ← (db.atEdition (article18.key `entitiesComply) other).toOption
    let cross := mention.resolveIn `entitiesComply.domesticEntities db (.unique other actual.ref)
    guard (cross.toOption.isSome == (other == epoch))
    let otherPlan ← (interpret (← (query actual `entitiesComply).toOption)).toOption
    guard (actual.record.site.source.quotation == s.record.site.source.quotation &&
      (actual.record.site.source.provision.edition == s.record.site.source.provision.edition) == (other == epoch) &&
      linkedPlan.inputs == otherPlan.inputs && otherPlan.evaluate facts == .established)
  let stripped := pronoun.record.tree.rows.map fun row =>
    if row.names.contains `protectEntities.entityScope then
      { row with grammar := { row.grammar with references := [] } } else row
  let strippedIndex ← prepare stripped
  guard (strippedIndex.text == pronoun.record.tree.index.text &&
    !validate pronoun pronoun.record.site stripped)
  let plan ← (interpret region).toOption
  guard (plan.inputs == [`entitiesComply.domesticPresence, `entitiesComply.foreignEnterprise, `entitiesComply.otherForeignEconomicOrg, `entitiesComply.jointVenture])
  guard (states.all fun a => states.all fun b => states.all fun c => states.all fun d =>
    plan.evaluate (fun key =>
      if key == `entitiesComply.domesticPresence then a else
      if key == `entitiesComply.foreignEnterprise then b else
      if key == `entitiesComply.otherForeignEconomicOrg then c else
      if key == `entitiesComply.jointVenture then d else
      .undetermined) == a.and (b.or (c.or d)))
  return true
#guard History.supportedEditions.all fun e => check18 e == some true
end SelectedScope18

open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.Tests

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.ForeignInvestment

private def sentences := article18.reviewProjection.get.sentences
#guard sentences.length == 18
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 12


private def protection := protectEntities.protection
-- Query the actual named lexical model and its source occurrence directly.
#guard (entitiesComply.domesticPresence.query.evaluate SourceNodeCase.selected).toOption.any fun node =>
  node.model.expected == entitiesComply.domesticPresence && node.quotation == "境内"
-- The named head still has its real edition and the owning qualified
-- object phrase; no redundant positional tuple is authored for the phrase.
#guard (entitiesComply.statute.queryAt .amended2018).any fun query =>
  (query.evaluate SourceNodeCase.selected).toOption.any fun node =>
    node.model.expected == entitiesComply.statute &&
    node.model.reading.source.provision.edition == "2018-03-11" &&
    node.quotation == "法律" &&
    (query.tree.subtreeAt ⟨node.path.toList.dropLast⟩).any fun phrase =>
      phrase.value.cat.dependency == some .obj &&
      ClauseTree.nominalWithQualifiers? phrase == some (entitiesComply.statute, [entitiesComply.governingState])


#guard protection.effect == .right
#guard protection.activeStatus (.established, (.established, .negated, .negated, .established), .established)
  == .established
#guard protection.activeStatus (.established, (.established, .negated, .negated, .negated), .established)
  == .negated
#guard protection.activeStatus (.established, (.established, .established, .negated, .negated), .undetermined)
  == .undetermined

private def investmentAndCooperation (location investLaw cooperationLaw : FactStatus) :=
  permitInvestment.permissionFor .established
    (fun id => if id == permitInvestment.foreignRelation || id == permitInvestment.investorPerson
      then .established else .negated)
    (fun act basis => if basis != permitInvestment.investmentLegalBasis then .negated
       else if act == permitInvestment.investment then investLaw else cooperationLaw)
    (fun act => if act == permitInvestment.investment || act == permitInvestment.cooperation
      then .established else .negated)
    (fun id => if id == permitInvestment.investmentLocation then location
      else if id == permitInvestment.domesticOrganization then .established else .negated)

private def permissionStatuses := [FactStatus.established, .negated, .undetermined]

#guard permissionStatuses.all fun location =>
  permissionStatuses.all fun investmentLaw => permissionStatuses.all fun cooperationLaw =>
    investmentAndCooperation location investmentLaw cooperationLaw ==
      [(.permission, permitInvestment.investment, investmentLaw.and location),
       (.permission, permitInvestment.cooperation, cooperationLaw)]


#guard investmentAndCooperation .negated .established .established ==
  [(.permission, permitInvestment.investment, .negated),
   (.permission, permitInvestment.cooperation, .established)]
#guard investmentAndCooperation .established .undetermined .established ==
  [(.permission, permitInvestment.investment, .undetermined),
   (.permission, permitInvestment.cooperation, .established)]
#guard investmentAndCooperation .established .established .undetermined ==
  [(.permission, permitInvestment.investment, .established),
   (.permission, permitInvestment.cooperation, .undetermined)]

private def protectionOfOrganization (loc organization : FactStatus) :=
  protectEntities.protectionFor .established
    (fun id => if id == entitiesComply.domesticPresence then loc
      else if id == entitiesComply.otherForeignEconomicOrg then organization else .negated)
    (fun key target => if key != protectEntities.lawfulness then .negated
      else if target == protectEntities.lawfulRight then .established else .undetermined)

#guard protectionOfOrganization .negated .established ==
  [(.right, protectEntities.lawfulRight, .negated), (.right, protectEntities.lawfulInterest, .negated)]
#guard protectionOfOrganization .established .established ==
  [(.right, protectEntities.lawfulRight, .established), (.right, protectEntities.lawfulInterest, .undetermined)]
#guard protectionOfOrganization .established .negated ==
  [(.right, protectEntities.lawfulRight, .negated), (.right, protectEntities.lawfulInterest, .negated)]

#guard permitInvestment.termEntries.get.any (fun e =>
  e.declaresTerm && e.spelling == "经济合作" && e.source.provision.edition == "1982-12-04")

#guard (History.registryFor [article18]).toOption.any fun db =>
  History.supportedEditions.all fun e =>
    (db.atEdition (article18.key `entitiesComply) e).toOption.any fun s =>
      (do
        let root ← (Static.query s `entitiesComply).toOption
        let plan ← (Static.interpret root).toOption
        let outside := plan.evaluate fun k =>
          if k == `entitiesComply.domesticPresence || k == `permitInvestment.investorPerson
          then .established else .negated
        guard (outside == .negated)
        return [`entitiesComply.foreignEnterprise, `entitiesComply.otherForeignEconomicOrg,
          `entitiesComply.jointVenture].all fun member =>
            plan.evaluate (fun k => .ofBool (k == `entitiesComply.domesticPresence ||
              k == member)) == .established : Option Bool) == some true

private def atText (tree : Tree) (path : List Nat) :=
  (tree.atPath? path).map (String.join ∘ Tree.tokens)

#guard (sentences.filter (·.legacyDeclarationKey == `permitInvestment)).all fun row =>
  row.sharedAdjunctAttachments.map (fun edge =>
    (atText row.tree edge.source, atText row.tree edge.target, edge.distribution)) ==
  [(some "外国的", some "企业和其他经济组织或者个人", .unresolved),
   (some "依照中华人民共和国法律的规定", some "在中国投资", .distributive),
   (some "依照中华人民共和国法律的规定",
    some "同中国的企业或者其他经济组织进行各种形式的经济合作", .distributive),
   (some "中国的", some "企业或者其他经济组织", .unresolved)]

#guard (sentences.filter (·.legacyDeclarationKey == `entitiesComply)).all fun row =>
  row.tree.subtrees.any (fun node => node.children.map (String.join ∘ Tree.tokens) ==
    ["在中国境内的", "外国企业和其他外国经济组织以及中外合资经营的企业"])

private def scopedPermission (partnerLawfulness : FactStatus) :=
  permitInvestment.permissionOn .established
    (fun key => if key == permitInvestment.foreignRelation || key == permitInvestment.investorPerson
      then .established else .negated)
    (fun act issuer statute basis =>
      if issuer == permitInvestment.lawIssuer && statute == permitInvestment.statute &&
        basis == permitInvestment.investmentLegalBasis then
        if act == permitInvestment.investment then .established else partnerLawfulness
      else .negated)
    (fun _ => .established)
    (fun _ => .negated)
    (fun country key aspect =>
      if country == permitInvestment.partnerCountry && key == permitInvestment.domesticOrganization &&
        [permitInvestment.cooperationForm, permitInvestment.domesticEconomicDomain].contains aspect
      then .established else .negated)

#guard scopedPermission .established ==
  [(.permission, permitInvestment.investment, .negated), (.permission, permitInvestment.cooperation, .established)]
#guard scopedPermission .undetermined ==
  [(.permission, permitInvestment.investment, .negated), (.permission, permitInvestment.cooperation, .undetermined)]

#guard entitiesComply.locatedIn.subject == entitiesComply.domesticPresence
#guard entitiesComply.locatedIn.property == entitiesComply.territory

private def jointHolder : ObjectId := ⟨"facts.joint-holder"⟩
private def foreignPerson : ObjectId := ⟨"facts.foreign-person"⟩

#guard (History.registryFor [article18,GeneralPrinciple.article1,EconomicSystem.article6]).toOption.any fun db =>
  History.supportedEditions.all fun e =>
    (do
      let source ← (db.atEdition (article18.key `protectEntities) e).toOption
      let mention := (← (Static.query source `protectEntities.entityScope).toOption).cursor
      let link ← (mention.resolve `entitiesComply.domesticEntities).toOption
      let s := link.target
      let root ← (Static.query s `entitiesComply).toOption
      let actual ← (Static.interpret root).toOption
      let identity := fun key => do
        let hit ← (Static.query s key).toOption
        hit.cursor.identity
      let location ← identity `entitiesComply.domesticPresence
      let nation ← identity `entitiesComply.territory
      let enterprise ← identity `entitiesComply.foreignEnterprise
      let organization ← identity `entitiesComply.otherForeignEconomicOrg
      let joint ← identity `entitiesComply.jointVenture
      let partnership ← identity `entitiesComply.counterpartCountries
      let capital ← identity `entitiesComply.jointCapital
      let operation ← identity `entitiesComply.jointOperation
      let action ← identity `entitiesComply.comply
      let law ← identity `entitiesComply.statute
      let country ← (← (Static.query s `entitiesComply.governingState).toOption).cursor.objectId.toOption
      guard (country == nation && enterprise != organization && organization != joint)
      let states : List FactStatus := [.established,.negated,.undetermined]
      for value in states do
        for holder in [jointHolder,foreignPerson] do
          let due ← ScopeEvidence.qualified root .established fun k facet =>
            if holder != jointHolder then .negated
            else if k == location then .ofBool (facet == nation)
            else if k != joint then .negated
            else if facet == operation then value
            else .ofBool (facet == partnership || facet == capital)
          guard (due == if holder == jointHolder then value else .negated)
          for doneSo in states do
            let performed := fun who act state statute =>
              if who == jointHolder && act == action && state == nation && statute == law
              then doneSo else .negated
            guard (due.and (performed holder action country law) == due.and doneSo &&
              due.and (performed holder action country ⟨"other-law"⟩) == .negated)
      for loc in states do
        for ent in states do
          for org in states do
            for venture in states do
              let result ← ScopeEvidence.qualified root .established fun key _ =>
                if key == location then loc else if key == enterprise then ent
                else if key == organization then org else if key == joint then venture else .undetermined
              guard (result == loc.and ((ent.or org).or venture))
              guard (ScopeEvidence.observe actual .established
                [(`entitiesComply.domesticPresence,loc),(`entitiesComply.foreignEnterprise,ent),
                 (`entitiesComply.otherForeignEconomicOrg,org),(`entitiesComply.jointVenture,venture)] ==
                some result)
      return true : Option Bool) == some true

private def located (id : ObjectId) (whereId : ObjectId) (kind : ObjectId) :=
  if id == jointHolder && whereId == entitiesComply.territory && kind == entitiesComply.domesticPresence
  then FactStatus.established else .negated
private def jointClassification (operation : FactStatus) (id kind facet : ObjectId) : FactStatus :=
  if id != jointHolder || kind != entitiesComply.jointVenture then .negated
  else if facet == entitiesComply.counterpartCountries || facet == entitiesComply.jointCapital then .established
  else if facet == entitiesComply.jointOperation then operation else .negated
#guard protectEntities.protectionOn .established jointHolder located (jointClassification .established)
  (fun id target condition country statute =>
    if id == jointHolder && target == protectEntities.lawfulRight && country == protectEntities.protectingState &&
      condition == protectEntities.lawfulness && statute == protectEntities.statute then .established else .undetermined)
  == [(.right, protectEntities.lawfulRight, .established), (.right, protectEntities.lawfulInterest, .undetermined)]
#guard (protectEntities.protectionOn .established foreignPerson located (jointClassification .established)
  (fun _ _ _ _ _ => .established)).all (·.2.2 == .negated)

#guard sentences.all fun row => String.join (Tree.tokens row.tree) == row.source.quotation
#guard (sentences.filter (·.legacyDeclarationKey == `protectEntities)).all fun row =>
  row.tree.subtrees.any fun node =>
    node.children.map (String.join ∘ Tree.tokens) == ["它们的", "合法的", "权利和利益"]
#guard (sentences.filter (·.legacyDeclarationKey == `permitInvestment)).all fun row =>
  row.tree.subtrees.any (fun node => node.children.map (String.join ∘ Tree.tokens) ==
    ["外国的", "企业和其他经济组织或者个人"]) &&
  row.tree.subtrees.any (fun node => node.children.map (String.join ∘ Tree.tokens) ==
    ["中国的", "企业或者其他经济组织"])

-- 各种不封闭形式，也不替一项具体形式证明合法。
example (eligible allowed : ObjectId → Prop) :
    permitInvestment.variety.holds eligible allowed ↔ ∀ form, eligible form → allowed form := Iff.rfl

private def detailedPermission (foreign sector economicCooperation partner : FactStatus) :=
  permitInvestment.permissionOn .established
    (fun key =>
      if key == permitInvestment.foreignRelation then foreign
      else if key == permitInvestment.investorOrganization then .established
      else if key == permitInvestment.foreignEconomicDomain then sector else .negated)
    (fun _ nation statute basis => if nation == permitInvestment.state &&
      statute == permitInvestment.statute && basis == permitInvestment.investmentLegalBasis
      then .established else .negated)
    (fun key =>
      if key == permitInvestment.cooperationDomain then economicCooperation
      else if [permitInvestment.investment, permitInvestment.cooperation].contains key
        then .established else .negated)
    (fun key => if key == permitInvestment.investmentLocation then .established else .negated)
    (fun country actor form => if country == permitInvestment.state &&
      actor == permitInvestment.domesticEnterprise && form == permitInvestment.cooperationForm
      then partner else .negated)

#guard (detailedPermission .negated .established .established .established).all (·.2.2 == .negated)
#guard (detailedPermission .established .undetermined .established .established).all (·.2.2 == .undetermined)
#guard (detailedPermission .established .established .negated .established).map (·.2.2) ==
  [.established, .negated]
#guard (detailedPermission .established .established .established .undetermined).map (·.2.2) ==
  [.established, .undetermined]
#guard (detailedPermission .established .established .established .established).map (·.2.2) ==
  [.established, .established]

-- 地点、实体、行为、法律都须指向同一被核对象；权利与利益的合法性分开。
#guard protectEntities.protectionOn .established jointHolder located (jointClassification .established)
  (fun id target _ _ _ =>
    if id == jointHolder && target == protectEntities.lawfulInterest then .established else .negated)
  == [(.right, protectEntities.lawfulRight, .negated), (.right, protectEntities.lawfulInterest, .established)]
#guard (protectEntities.protectionOn .established jointHolder located (jointClassification .established)
  (fun id _ _ _ _ => if id == foreignPerson then .established else .undetermined)).all
    (·.2.2 == .undetermined)


CNLAW-END-TESTS -/
