import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 宪法总纲：集体经济与农村劳动者的经营权

农村经济的分类及经营体制有沿革；有权经营和饲养的句子在 1999 年顺移，
正文不变。区分权利资格、依法限定的活动、具体权属、组织成员身份和国家
对集体经济的保障与促进；不由本条直接认定登记或个案审批。
-/

namespace CnLaw.Semantics.Constitution.CollectiveEconomy
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article8
  retained_from .enacted1982
  where
  | S ruralOperatingSystem source 8 "1" retained_from .amended1999
    -- AI 层级原文：句子｜农村集体经济组织实行家庭承包经营为基础、统分结合的双层经营体制。
    | NOUN .nsubj
      -- AI 层级原文：名词短语｜农村集体经济组织
      | NOUN "农村" .compound =>
          model ruralScope : ObjectId := ⟨"cn.constitution.art8.ruralScope"⟩ =>
            { explanation := "限定组织位于农村经济语境，并非以居住事实代替参加关系。" }
      | NOUN "集体" .compound =>
          model collectiveScope := publicOwnershipFoundation.collectiveOwnership =>
            { explanation := "沿用第六条的集体所有制概念，不把家庭承包解释成家庭所有。" }
      | NOUN "经济" .compound =>
          model economicScope := publicOwnershipFoundation.economicDomain =>
            { explanation := "限定组织的活动领域。" }
      | NOUN "组织" =>
          model actor : ObjectId := ⟨"cn.constitution.art8.ruralCollectiveEconomicOrganization"⟩ =>
            { explanation := "中心词指组织类别，不认定具体成员或法人登记。" }
      , { description := "整个农村集体经济组织是本句主体，不推定其成员身份或法人登记。" }
    | VERB  -- AI 层级原文：动词短语｜实行家庭承包经营为基础、统分结合的双层经营体制
      | VERB "实行" =>
          model implement : ObjectId := ⟨"cn.constitution.art8.implementsRuralOperatingSystem"⟩ =>
            { explanation := "农村集体经济组织实行后接的双层经营体制，不推定某项合同已成立。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜家庭承包经营为基础、统分结合的双层经营体制
        | S .adjunction .acl  -- AI 层级原文：从句·修饰｜家庭承包经营为基础、统分结合的
          | S as systemFeatures  -- AI 层级原文：从句｜家庭承包经营为基础、统分结合
            | S  -- AI 层级原文：从句｜家庭承包经营为基础
              | NOUN .nsubj export_term householdOperationTerm
                model householdOperation : ObjectId := ⟨"cn.constitution.art8.householdContractOperation"⟩
                -- AI 层级原文：名词短语｜家庭承包经营
                | NOUN "家庭" =>
                    model operationHousehold : ObjectId := ⟨"cn.constitution.art8.householdOperationUnit"⟩ =>
                      { explanation := "以家庭为经营层面的单位，不直接写定土地所有人。" }
                | VERB "承包" =>
                    model contracting : ObjectId := ⟨"cn.constitution.art8.householdContracting"⟩ =>
                      { explanation := "家庭经营的承包环节，不等同于已经有效订约。" }
                | NOUN "经营",
                    { explanation := "这里的经营是制度的基础，不等同于国家保护义务。"
                      value := .term ruralOperatingSystem.householdOperation }
                , { description := "家庭承包经营是双层体制的基础，不把集体所有变为家庭所有。" }
              | AUX "为" .cop, { explanation := "经营方式承担基础角色。" }
              | NOUN "基础" =>
                  model basis : ObjectId := ⟨"cn.constitution.art8.householdOperationBasis"⟩ =>
                    { explanation := "把家庭承包经营放在双层经营体制的基础位置，不等同于体制的两项特征。" }
            | PUNCT "、"
            | VERB .conj model integration : ObjectId := ⟨"cn.constitution.art8.integratedCollectiveAndSeparateOperation"⟩
              -- AI 层级原文：动词短语｜统分结合
              | VERB as operationModes  -- AI 层级原文：动词短语｜统分
                | VERB "统" =>
                    model unifiedOperation : ObjectId := ⟨"cn.constitution.art8.unifiedOperation"⟩ =>
                      { explanation := "指体制中的统一经营一侧，不预设具体经营范围。" }
                | VERB "分" .conj =>
                    model separateOperation : ObjectId := ⟨"cn.constitution.art8.separateOperation"⟩ =>
                      { explanation := "指体制中的分散经营一侧，不从这一字推定合同条款。" }
              | VERB "结合",
                  { explanation := "统与分结合是同一双层体制的另一特征，不另建第三层。"
                    value := .term ruralOperatingSystem.integration }
          | PART "的", { explanation := "基础和统分结合共同限定双层经营体制。" }
        | NOUN export_term twoTierOperationTerm
          -- AI 层级原文：名词短语｜双层经营体制
          | NOUN .nmod  -- AI 层级原文：名词短语｜双层
            | NUM "双" .nummod =>
                model levelCount : Nat := 2 =>
                  { explanation := "法律明定经营体制的层数为二。" }
            | NOUN "层" =>
                model layerUnit : CnLaw.Semantics.ComparisonConditions.Unit := .count =>
                  { explanation := "计量的是经营体制的层数，不是两项产权或两个独立体制。" }
          | NOUN "经营" .compound =>
              model operationDomain : ObjectId := ⟨"cn.constitution.art8.operationDomain"⟩ =>
                { explanation := "层次划分属于经营体制，不规定两个所有权层级。" }
          | NOUN "体制" =>
              model system : ObjectId := ⟨"cn.constitution.art8.twoTierOperation"⟩ =>
                { explanation := "整个体制承接基础与统分结合，不把两个特征当成两个独立体制。" }
          , { description := "中心词共同承接前面两项规定，不直接决定某项承包合同。" }
      , { description := "区分实施主体、所实行的体制、体制基础和统分结合特征。" }
    | PUNCT "。"

  | S ruralCooperatives source 8 "1"
    -- AI 层级原文：句子｜农村人民公社、农业生产合作社和其他生产、供销、信用、消费等各种形式的合作经济，是社会主义劳动群众集体所有制经济。
      ({ conclusion := "按版列举的农村合作经济属于社会主义劳动群众集体所有制经济。",
         scopeNote := "1993 年改写前置对象，1999 年分设经营体制条句；「等」不封闭合作形式。" })
    | NOUN .nsubj as subjectRange  -- AI 层级原文：名词短语｜农村人民公社、农业生产合作社和其他生产、供销、信用、消费等各种形式的合作经济
      | ADP .adjunction retained_from .amended1993 as ruralRange  -- AI 层级原文：介词短语·修饰｜农村中的
        | NOUN "农村" =>
            model ruralContext : ObjectId := ⟨"cn.constitution.art8.ruralContext"⟩ =>
                { explanation := "改文后前置的农村范围；1993 年默认覆盖两个并列成分。" }
        | ADP "中",
                { explanation := "把范围附着到所列分类对象。" }
        | PART "的",
                { explanation := "农村中共同限定同一版的各并列项。" }
      | NOUN through .amended1988 as earlyForms  -- AI 层级原文：名词短语｜农村人民公社、农业生产合作社和

        | NOUN export_term ruralCommunesTerm  -- AI 层级原文：名词短语｜农村人民公社
          | NOUN "农村" =>
              model communeScope := ruralOperatingSystem.ruralScope =>
                  { explanation := "早期农村修饰人民公社；不把农村人民公社回填到其他版次。" }
          | NOUN "人民公社" =>
              model communes : ObjectId := ⟨"cn.constitution.art8.ruralPeopleCommunes"⟩ =>
                { explanation := "只在早期原文列入；不把它回填到改文后的经营体制。" }
        | PUNCT "、"
        | NOUN "农业生产合作社" export_term agriculturalCooperativeTerm =>
            model cooperatives : ObjectId := ⟨"cn.constitution.art8.agriculturalProductionCooperatives"⟩ =>
              { explanation := "早期原文明确列举的组织形态。" }
        | CCONJ "和" as earlyCoordination,
                { explanation := "连接人民公社、农业生产合作社与其后的合作经济。" }
      | NOUN retained_from .amended1993 through .amended1993 as householdForm  -- AI 层级原文：名词短语｜家庭联产承包为主的责任制和
        | NOUN export_term contractedResponsibilityTerm  -- AI 层级原文：名词短语｜家庭联产承包为主的责任制
          | VERB .adjunction  -- AI 层级原文：动词短语·修饰｜家庭联产承包为主的
            | NOUN  -- AI 层级原文：名词短语｜家庭联产承包
              | NOUN "家庭" =>
                  model historicHousehold := ruralOperatingSystem.operationHousehold =>
                      { explanation := "指家庭单位；这个旧版责任制不等同于后来的双层体制。" }
              | VERB "联产" =>
                  model outputLink : ObjectId := ⟨"cn.constitution.art8.linkedOutput"⟩ =>
                      { explanation := "联产限定旧版承包责任制，不由本条推定合同指标。" }
              | VERB "承包" =>
                  model historicContracting := ruralOperatingSystem.contracting =>
                      { explanation := "承包是这一版的责任制中的环节，不推定具体合同。" }
            | AUX "为",
                    { explanation := "把主导属性接到家庭联产承包这一整个方式上。" }
            | NOUN "主" =>
                model priority : ObjectId := ⟨"cn.constitution.art8.historicPrimaryMethod"⟩ =>
                    { explanation := "1993 年的为主不等于排除其他合作形式。" }
            | PART "的"
          | NOUN "责任制" =>
              model responsibility : ObjectId := ⟨"cn.constitution.art8.householdContractResponsibility"⟩ =>
                { explanation := "只在 1993 年原句作为并列成分，不替代 1999 年的双层体制。" }
        | CCONJ "和" as historicCoordination,
                { explanation := "连接家庭联产承包责任制与其后的合作经济。" }
      | NOUN  -- AI 层级原文：名词短语｜其他生产、供销、信用、消费等各种形式的合作经济
        | DET "其他" through .amended1988 =>
                { explanation := "在早期条文中指此前两项以外的合作经济形式。" }
        | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜生产、供销、信用、消费等各种形式的
          | NOUN  -- AI 层级原文：名词短语｜生产、供销、信用、消费等各种形式
            | NOUN "生产" =>
                model production : ObjectId := ⟨"cn.constitution.art8.productionCooperation"⟩ =>
                  { explanation := "列举的合作经济形式之一。" }
            | PUNCT "、"
            | NOUN "供销" .conj =>
                model supply : ObjectId := ⟨"cn.constitution.art8.supplyCooperation"⟩ =>
                  { explanation := "列举的合作经济形式之一。" }
            | PUNCT "、"
            | NOUN "信用" .conj =>
                model credit : ObjectId := ⟨"cn.constitution.art8.creditCooperation"⟩ =>
                  { explanation := "列举的合作经济形式之一。" }
            | PUNCT "、"
            | NOUN "消费" .conj =>
                model consumption : ObjectId := ⟨"cn.constitution.art8.consumerCooperation"⟩ =>
                  { explanation := "列举的合作经济形式之一。" }
            | PART "等" =>
                model openExamples : Bool := true =>
                  { explanation := "这组合作经济形式是举例，并未封闭分类。" }
            | DET "各种" =>
                model allForms : CnLaw.LegalModel.ScopeQuantifier :=
                  .universal =>
                    { explanation := "各种涵盖各合作形式，等保留开放列举。" }
            | NOUN "形式" =>
                model ways : ObjectId := ⟨"cn.constitution.art8.cooperativeForms"⟩ =>
                    { explanation := "中心词承接开放的合作形式列举。" }
          | PART "的",
                  { explanation := "形式限定合作经济。" }
        | NOUN "合作" .compound =>
            model cooperationCharacter : ObjectId := ⟨"cn.constitution.art8.cooperationCharacter"⟩ =>
                { explanation := "分类对象须为合作经济，不是所有农村经济。" }
        | NOUN "经济" =>
            model forms : ObjectId := ⟨"cn.constitution.art8.ruralCooperativeEconomy"⟩ =>
              { explanation := "「等」表明形式列举开放，未列明不等于不属于合作经济。" }
    | PUNCT "，"
    | AUX "是" .cop,
            { explanation := "将合作经济归入本句的所有制类别。" }
    | NOUN model classification : NKind := .definition  -- AI 层级原文：名词短语｜社会主义劳动群众集体所有制经济
      | NOUN "社会主义" =>
          model socialistCharacter := stateNature.ideology =>
              { explanation := "限定所分类到的所有制经济，不推断单项产权。" }
      | NOUN .adjunction use_term publicOwnershipFoundation.collectiveOwnershipTerm  -- AI 层级原文：名词短语·修饰｜劳动群众集体所有制
        | NOUN "劳动群众" =>
            model ownersAsGroup := publicOwnershipFoundation.workersAsGroup =>
                { explanation := "复用第六条的集体来源，非事实上的个人成员。" }
        | NOUN "集体" =>
            model collectiveCharacter := publicOwnershipFoundation.collectiveOwner =>
                { explanation := "复用第六条集体归属，不指认任一现实资产。" }
        | NOUN "所有制" =>
            model category := publicOwnershipFoundation.collectiveOwnership =>
              { explanation := "引用第六条的劳动群众集体所有制；在本句作为被分类经济的所有制性质。" }
      | NOUN "经济" =>
          model economicCategoryHead := publicOwnershipFoundation.economicDomain =>
              { explanation := "所分类的是经济，不能把属性当作主体资格。" }
      , { description := "界定农村合作经济的所有制类别，不认定个案财产归属。" }
    | PUNCT "。"

  | S boundedRuralRights source 8 "1"
    -- AI 层级原文：句子｜参加农村集体经济组织的劳动者，有权在法律规定的范围内经营自留地、自留山、家庭副业和饲养自留畜。
    | NOUN .nsubj condition  -- AI 层级原文：名词短语｜参加农村集体经济组织的劳动者
      | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜参加农村集体经济组织的
        | VERB "参加" =>
            model participates : ObjectId := ⟨"cn.constitution.art8.participatesInRuralCollective"⟩ =>
              { explanation := "与农村集体经济组织的参加关系，不当然等同现行法上的登记成员身份。" }
        | NOUN .obj export_term ruralCollectiveOrganizationTerm
          -- AI 层级原文：名词短语｜农村集体经济组织
          | NOUN "农村" .compound =>
              model rightsRuralScope := ruralOperatingSystem.ruralScope =>
                { explanation := "参加对象限于农村集体经济组织，不等同于住在农村。" }
          | NOUN "集体" .compound =>
              model rightsCollectiveScope := ruralOperatingSystem.collectiveScope =>
                { explanation := "限定组织类别，不直接认定集体成员资格。" }
          | NOUN "经济" .compound =>
              model rightsEconomicScope := ruralOperatingSystem.economicScope =>
                { explanation := "指参加关系的经济领域，不能因为是同一个地点就纳入。" }
          | NOUN "组织" =>
              model participatingOrganization : ObjectId := ruralOperatingSystem.actor =>
                { explanation := "沿用参加关系中的组织类别，实际参加仍须证据。" }
          , { description := "参加关系的组织一端；早期版已出现，不把它的定义移到后来新增的第一句。" }
        | PART "的", { explanation := "参加组织限定权利主体，不能仅据住所认定。",
                        value := .term boundedRuralRights.participates }
      | NOUN "劳动者" =>
          model holder : ObjectId := ⟨"cn.constitution.art8.participatingRuralWorker"⟩ =>
            { explanation := "权利主体是满足修饰条件的劳动者，不是任意农村居住人。" }
    | PUNCT "，"
    | VERB  -- AI 层级原文：动词短语｜有权在法律规定的范围内经营自留地、自留山、家庭副业和饲养自留畜
      | VERB "有权" .aux =>
          model modality : NKind := .right =>
            { explanation := "权利覆盖列举的经营和饲养活动，且受共同范围限制。" }
      | VERB  -- AI 层级原文：动词短语｜在法律规定的范围内经营自留地、自留山、家庭副业和饲养自留畜
        | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜在法律规定的范围内
          , { description := "同一法定范围限定经营与饲养；不另猜许可或禁止。",
              adjunctDistribution := .distributive }
          | ADP "在", { explanation := "检查所问动作和对象是否落在同一法定范围里，不借用另一项活动的范围证据。",
                          value := .term boundedRuralRights.statutoryScope }
          | NOUN condition  -- AI 层级原文：名词短语｜法律规定的范围
            | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜法律规定的
              | NOUN "法律" .nsubj =>
                  model scopeLaw : ObjectId := ⟨"cn.constitution.art8.applicableScopeLaw"⟩ =>
                    { explanation := "要求核实适用于所问活动的规范，不以一般“合法”标签代替。" }
              | VERB "规定" =>
                  model scopePrescription : ObjectId := ⟨"cn.constitution.art8.prescribedScope"⟩ =>
                    { explanation := "规范必须确实规定相关活动范围，不能以法源存在代替。" }
              | PART "的", { explanation := "法律规定限定范围的规范依据。" }
            | NOUN "范围" =>
                model statutoryScope : ObjectId := ⟨"cn.constitution.art8.statutoryActivityScope"⟩ =>
                  { explanation := "法定范围须分别核对到动作和对象。" }
            , { description := "整个「法律规定的范围」来自适用规范，不由本款的活动列表代替。" }
          | ADP "内", { explanation := "适用法律确有该范围，并且本项活动已核实在范围内；任一不明按三态处理。" }
        | VERB .any  -- AI 层级原文：动词短语｜经营自留地、自留山、家庭副业和饲养自留畜
          | VERB  -- AI 层级原文：动词短语｜经营自留地、自留山、家庭副业
            | VERB "经营" =>
                model operate : ObjectId := ⟨"cn.constitution.art8.householdOperation"⟩ =>
                  { explanation := "本谓语管辖前三个对象，不把饲养归作家庭副业。" }
            | NOUN .obj  -- AI 层级原文：名词短语｜自留地、自留山、家庭副业
              | NOUN "自留地" export_term retainedPlotTerm =>
                  model land : ObjectId := ⟨"cn.constitution.art8.retainedPlot"⟩ =>
                    { explanation := "经营的对象之一；不从经营权推出土地所有权。" }
              | PUNCT "、"
              | NOUN "自留山" .conj export_term retainedHillTerm =>
                  model hill : ObjectId := ⟨"cn.constitution.art8.retainedHill"⟩ =>
                    { explanation := "与自留地分别列入经营范围。" }
              | PUNCT "、"
              | NOUN .conj export_term householdSidelineTerm  -- AI 层级原文：名词短语｜家庭副业
                | NOUN "家庭" .compound =>
                    model sidelineHousehold := ruralOperatingSystem.operationHousehold =>
                      { explanation := "限定副业是家庭副业，不等同于任意经营。" }
                | NOUN "副业" =>
                    model sidelineHead : ObjectId := ⟨"cn.constitution.art8.householdSideline"⟩ =>
                      { explanation := "与自留地、自留山各为经营对象，不把饲养并入这一名词。" }
                , { description := "经营的第三个对象，不解释为无限范围的营业权。" }
          | CCONJ "和", { explanation := "经营的三项和饲养的一项分别核对，不交叉配对。" }
          | VERB .conj  -- AI 层级原文：动词短语｜饲养自留畜
            | VERB "饲养" =>
                model raise : ObjectId := ⟨"cn.constitution.art8.raiseRetainedLivestock"⟩ =>
                  { explanation := "另一谓语；专门作用于后接自留畜。" }
            | NOUN "自留畜" .obj export_term retainedLivestockTerm =>
                model livestock : ObjectId := ⟨"cn.constitution.art8.retainedLivestock"⟩ =>
                  { explanation := "饲养的对象；该权利也受法律规定范围限制。" }
      , { description := "适用法源、主体条件、经核的法定范围和所列活动都须明确。" }
    | PUNCT "。"

  | S urbanCooperatives source 8 "2"
    -- AI 层级原文：句子｜城镇中的手工业、工业、建筑业、运输业、商业、服务业等行业的各种形式的合作经济，都是社会主义劳动群众集体所有制经济。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜城镇中的手工业、工业、建筑业、运输业、商业、服务业等行业的各种形式的合作经济
      | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜城镇中的
        | NOUN "城镇" =>
            model urban : ObjectId := ⟨"cn.constitution.art8.urbanArea"⟩ =>
              { explanation := "限定本款分类的城镇语境；不把乡村的旧称或单位类型套入。" }
        | ADP "中",
                { explanation := "限定城镇范围。" }
        | PART "的",
                { explanation := "核对分类对象所处地域。" }
      | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜手工业、工业、建筑业、运输业、商业、服务业等行业的
        | NOUN  -- AI 层级原文：名词短语｜手工业、工业、建筑业、运输业、商业、服务业等行业
          | NOUN "手工业" =>
              model handicrafts : ObjectId := ⟨"cn.constitution.art8.handicrafts"⟩ =>
                { explanation := "城镇合作经济例示涉及的行业之一。" }
          | PUNCT "、"
          | NOUN "工业" .conj =>
              model industry : ObjectId := ⟨"cn.constitution.art8.industry"⟩ =>
                { explanation := "与手工业等分别列举。" }
          | PUNCT "、"
          | NOUN "建筑业" .conj =>
              model construction : ObjectId := ⟨"cn.constitution.art8.construction"⟩ =>
                { explanation := "建筑行业中的合作经济是该分类的例子。" }
          | PUNCT "、"
          | NOUN "运输业" .conj =>
              model transport : ObjectId := ⟨"cn.constitution.art8.transport"⟩ =>
                { explanation := "运输行业中的合作经济是该分类的例子。" }
          | PUNCT "、"
          | NOUN "商业" .conj =>
              model commerce : ObjectId := ⟨"cn.constitution.art8.commerce"⟩ =>
                { explanation := "商业行业中的合作经济是该分类的例子。" }
          | PUNCT "、"
          | NOUN "服务业" .conj =>
              model services : ObjectId := ⟨"cn.constitution.art8.services"⟩ =>
                { explanation := "服务行业中的合作经济是该分类的例子。" }
          | PART "等" =>
              model openIndustries := true =>
                { explanation := "行业列举开放，不因一个行业未列名而直接排除其合作经济。" }
          | NOUN "行业" =>
              model industryDomain : ObjectId := ⟨"cn.constitution.art8.industryDomain"⟩ =>
                { explanation := "行业限定合作经济的活动领域，列举仍开放。" }
        | PART "的",
                { explanation := "将行业限定附着到合作经济。" }
      | NOUN  -- AI 层级原文：名词短语｜各种形式的合作经济
        | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜各种形式的
          | DET "各种" =>
              model allUrbanForms :=
                ruralCooperatives.allForms =>
                  { explanation := "各种针对合作形式，并非行业清单封闭。" }
          | NOUN "形式" =>
              model urbanWays := ruralCooperatives.ways =>
                { explanation := "各种形式是同一分类下的方式，不限制为前款列出的四种。" }
          | PART "的",
                  { explanation := "各形式限定合作经济。" }
        | NOUN "合作" .compound =>
            model urbanCooperation := ruralCooperatives.cooperationCharacter =>
              { explanation := "只分类有合作性质的经营体，不把所有城镇企业都归入。" }
        | NOUN "经济" =>
            model form : ObjectId := ⟨"cn.constitution.art8.urbanCooperativeEconomy"⟩ =>
              { explanation := "分类的是这些行业中的合作经济形式，不是相关行业的全部经营体。" }
    | PUNCT "，"
    | VERB model classification : NKind := .definition  -- AI 层级原文：动词短语｜都是社会主义劳动群众集体所有制经济
      | ADV "都" =>
          model quantified : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "在本款条件范围内对各种合作形式逐一分类；「等」并不封闭行业。" }
      | AUX "是" .cop,
              { explanation := "各项合作经济共同归属本句的类别。" }
      | NOUN  -- AI 层级原文：名词短语｜社会主义劳动群众集体所有制经济
        | NOUN "社会主义" =>
            model urbanIdeology := stateNature.ideology =>
              { explanation := "修饰分类结果所指的所有制经济，不等同于资产权属认定。" }
        | NOUN .adjunction use_term publicOwnershipFoundation.collectiveOwnershipTerm  -- AI 层级原文：名词短语·修饰｜劳动群众集体所有制
          | NOUN "劳动群众" =>
              model urbanWorkers := publicOwnershipFoundation.workersAsGroup =>
                { explanation := "复用第六条的劳动群众概念，不认定个案成员。" }
          | NOUN "集体" =>
              model urbanCollective := publicOwnershipFoundation.collectiveOwner =>
                { explanation := "群体归属不是个人产权证明。" }
          | NOUN "所有制" =>
              model category := publicOwnershipFoundation.collectiveOwnership =>
                { explanation := "复用第六条的同一所有制性质，不据此认定单个企业的法律登记。" }
        | NOUN "经济" =>
            model urbanClassHead := publicOwnershipFoundation.economicDomain =>
              { explanation := "分类结果是经济领域的所有制类别。" }
      , { description := "未列名行业不能仅凭不在清单中而排除；仍须核实是城镇合作经济。" }
    | PUNCT "。"

  | S protectAndSupport source 8 "3"
    -- AI 层级原文：句子｜国家保护城乡集体经济组织的合法的权利和利益，鼓励、指导和帮助集体经济的发展。
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state =>
        { explanation := "保护以及促进集体经济发展的共同主体，未指定个案机关。" }
    | VERB model responsibility : NKind := .duty  -- AI 层级原文：动词短语｜保护城乡集体经济组织的合法的权利和利益，鼓励、指导和帮助集体经济的发展
      | VERB  -- AI 层级原文：动词短语｜保护城乡集体经济组织的合法的权利和利益
        | VERB "保护" =>
            model protect : ObjectId := ⟨"cn.constitution.art8.protectCollectiveOrganizations"⟩ =>
              { explanation := "保护对象是这些组织的合法权利和合法利益。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜城乡集体经济组织的合法的权利和利益
          | NOUN .adjunction .nmod condition organizations  -- AI 层级原文：名词短语·修饰｜城乡集体经济组织的
            , { description := "组织归属分别限定权利和利益。", adjunctDistribution := .distributive }
            | NOUN model organizations : ObjectId := ⟨"cn.constitution.art8.urbanAndRuralCollectiveOrganizations"⟩
              -- AI 层级原文：名词短语｜城乡集体经济组织
              | NOUN "城乡" .compound =>
                  model territorialScope : ObjectId := ⟨"cn.constitution.art8.urbanAndRuralScope"⟩ =>
                    { explanation := "城乡都纳入，不能以农村范围排除城镇。" }
              | NOUN "集体" .compound =>
                  model protectedCollective := publicOwnershipFoundation.collectiveOwnership =>
                    { explanation := "此处限定组织类型，而不推定某个组织的权利。" }
              | NOUN "经济" .compound =>
                  model protectedEconomicDomain := publicOwnershipFoundation.economicDomain =>
                    { explanation := "组织必须属于这里所说的集体经济领域。" }
              | NOUN "组织",
                  { explanation := "中心词指应保护的组织类别，不是国有经济。", value := .term protectAndSupport.organizations }
              , { description := "城乡均在保护范围，不等同为某个具名集体组织。" }
            | PART "的", { explanation := "组织是两项保护对象的归属主体。" }
          | ADJ .adjunction condition lawful  -- AI 层级原文：形容词短语·修饰｜合法的
            , { description := "合法性分别限定右侧两项权益。", adjunctDistribution := .distributive }
            | ADJ "合法" =>
                model lawful : ObjectId := ⟨"cn.constitution.art8.lawfulRightsAndInterests"⟩ =>
                  { explanation := "同时修饰权利和利益；每一项的合法性仍须核对。" }
            | PART "的", { explanation := "合法分别限定权利和利益。" }
          | NOUN  -- AI 层级原文：名词短语｜权利和利益
            | NOUN "权利" =>
                model rights : ObjectId := ⟨"cn.constitution.art8.protectedRights"⟩ =>
                  { explanation := "保护对象之一，不能由其他利益的合法性代替。" }
            | CCONJ "和", { explanation := "权利和利益分项核证。" }
            | NOUN "利益" .conj =>
                model interests : ObjectId := ⟨"cn.constitution.art8.protectedInterests"⟩ =>
                  { explanation := "与权利并列，单独核对合法性。" }
        , { description := "两类保护对象分别核对同一类合法性要求；不把它套到后文的促进发展。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜鼓励、指导和帮助集体经济的发展
        | VERB  -- AI 层级原文：动词短语｜鼓励、指导和帮助
          | VERB "鼓励" =>
              model encourage : ObjectId := ⟨"cn.constitution.art8.encourageDevelopment"⟩ =>
                { explanation := "促进发展的方式之一，不等于个案给付或奖励权。" }
          | PUNCT "、"
          | VERB "指导" .conj =>
              model guide : ObjectId := ⟨"cn.constitution.art8.guideDevelopment"⟩ =>
                { explanation := "促进发展的方式之一，不直接创设指令权限。" }
          | CCONJ "和", { explanation := "三个动作共享发展对象。" }
          | VERB "帮助" .conj =>
              model assist : ObjectId := ⟨"cn.constitution.art8.assistDevelopment"⟩ =>
                { explanation := "促进发展的方式之一，本句没有设定具体给付数额。" }
        | NOUN .obj as developmentCharacter  -- AI 层级原文：名词短语｜集体经济的发展
          | NOUN .adjunction .nmod
            -- AI 层级原文：名词短语·修饰｜集体经济的
            | NOUN "集体" .compound =>
                model promotedCollective := publicOwnershipFoundation.collectiveOwnership =>
                  { explanation := "限定扶持对象是集体经济，不把具体组织的合法性条件套过来。" }
            | NOUN "经济" =>
                model promotionDomain := publicOwnershipFoundation.economicDomain =>
                  { explanation := "被促进的是集体经济，不是任一户的个案权益。" }
            | PART "的" .case, { explanation := "发展限于集体经济。" }
          | NOUN "发展" =>
              model development : ObjectId := ⟨"cn.constitution.art8.collectiveEconomicDevelopment"⟩ =>
                { explanation := "发展是鼓励、指导和帮助三个谓语的共同对象。" }
          , { description := "后三项谓语共享集体经济发展这个对象，而不是前一分句的权利和利益。" }
        , { description := "鼓励、指导、帮助都指向集体经济的发展，不是保护组织权利利益的同一谓语。" }
      , { description := "国家承担保护和促进职责，两个分支共享主体，保护范围不延伸到发展行为。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.CollectiveEconomy

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«006-EconomicSystem»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«008-CollectiveEconomy»
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.Tests.Sources.Geometry
import CnLaw.Kernel.Syntax.Tree.Predication
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Kernel.Syntax.Tree.Quantity

open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution GeneralPrinciple EthnicRelations EconomicSystem CollectiveEconomy
open CnLaw.Semantics.Constitution.Tests.Sources

private def inputs8 := [article1,article4,article6,article8]
private def id8 (id : String) : ObjectId := ⟨"cn.constitution.art8." ++ id⟩
private def states8 : List FactStatus := [.established,.negated,.undetermined]
private def early8 (e : Edition) := [.enacted1982,.amended1988].contains e
private def system8 (e : Edition) := [.amended1999,.amended2004,.amended2018].contains e
private def sites8 := (HistoricalCorpus.checkedSites inputs8 article8).getD []
#guard sites8.length == 27
#guard History.supportedEditions.all fun e =>
  (HistoricalCorpus.checkedSitesAt inputs8 article8 e).any fun sites =>
    sites.length == (if system8 e then 5 else 4) &&
    sites.map (·.source.provision.paragraph) ==
      (if system8 e then ["1","1","1","2","3"] else ["1","1","2","3"])

private def history8 (e : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs8).toOption
  let root ← (db.atEdition (article8.key `ruralCooperatives) e).toOption
  let rural := (← (query root `ruralCooperatives).toOption).cursor
  let [subject,comma,copula,category,stop] ← rural.children | none
  let unit := (← (query root `ruralCooperatives.category).toOption).cursor
  let prior := (query root `ruralCooperatives.earlyForms).toOption
  let middle := (query root `ruralCooperatives.householdForm).toOption
  let area := (query root `ruralCooperatives.ruralContext).toOption
  let sourceTerm ← (← (query root `ruralCooperatives.category).toOption).cursor.parent?
  let actual ← (sourceTerm.resolve `publicOwnershipFoundation.collectiveOwnershipTerm).toOption
  guard (subject.node.row.grammar.dependency == some .nsubj &&
    copula.node.row.grammar.dependency == some .cop &&
    prior.isSome == early8 e && middle.isSome == (e == .amended1993) &&
    area.isSome == !(early8 e) && unit.identity == some ⟨"cn.constitution.art6.collectiveOwnershipByWorkers"⟩ &&
    actual.target.edition == e && actual.targetKey == article6.key `publicOwnershipFoundation &&
    comma.spelling == "，" && stop.spelling == "。" && category.modality == some .definition)
  let operating := db.atEdition (article8.key `ruralOperatingSystem) e
  guard (operating.toOption.isSome == system8 e)
  if let .ok s := operating then
    let op := (← (query s `ruralOperatingSystem.implement).toOption).cursor
    let frame ← op.predication.toOption
    let m := (← (query s `ruralOperatingSystem.levelCount).toOption).cursor
    let [number,unit] ← (← m.parent?).children | none
    let actor ← frame.subject.nominalHead.toOption
    let target ← frame.object.nominalHead.toOption
    guard (actor.identity == some (id8 "ruralCollectiveEconomicOrganization") &&
      target.identity == some (id8 "twoTierOperation") &&
      number.id == m.id && number.node.row.grammar.dependency == some .nummod &&
      (← number.binding).meaning == some (.quantityMagnitude 2) &&
      (← unit.binding).meaning == some (.quantityUnit .count) && unit.spelling == "层")
  return true).getD false
#guard History.supportedEditions.all history8

private def rights8 (e : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs8).toOption
  let s ← (db.atEdition (article8.key `boundedRuralRights) e).toOption
  let root := (← (query s `boundedRuralRights).toOption).cursor
  let [subject,_,predicate,_] ← root.children | none
  let [modal,body] ← predicate.children | none
  let [scope,_] ← body.children | none
  let holder := (← (query s `boundedRuralRights.holder).toOption).cursor
  let relation := (← (query s `boundedRuralRights.participates).toOption).cursor
  let group := (← (query s `boundedRuralRights.participatingOrganization).toOption).cursor
  let law := (← (query s `boundedRuralRights.scopeLaw).toOption).cursor
  let prescription := (← (query s `boundedRuralRights.scopePrescription).toOption).cursor
  let range := (← (query s `boundedRuralRights.statutoryScope).toOption).cursor
  let operated := (← (query s `boundedRuralRights.operate).toOption).cursor
  let raised := (← (query s `boundedRuralRights.raise).toOption).cursor
  let op ← operated.predication.toOption
  let ra ← raised.predication.toOption
  let ots ← op.targets.toOption
  let rts ← ra.targets.toOption
  let targets := ots ++ rts
  guard (subject.id == op.subject.id && subject.id == ra.subject.id &&
    modal.modality == some .right && op.modality == some .right && ra.modality == some .right &&
    holder.identity == some (id8 "participatingRuralWorker") &&
    relation.identity == some (id8 "participatesInRuralCollective") &&
    group.identity == some (id8 "ruralCollectiveEconomicOrganization") &&
    law.identity == some (id8 "applicableScopeLaw") &&
    prescription.identity == some (id8 "prescribedScope") &&
    range.identity == some (id8 "statutoryActivityScope") &&
    (← targets.mapM fun t => do return (← t.member.nominalHead.toOption).identity) ==
      ["retainedPlot","retainedHill","householdSideline","retainedLivestock"].map (some ∘ id8) &&
    ots.length == 3 && rts.length == 1 &&
    targets.all (fun t => t.modifiers.map (·.id) == [scope.id]))
  let demands ← targets.mapM fun t => (t.scopedDemand (100 : Nat)).toOption
  for target in targets, demand in demands do
    let object ← (← target.member.nominalHead.toOption).objectId.toOption
    let action ← target.frame.predicate.objectId.toOption
    guard (demand.participation ==
        ⟨s.record.site,relation.id,100,.relation (id8 "participatingRuralWorker")
          (id8 "participatesInRuralCollective") (id8 "ruralCollectiveEconomicOrganization")⟩ &&
      demand.prescription ==
        ⟨s.record.site,prescription.id,100,.relation (id8 "applicableScopeLaw")
          (id8 "prescribedScope") (id8 "statutoryActivityScope")⟩ &&
      demand.application ==
        ⟨s.record.site,target.member.id,100,.withinScope (id8 "statutoryActivityScope") action object⟩)
    for source in demands do
      guard (states8.all fun a => states8.all fun b => states8.all fun c =>
        demand.evaluate [(source.participation,a),(source.prescription,b),(source.application,c)] ==
          a.and (b.and (if source.application == demand.application then c else .undetermined)))
    let yes : Observations Nat := [(demand.participation,.established),
      (demand.prescription,.established),(demand.application,.established)]
    for key in [demand.participation,demand.prescription,demand.application] do
      let rest := yes.filter (·.1 != key)
      guard (demand.evaluate rest == .undetermined &&
        demand.evaluate ((key,.established)::yes) == .undetermined &&
        demand.evaluate (({key with instanceId := 101},.established)::rest) == .undetermined &&
        demand.evaluate (({key with occurrence := key.occurrence + 1},.established)::rest) == .undetermined &&
        demand.evaluate (({key with role := (FactRole.withinScope (id8 "wrongScope") (id8 "wrongAction") (id8 "wrongMember"))},.established)::rest) == .undetermined)
  return targets.all fun target => targets.all fun evidenceTarget =>
    states8.all fun eligible => states8.all fun within =>
      let evidence := fun (q a o : Cursor s) =>
        if q.id == scope.id && a.id == evidenceTarget.frame.predicate.id &&
          o.id == evidenceTarget.member.id then within else .undetermined
      target.evaluate eligible evidence ==
        eligible.and (if target.member.id == evidenceTarget.member.id then within else .undetermined)
  ).getD false
#guard History.supportedEditions.all rights8

private def protection8 (e : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs8).toOption
  let s ← (db.atEdition (article8.key `protectAndSupport) e).toOption
  let action := (← (query s `protectAndSupport.protect).toOption).cursor
  let frame ← action.predication.toOption
  let targets ← frame.targets.toOption
  let [org,lawful,_] ← frame.object.children | none
  guard (frame.modality == some .duty && targets.map (·.member.identity) ==
    [some (id8 "protectedRights"),some (id8 "protectedInterests")] &&
    targets.all (fun t => t.modifiers.map (·.id) == [org.id,lawful.id]))
  for v in [`encourage,`guide,`assist] do
    let p ← (← (query s (`protectAndSupport ++ v)).toOption).cursor.predication.toOption
    let t ← p.targets.toOption
    let [only] := t | none
    guard (p.subject.id == frame.subject.id && p.modality == some .duty &&
      (← only.member.nominalHead.toOption).identity == some (id8 "collectiveEconomicDevelopment") &&
      !only.modifiers.any (fun m => m.id == org.id || m.id == lawful.id))
  return targets.all fun t => targets.all fun other =>
    states8.all fun first => states8.all fun second => states8.all fun subject =>
      other.evaluate subject (fun q a o =>
        if a.id != action.id || o.id != t.member.id then .undetermined
        else if q.id == org.id then first else if q.id == lawful.id then second else .undetermined) ==
      subject.and (if other.member.id == t.member.id then first.and second else .undetermined)
  ).getD false
#guard History.supportedEditions.all protection8

private def classifications8 (e : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs8).toOption
  for owner in [`ruralCooperatives,`urbanCooperatives] do
    let s ← (db.atEdition (article8.key owner) e).toOption
    let rural := owner == `ruralCooperatives
    let names := if rural then [`production,`supply,`credit,`consumption]
      else [`handicrafts,`industry,`construction,`transport,`commerce,`services]
    let nodes ← names.mapM fun k => do return (← (query s (owner ++ k)).toOption).cursor
    let quant := (← (query s (owner ++ if rural then `allForms else `quantified)).toOption).cursor
    let extent := (← (query s (owner ++ if rural then `openExamples else `openIndustries)).toOption).cursor
    let category := (← (query s (owner ++ `category)).toOption).cursor
    guard ((nodes.map Cursor.id).Pairwise (· < ·) &&
      (← quant.binding).meaning == some (.quantifier .universal) &&
      (← extent.binding).meaning == some (.boolean true) &&
      category.identity == some ⟨"cn.constitution.art6.collectiveOwnershipByWorkers"⟩)
    if !rural then
      let subject := (← (query s `urbanCooperatives.form).toOption).cursor
      let root := (← (query s owner).toOption).cursor
      let [_,_,defn,_] ← root.children | none
      let features ← [`urban,`industryDomain,`urbanWays,`urbanCooperation].mapM fun k =>
        return (← (query s (owner ++ k)).toOption).cursor
      let [a,b,c,d] := features | none
      guard (states8.all fun sa => states8.all fun sb => states8.all fun sc => states8.all fun sd =>
        let status := sa.and (sb.and (sc.and sd))
        (defn.assessClassification subject category (fun feature target =>
          if target.id != subject.id then .undetermined
          else if feature.id == a.id then sa else if feature.id == b.id then sb
          else if feature.id == c.id then sc else if feature.id == d.id then sd else .undetermined)).toOption ==
          some (status, if status == .established then category.identity else none))
      guard ((defn.assessClassification category subject (fun _ _ => .established)).toOption.isNone)
  return true).getD false
#guard History.supportedEditions.all classifications8

private def crossEdition8 (requested supplied : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs8).toOption
  for owner in [`ruralCooperatives,`urbanCooperatives,`boundedRuralRights,`protectAndSupport] do
    let k := article8.key owner
    let a ← (db.atEdition k requested).toOption
    let b ← (db.atEdition k supplied).toOption
    guard (validate a b.record.site b.record.tree.rows == (requested == supplied))
  return true).getD false
#guard History.supportedEditions.all fun a => History.supportedEditions.all (crossEdition8 a)

-- A deliberately different but independently authorized annotation must
-- still not borrow roles, mode or scope from its neighboring action.
private def mutate8 (e : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs8).toOption
  let k := article8.key `boundedRuralRights
  let s ← (db.atEdition k e).toOption
  let root := (← (query s `boundedRuralRights).toOption).cursor
  let [subject,_,pred,_] ← root.children | none
  let [modal,body] ← pred.children | none
  let [scope,_] ← body.children | none
  let livestock := (← (query s `boundedRuralRights.livestock).toOption).cursor
  for mode in List.range 5 do
    let rows := s.record.tree.rows.zipIdx.map fun (r,i) =>
      if mode == 0 && i == subject.id then {r with grammar.dependency := some .obj}
      else if mode == 1 && i == modal.id then {r with grammar.dependency := some .conj}
      else if mode == 2 && i == modal.id then {r with value := none}
      else if mode == 3 && i == livestock.id then {r with grammar.dependency := some .obl}
      else if mode == 4 && i == scope.id then {r with grammar.distribution := .unresolved}
      else r
    let tree ← certify rows
    guard (tree.index.text == s.record.tree.index.text && !validate s s.record.site rows)
    let alternate (id : ProvisionId) (edition : Edition) : Except Failure (CnLaw.Syntax.Static.Record Label Bindings) :=
      if id == k && edition == e then .ok ⟨s.record.site,tree⟩ else db.record id edition
    let modified : Registry Edition := {db with record := alternate}
    let chosen ← (modified.atEdition k e).toOption
    for actor in [`boundedRuralRights.operate,`boundedRuralRights.raise] do
      let verb := (← (query chosen actor).toOption).cursor
      let frame := verb.predication.toOption
      if mode == 0 then guard frame.isNone
      else if mode == 1 || mode == 2 then guard ((frame.bind Predication.modality).isNone)
      else if mode == 3 && actor == `boundedRuralRights.raise then
        guard ((frame.bind (fun p => p.targets.toOption)).all (fun ts => !(ts.any (·.member.id == livestock.id))))
      else if mode == 4 then guard ((frame.bind (fun p => p.targets.toOption)).all (fun ts =>
        !(ts.any (fun t => t.modifiers.any (·.id == scope.id)))))
  return true).getD false
#guard History.supportedEditions.all mutate8

open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution GeneralPrinciple EthnicRelations EconomicSystem CollectiveEconomy
open CnLaw.Semantics.Constitution.Tests.Sources

private def sourceInputs8 := [article1,article4,article6,article8]
private def historicalFeatures8 (e : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor sourceInputs8).toOption
  let c ← (db.atEdition (article8.key `ruralCooperatives) e).toOption
  let early := [Edition.enacted1982,.amended1988].contains e
  let transitional := e == .amended1993
  for name in [`communeScope,`communes,`cooperatives,`earlyCoordination] do
    guard ((query c (`ruralCooperatives ++ name)).toOption.isSome == early)
  for name in [`historicHousehold,`outputLink,`historicContracting,`priority,`responsibility,`historicCoordination] do
    guard ((query c (`ruralCooperatives ++ name)).toOption.isSome == transitional)
  let geometry ← Geometry.ofIndex c.record.tree.index
  let exports := c.record.tree.index.nodes.toList.zipIdx.filterMap fun (node,i) =>
    if node.row.exports.isEmpty then none else (geometry.positions[i]?).map geometry.text
  guard (exports.contains "农村人民公社" == early &&
    exports.contains "农业生产合作社" == early &&
    exports.contains "家庭联产承包为主的责任制" == transitional)
  let r ← (db.atEdition (article8.key `boundedRuralRights) e).toOption
  let rg ← Geometry.ofIndex r.record.tree.index
  let terms := r.record.tree.index.nodes.toList.zipIdx.filterMap fun (node,i) =>
    if node.row.exports.isEmpty then none else (rg.positions[i]?).map rg.text
  guard (["农村集体经济组织","自留地","自留山","家庭副业","自留畜"].all terms.contains)
  if let .ok s := db.atEdition (article8.key `ruralOperatingSystem) e then
    let features := (← (query s `ruralOperatingSystem.systemFeatures).toOption).cursor
    let [foundation,comma,combination] ← features.children | none
    let [household,copula,basis] ← foundation.children | none
    let modes := (← (query s `ruralOperatingSystem.operationModes).toOption).cursor
    let [unified,separate] ← modes.children | none
    let op := (← (query s `ruralOperatingSystem.implement).toOption).cursor
    let frame ← op.predication.toOption
    let [modifier,head] ← frame.object.children | none
    let number := (← (query s `ruralOperatingSystem.levelCount).toOption).cursor
    let measure ← (← number.parent?).measure.toOption
    guard (modifier.node.row.grammar.dependency == some .acl &&
      modifier.node.start ≤ features.id && features.id ≤ modifier.id &&
      (← head.nominalHead.toOption).identity == some ⟨"cn.constitution.art8.twoTierOperation"⟩ &&
      household.node.row.grammar.dependency == some .nsubj && copula.node.row.grammar.dependency == some .cop &&
      household.identity == some ⟨"cn.constitution.art8.householdContractOperation"⟩ &&
      basis.identity == some ⟨"cn.constitution.art8.householdOperationBasis"⟩ &&
      combination.identity == some ⟨"cn.constitution.art8.integratedCollectiveAndSeparateOperation"⟩ &&
      combination.node.row.grammar.dependency == some .conj &&
      comma.spelling == "、" && unified.identity == some ⟨"cn.constitution.art8.unifiedOperation"⟩ &&
      separate.identity == some ⟨"cn.constitution.art8.separateOperation"⟩ &&
      separate.node.row.grammar.dependency == some .conj &&
      measure.number.id == number.id && measure.number.id != measure.unit.id &&
      measure.amount == 2 && measure.scale == .count)
  let p ← (db.atEdition (article8.key `protectAndSupport) e).toOption
  let goal := (← (query p `protectAndSupport.developmentCharacter).toOption).cursor
  let [domain,development] ← goal.children | none
  let [collective,economic,_] ← domain.children | none
  return domain.node.row.grammar.dependency == some .nmod &&
    collective.node.row.grammar.dependency == some .compound &&
    collective.identity == some ⟨"cn.constitution.art6.collectiveOwnershipByWorkers"⟩ &&
    economic.identity == some ⟨"cn.constitution.art6.economicDomain"⟩ &&
    development.identity == some ⟨"cn.constitution.art8.collectiveEconomicDevelopment"⟩
  ).getD false
#guard History.supportedEditions.all historicalFeatures8
CNLAW-END-TESTS -/
