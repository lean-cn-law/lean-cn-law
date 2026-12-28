import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«006-EconomicSystem»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»

/-!
# 宪法总纲：集体经济与农村劳动者的经营权

农村经济的分类及经营体制有沿革；有权经营和饲养的句子在 1999 年顺移，
正文不变。区分权利资格、依法限定的活动、具体权属、组织成员身份和国家
对集体经济的保障与促进；不由本条直接认定登记或个案审批。
-/

namespace CnLaw.Semantics.Constitution.CollectiveEconomy

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.EconomicSystem (publicOwnershipFoundation)
open CnLaw.Semantics.Constitution.EthnicRelations

formalized_article article8
  retained_from .enacted1982
  where
  | S ruralOperatingSystem source 8 "1" retained_from .amended1999 model operatingSystem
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
         scopeNote := "1993 年改写前置对象，1999 年分设经营体制条句；「等」不封闭合作形式。",
         value := do
           guard (socialistCharacter == stateNature.ideology &&
             ownersAsGroup == publicOwnershipFoundation.workersAsGroup &&
             collectiveCharacter == publicOwnershipFoundation.collectiveOwner &&
             economicCategoryHead == publicOwnershipFoundation.economicDomain)
           subjectRange (fun item => classifiedAs item category) })
    | NOUN model subjectRange :=
      -- AI 层级原文：名词短语｜农村人民公社、农业生产合作社和其他生产、供销、信用、消费等各种形式的合作经济
        (fun (classify : ObjectId → PropertyAttribution ObjectId ObjectId) => do
          let (named, coordinate) ← match earlyForms, householdForm, ruralRange.isSome with
            | some (scope, listed, joinForms), none, false => do
              guard (scope == ruralOperatingSystem.ruralScope)
              pure (listed, joinForms)
            | none, some (priorityOfContract, responsibility, joinForms), true => do
              guard (priorityOfContract.subject ==
                (ruralOperatingSystem.operationHousehold, ruralCooperatives.outputLink,
                  ruralOperatingSystem.contracting) &&
                priorityOfContract.property == ruralCooperatives.priority)
              pure ([responsibility], joinForms)
            | none, none, true => pure ([], List.concat)
            | _, _, _ => none
          guard (ways == ruralCooperatives.ways && cooperationCharacter == ruralCooperatives.cooperationCharacter)
          let qualified := formQualifier ways forms
          let ownership := classify qualified.subject
          let subjects := coordinate named ownership.subject
          guard (subjects == named ++ [ownership.subject])
          guard (otherCooperatives.isSome == !ruralRange.isSome &&
            otherCooperatives.all fun (other : List ObjectId → ObjectId → Bool) =>
              other named ownership.subject)
          guard (allForms == LegalModel.ScopeQuantifier.universal && qualified.property == ways)
          let scope ← match ruralRange with
            | none => some none
            | some distribute => do
              let rows : List (PropertyAttribution ObjectId ObjectId) := distribute subjects
              guard (rows.map PropertyAttribution.subject == named ++ [forms] &&
                rows.all (fun row => PropertyAttribution.property row == ruralCooperatives.ruralContext))
              pure (rows.head?.map PropertyAttribution.property)
          return (named, [production, supply, credit, consumption], ownership.subject,
            ownership.property, openExamples, scope))
      | ADP .adjunction retained_from .amended1993 model ruralRange := (qualifyRange (withinArea ruralContext))
        -- AI 层级原文：介词短语·修饰｜农村中的
        | NOUN "农村" =>
            model ruralContext : ObjectId := ⟨"cn.constitution.art8.ruralContext"⟩ =>
                { explanation := "改文后前置的农村范围；1993 年默认覆盖两个并列成分。" }
        | ADP "中" =>
            model withinArea : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) :=
              (fun aspect head => ⟨head, aspect⟩) =>
                { explanation := "把范围附着到所列分类对象。" }
        | PART "的" =>
            model qualifyRange : ((ObjectId → PropertyAttribution ObjectId ObjectId) → List ObjectId → List (PropertyAttribution ObjectId ObjectId)) :=
              (fun withinArea subjects => subjects.map withinArea) =>
                { explanation := "农村中共同限定同一版的各并列项。" }
      | NOUN through .amended1988  -- AI 层级原文：名词短语｜农村人民公社、农业生产合作社和
        model earlyForms := (communeScope, [communes, cooperatives], earlyCoordination)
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
        | CCONJ "和" =>
            model earlyCoordination : (List ObjectId → ObjectId → List ObjectId) :=
              List.concat =>
                { explanation := "连接人民公社、农业生产合作社与其后的合作经济。" }
      | NOUN retained_from .amended1993 through .amended1993  -- AI 层级原文：名词短语｜家庭联产承包为主的责任制和
        model householdForm :=
          (madePrimary (historicHousehold, outputLink, historicContracting) priority,
            responsibility, historicCoordination)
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
            | AUX "为" =>
                model madePrimary :
                  (ObjectId × ObjectId × ObjectId → ObjectId →
                    PropertyAttribution (ObjectId × ObjectId × ObjectId) ObjectId) :=
                  (fun method degree => ⟨method, degree⟩) =>
                    { explanation := "把主导属性接到家庭联产承包这一整个方式上。" }
            | NOUN "主" =>
                model priority : ObjectId := ⟨"cn.constitution.art8.historicPrimaryMethod"⟩ =>
                    { explanation := "1993 年的为主不等于排除其他合作形式。" }
            | PART "的"
          | NOUN "责任制" =>
              model responsibility : ObjectId := ⟨"cn.constitution.art8.householdContractResponsibility"⟩ =>
                { explanation := "只在 1993 年原句作为并列成分，不替代 1999 年的双层体制。" }
        | CCONJ "和" =>
            model historicCoordination : (List ObjectId → ObjectId → List ObjectId) :=
              List.concat =>
                { explanation := "连接家庭联产承包责任制与其后的合作经济。" }
      | NOUN  -- AI 层级原文：名词短语｜其他生产、供销、信用、消费等各种形式的合作经济
        | DET "其他" through .amended1988 =>
            model otherCooperatives : (List ObjectId → ObjectId → Bool) :=
              (fun listed remaining => !listed.contains remaining) =>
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
          | PART "的" =>
              model formQualifier : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) :=
                (fun aspect head => ⟨head, aspect⟩) =>
                  { explanation := "形式限定合作经济。" }
        | NOUN "合作" =>
            model cooperationCharacter : ObjectId := ⟨"cn.constitution.art8.cooperationCharacter"⟩ =>
                { explanation := "分类对象须为合作经济，不是所有农村经济。" }
        | NOUN "经济" =>
            model forms : ObjectId := ⟨"cn.constitution.art8.ruralCooperativeEconomy"⟩ =>
              { explanation := "「等」表明形式列举开放，未列明不等于不属于合作经济。" }
    | PUNCT "，"
    | AUX "是" =>
        model classifiedAs : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) :=
          (fun subject category => ⟨subject, category⟩) =>
            { explanation := "将合作经济归入本句的所有制类别。" }
    | NOUN  -- AI 层级原文：名词短语｜社会主义劳动群众集体所有制经济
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
      , { description := "界定农村合作经济的所有制类别，不认定个案财产归属。"
          formalization := fun node =>
            model classification : NKind := .definition => node }
    | PUNCT "。"

  | S boundedRuralRights source 8 "1"
    -- AI 层级原文：句子｜参加农村集体经济组织的劳动者，有权在法律规定的范围内经营自留地、自留山、家庭副业和饲养自留畜。
    model rule := boundedRuralRights.modality
    | NOUN .nsubj condition  -- AI 层级原文：名词短语｜参加农村集体经济组织的劳动者
      | VERB .adjunction  -- AI 层级原文：动词短语·修饰｜参加农村集体经济组织的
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
      | VERB "有权" =>
          model modality : NKind := .right =>
            { explanation := "权利覆盖列举的经营和饲养活动，且受共同范围限制。" }
      | VERB  -- AI 层级原文：动词短语｜在法律规定的范围内经营自留地、自留山、家庭副业和饲养自留畜
        | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜在法律规定的范围内
          , { description := "同一法定范围限定经营与饲养；不另猜许可或禁止。",
              adjunctDistribution := .distributive }
          | ADP "在", { explanation := "检查所问动作和对象是否落在同一法定范围里，不借用另一项活动的范围证据。",
                          value := .term boundedRuralRights.statutoryScope }
          | NOUN condition  -- AI 层级原文：名词短语｜法律规定的范围
            | VERB .adjunction  -- AI 层级原文：动词短语·修饰｜法律规定的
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
              | NOUN .conj export_term householdSidelineTerm as sidelineCharacter : (PropertyAttribution ObjectId ObjectId)  -- AI 层级原文：名词短语｜家庭副业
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
    | NOUN  -- AI 层级原文：名词短语｜城镇中的手工业、工业、建筑业、运输业、商业、服务业等行业的各种形式的合作经济
      | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜城镇中的
        | NOUN "城镇" =>
            model urban : ObjectId := ⟨"cn.constitution.art8.urbanArea"⟩ =>
              { explanation := "限定本款分类的城镇语境；不把乡村的旧称或单位类型套入。" }
        | ADP "中" =>
            model withinTown := ruralCooperatives.withinArea =>
                { explanation := "限定城镇范围。" }
        | PART "的" =>
            model areaRequirement : ((ObjectId → FactStatus) → PropertyAttribution ObjectId ObjectId → FactStatus) :=
              (fun known location => known location.property) =>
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
        | PART "的" =>
            model industryQualifier : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) :=
              (fun aspect head => ⟨head, aspect⟩) =>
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
          | PART "的" =>
              model urbanFormQualifier := ruralCooperatives.formQualifier =>
                  { explanation := "各形式限定合作经济。" }
        | NOUN "合作" =>
            model urbanCooperation := ruralCooperatives.cooperationCharacter =>
              { explanation := "只分类有合作性质的经营体，不把所有城镇企业都归入。" }
        | NOUN "经济" =>
            model form : ObjectId := ⟨"cn.constitution.art8.urbanCooperativeEconomy"⟩ =>
              { explanation := "分类的是这些行业中的合作经济形式，不是相关行业的全部经营体。" }
    | PUNCT "，"
    | VERB  -- AI 层级原文：动词短语｜都是社会主义劳动群众集体所有制经济
      | ADV "都" =>
          model quantified : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "在本款条件范围内对各种合作形式逐一分类；「等」并不封闭行业。" }
      | AUX "是" =>
          model urbanClassification := ruralCooperatives.classifiedAs =>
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
      , { description := "未列名行业不能仅凭不在清单中而排除；仍须核实是城镇合作经济。"
          formalization := fun node =>
            model classification : NKind := .definition =>
            model classifiedFormCharacter :
              (PropertyAttribution ObjectId (ObjectId × ObjectId × ObjectId)) :=
              ⟨urbanCooperatives.form, (urbanCooperatives.industryDomain,
                urbanCooperatives.urbanWays, urbanCooperatives.urbanCooperation)⟩ =>
            model classifiedOwnershipCharacter :
              (PropertyAttribution ObjectId (ObjectId × ObjectId × ObjectId × ObjectId)) :=
              ⟨urbanCooperatives.category, (urbanCooperatives.urbanIdeology, urbanCooperatives.urbanWorkers,
                urbanCooperatives.urbanCollective, urbanCooperatives.urbanClassHead)⟩ =>
            model ownershipFor : Observation.OutcomeQuery Bool (ObjectId → FactStatus) ObjectId :=
              (fun (isListed : Bool) verify =>
                (fun (classified : PropertyAttribution ObjectId ObjectId) =>
                  Observation.conclusion
                    (if urbanCooperatives.quantified != .universal || urbanCooperatives.allUrbanForms != .universal then .undetermined
                     else if !isListed && !urbanCooperatives.openIndustries then .negated
                     else Observation.read classified.subject verify)
                    classified.property)
                  (urbanCooperatives.urbanClassification urbanCooperatives.form urbanCooperatives.category)) =>
            model ownershipForIndustryScope :=
              (fun listed known verify =>
                ownershipFor listed fun form =>
                  (fun (check : PropertyAttribution ObjectId ObjectId → FactStatus) =>
                    FactStatus.all [urbanCooperatives.areaRequirement known (urbanCooperatives.withinTown urbanCooperatives.urban form),
                      check (urbanCooperatives.industryQualifier urbanCooperatives.industryDomain form),
                      check (urbanCooperatives.urbanFormQualifier urbanCooperatives.urbanWays form),
                      Observation.read (urbanCooperatives.urbanCooperation, form) verify])
                    (fun row => Observation.read (row.property, row.subject) verify)) => node }
    | PUNCT "。"

  | S protectAndSupport source 8 "3"
    -- AI 层级原文：句子｜国家保护城乡集体经济组织的合法的权利和利益，鼓励、指导和帮助集体经济的发展。
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state =>
        { explanation := "保护以及促进集体经济发展的共同主体，未指定个案机关。" }
    | VERB  -- AI 层级原文：动词短语｜保护城乡集体经济组织的合法的权利和利益，鼓励、指导和帮助集体经济的发展
      | VERB  -- AI 层级原文：动词短语｜保护城乡集体经济组织的合法的权利和利益
        | VERB "保护" =>
            model protect : ObjectId := ⟨"cn.constitution.art8.protectCollectiveOrganizations"⟩ =>
              { explanation := "保护对象是这些组织的合法权利和合法利益。" }
        | NOUN model protection := protectAndSupport.protect  -- AI 层级原文：名词短语｜城乡集体经济组织的合法的权利和利益
          | NOUN .adjunction condition organizations  -- AI 层级原文：名词短语·修饰｜城乡集体经济组织的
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
      , { description := "国家承担保护和促进职责，两个分支共享主体，保护范围不延伸到发展行为。"
          formalization := fun node =>
            model responsibility : NKind := .duty => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.CollectiveEconomy

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Query.Quantifiers
import CnLaw.Kernel.Syntax.Query.SourceQueries.Relations
import CnLaw.Kernel.Syntax.Query.SourceQueries.Cases
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«008-CollectiveEconomy»
import CnLaw.Kernel.Syntax.Tree.SharedAdjunct

open CnLaw CnLaw.Syntax CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.CollectiveEconomy

private def editions : List Edition :=
  [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018]
private def rows := article8.reviewProjection.get.sentences
private def textOfRight := boundedRuralRights.model.reading.source.quotation
private def paragraphOne (edition : String) := rows.filter fun row =>
  row.source.provision.edition == edition && row.source.provision.paragraph == "1"

#guard ruralCooperatives.classification == .definition
#guard urbanCooperatives.classification == .definition
#guard protectAndSupport.responsibility == .duty
#guard rows.length == 27
#guard ((paragraphOne "1993-03-29")[1]?).any fun row =>
  row.source.quotation == textOfRight && row.legacyDeclarationKey == `boundedRuralRights
#guard ((paragraphOne "1999-03-15")[2]?).any fun row =>
  row.source.quotation == textOfRight && row.legacyDeclarationKey == `boundedRuralRights
#guard ((paragraphOne "1999-03-15")[1]?).any fun row =>
  row.source.quotation != textOfRight && row.legacyDeclarationKey == `ruralCooperatives
#guard ((paragraphOne "1993-03-29")[1]?).map (·.key) !=
  ((paragraphOne "1999-03-15")[2]?).map (·.key)
private def rightsRows := rows.filter (·.source.quotation == textOfRight)
#guard rightsRows.length == 6
#guard rightsRows.all fun row =>
  let edges := row.sharedAdjunctAttachments
  edges.length == 2 && (edges.map (·.target)).eraseDups.length == 2 &&
  edges.all (·.distribution == .distributive)

private def rule := boundedRuralRights.model.expected.rule
open CnLaw.Objects in
private def actualRange (force : Organization.FactStatus)
    (eligible : ObjectId → ObjectId → ObjectId → Organization.FactStatus)
    (sourced : Option (ObjectId → ObjectId → Organization.FactStatus))
    (within : ObjectId → ObjectId → ObjectId → Organization.FactStatus) (action target : ObjectId) :=
  (boundedRuralRights.rule.query.evaluate
    (⟨force, ⟨eligible, sourced, within, action, target⟩⟩ : RuleCase ActivityRangeEvidence)).toOption.map (·.status)

open CnLaw.Objects in
private def rightFor (force : Organization.FactStatus) (eligible within : ObjectId → ObjectId → ObjectId → Organization.FactStatus)
    (action target : ObjectId) :=
  actualRange force eligible none within action target

open CnLaw.Objects in
private def rightForScopeSource (force : Organization.FactStatus)
    (eligible : ObjectId → ObjectId → ObjectId → Organization.FactStatus)
    (sourced : ObjectId → ObjectId → Organization.FactStatus)
    (within : ObjectId → ObjectId → ObjectId → Organization.FactStatus) (action target : ObjectId) :=
  actualRange force eligible (some sourced) within action target

open CnLaw.Objects in
private def byActivityKey (worker legal operate raise : Organization.FactStatus) (key : ObjectId) :=
  if key == boundedRuralRights.holder then worker
  else if key == boundedRuralRights.statutoryScope then legal
  else if key == boundedRuralRights.operate then operate
  else if key == boundedRuralRights.raise then raise else .negated

#guard rule.activeStatus (.established, byActivityKey .established .negated .established .negated) == .negated
#guard rule.activeStatus (.established, byActivityKey .undetermined .established .established .negated) == .undetermined
#guard match rule.conclusion (.established, byActivityKey .established .established .established .negated) with
  | .ok .right => true
  | _ => false

#guard (ruralCooperatives.modelAt .enacted1982).any (fun m => m.expected.1.length == 2)
#guard (ruralCooperatives.modelAt .amended1993).any (fun m => m.expected.1.length == 1)
#guard (ruralCooperatives.modelAt .amended1999).any (fun m => m.expected.1.isEmpty)
#guard (ruralCooperatives.modelAt .enacted1982).any fun m =>
  let (_, _, _, _, _, scope) := m.expected
  scope.isNone
#guard [Edition.amended1993, .amended1999, .amended2004, .amended2018].all fun edition =>
  (ruralCooperatives.modelAt edition).any fun m =>
    let (_, _, _, _, _, scope) := m.expected
    scope == some ruralCooperatives.ruralContext
#guard ((paragraphOne "1993-03-29")[0]?).any fun row =>
  row.tree.subtrees.any fun node =>
    node.children.map (fun child => String.join ((PhraseStructure.Tree.terminals child).map (·.2))) ==
      ["农村中的", "家庭联产承包为主的责任制和", "生产、供销、信用、消费等各种形式的合作经济"]
#guard (ruralCooperatives.termOccurrencesAt .amended1993).any (fun e =>
  e.declaresTerm && e.spelling == "家庭联产承包为主的责任制")
#guard !(ruralCooperatives.termOccurrencesAt .amended2018).any (fun e =>
  e.declaresTerm && e.spelling == "家庭联产承包为主的责任制")


#guard (ruralOperatingSystem.operatingSystem.subjectBinding?.bind (·.value)) == some ruralOperatingSystem.actor
#guard ruralOperatingSystem.operatingSystem.predicate == some ruralOperatingSystem.implement
#guard ruralOperatingSystem.operatingSystem.membersAt? .obj == some [ruralOperatingSystem.system]
open ruralOperatingSystem in
#guard (operatingSystem.argumentAt? .obj).any fun argument =>
  argument.nominalStructure.any fun member =>
    member.headBinding.any (fun head =>
      head.value == some system &&
      member.attachments.any (fun edge =>
        edge.governed == some head && edge.role == .acl &&
          (ruralOperatingSystem.syntax.nominalPredicateGroup? head edge.role edge.attachment).any
            (fun group => group.target == head && group.predicates == systemFeatures)))
#guard ruralOperatingSystem.systemFeatures.length == 2 &&
  (ruralOperatingSystem.systemFeatures[0]?).any (fun frame =>
    frame.subjectBinding?.bind (·.value) == some ruralOperatingSystem.householdOperation &&
    frame.predicate == some ruralOperatingSystem.basis) &&
  (ruralOperatingSystem.systemFeatures[1]?).any
    (fun frame => frame.predicate == some ruralOperatingSystem.integration)
#guard boundedRuralRights.participatingOrganization == ruralOperatingSystem.actor
#guard (boundedRuralRights.termEntries.get.filter (·.declaresTerm)).any (fun e =>
  e.spelling == "农村集体经济组织" && e.source.provision.edition == "1982-12-04")

#guard [(boundedRuralRights.operate, boundedRuralRights.land),
        (boundedRuralRights.operate, boundedRuralRights.hill),
        (boundedRuralRights.operate, boundedRuralRights.sidelineHead),
        (boundedRuralRights.raise, boundedRuralRights.livestock)].all fun (action, target) =>
  rightFor .established
    (fun holder relation organization =>
      if (holder, relation, organization) ==
          (boundedRuralRights.holder, boundedRuralRights.participates, boundedRuralRights.participatingOrganization)
      then .established else .undetermined)
    (fun scope a t =>
      if scope == boundedRuralRights.statutoryScope && a == action && t == target
      then .established else .undetermined)
    action target == some .established
#guard rightFor .established (fun _ _ _ => .established) (fun _ _ _ => .established)
  boundedRuralRights.raise boundedRuralRights.land == some .negated
#guard rightFor .established (fun _ _ _ => .established) (fun _ _ _ => .undetermined)
  boundedRuralRights.operate boundedRuralRights.land == some .undetermined
#guard rightFor .established (fun _ _ _ => .established) (fun _ _ _ => .undetermined)
  boundedRuralRights.raise boundedRuralRights.livestock == some .undetermined
#guard rightFor .established (fun _ _ _ => .undetermined) (fun _ _ _ => .established)
  boundedRuralRights.raise boundedRuralRights.livestock == some .undetermined

#guard editions.all fun e =>
  (ruralCooperatives.modelAt e).any (fun m =>
    let (_, _, _, category, openExamples, _) := m.expected
    category == CnLaw.Semantics.Constitution.EconomicSystem.publicOwnershipFoundation.collectiveOwnership &&
    openExamples)
#guard (urbanCooperatives.ownershipFor false (fun key =>
  if key == urbanCooperatives.form then .established else .undetermined)) ==
    (.established, some urbanCooperatives.category)
#guard urbanCooperatives.ownershipFor true (fun _ => .undetermined) == (.undetermined, none)
#guard urbanCooperatives.ownershipFor false (fun _ => .negated) == (.negated, none)

private def protectionEvidence (scope goods : CnLaw.Objects.ObjectId) : CnLaw.Organization.FactStatus :=
  if scope == protectAndSupport.organizations then .established
  else if scope == protectAndSupport.lawful && goods == protectAndSupport.rights then .established
  else .undetermined

#guard (protectAndSupport.protection.query.evaluate (⟨.established, protectionEvidence⟩ : QualifiedMemberCase)).toOption ==
    some [(protectAndSupport.protect, protectAndSupport.rights, .established),
      (protectAndSupport.protect, protectAndSupport.interests, .undetermined)]

-- A source-only change moves the lawful adjunct into the first member.
-- Surface text, all existing identifiers and case evidence are unchanged;
-- the shared-per-member query must not keep applying the former scope.
private def movedLawful : ClauseTree LegalModel.ReviewTypeBinding :=
  protectAndSupport.syntax.fold fun label children =>
    if label.cat.fields.contains ``protectAndSupport.protection then
      match children with
      | [organization, lawful, group] =>
        match group.children with
        | first :: rest =>
          let wrapped : ClauseTree LegalModel.ReviewTypeBinding :=
            RoseTree.node (.phrase { linguistic := some (.lex .NOUN), kind := some .nominal } .projection)
              [lawful, first]
          RoseTree.node label [organization, RoseTree.node group.value (wrapped :: rest)]
        | _ => RoseTree.node label children
      | _ => RoseTree.node label children
    else RoseTree.node label children

#guard movedLawful.components.map (·.text) == protectAndSupport.syntax.components.map (·.text) &&
  (match ({ protectAndSupport.protection.query with originCertificate := none, tree := movedLawful }).evaluate
      (⟨.established, protectionEvidence⟩ : QualifiedMemberCase) with
   | .error .invalidScope => true
   | _ => false)
#guard (protectAndSupport.query.evaluate SourceStructureCase.predicateFrames).toOption ==
    some [⟨protectAndSupport.state, protectAndSupport.encourage, protectAndSupport.development⟩,
      ⟨protectAndSupport.state, protectAndSupport.guide, protectAndSupport.development⟩,
      ⟨protectAndSupport.state, protectAndSupport.assist, protectAndSupport.development⟩]

-- A shared direct object is a real role, not a list of tokens. Changing
-- it to an oblique while preserving text cannot produce the same frames.
#guard
  let tree : ClauseTree LegalModel.ReviewTypeBinding := protectAndSupport.syntax
  let changed : ClauseTree LegalModel.ReviewTypeBinding := tree.fold fun label children =>
    let node : ClauseTree LegalModel.ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``protectAndSupport.developmentCharacter then node.withDependency .obl else node
  changed.components.map (·.text) == tree.components.map (·.text) &&
    (match ({ protectAndSupport.query with originCertificate := none, tree := changed }).evaluate SourceStructureCase.predicateFrames with
     | .error .missingRoot => true
     | _ => false)

open ruralOperatingSystem in
private def writtenLayers8 (frame : SourcePredicateFrame) : Bool :=
  (frame.argumentAt? .obj).any fun argument =>
    argument.nominalStructure.length == 1 && argument.nominalStructure.all fun member =>
      member.headBinding.any (·.value == some system) &&
      member.exactMeasures?.any fun measures =>
        measures.length == 1 && measures.all fun measure =>
          measure.magnitude.value == 2 && measure.unit.value == .count &&
          measure.magnitude.source != measure.unit.source &&
          measure.magnitude.source.take (measure.magnitude.source.depth - 1) ==
            measure.unit.source.take (measure.unit.source.depth - 1) &&
          [1,3].all (· != measure.magnitude.value)

#guard writtenLayers8 ruralOperatingSystem.operatingSystem

open ruralOperatingSystem in
#guard editions.all fun edition =>
  let selected := (article8.nativeSourcesAt edition).filter (fun source => source.predicateFrames?.any (fun frames => frames.any (·.predicate == some implement)))
  if [.enacted1982,.amended1988,.amended1993].contains edition then selected.isEmpty
  else selected.length == 1 && selected.all fun source =>
    source.predicateFrames?.any fun frames =>
      frames.length == 1 && frames.all fun frame =>
        frame.predicate == some implement && frame.subjectBinding?.any (·.value == some actor) &&
          writtenLayers8 frame
#guard ruralOperatingSystem.operationModes ==
  [ruralOperatingSystem.unifiedOperation, ruralOperatingSystem.separateOperation]
#guard ruralOperatingSystem.unifiedOperation != ruralOperatingSystem.separateOperation

#guard boundedRuralRights.rightsRuralScope == ruralOperatingSystem.ruralScope
#guard boundedRuralRights.rightsCollectiveScope == ruralOperatingSystem.collectiveScope
#guard boundedRuralRights.rightsEconomicScope == ruralOperatingSystem.economicScope
#guard (article8.reviewProjection.get.sentences.filter (·.source.provision.edition == "2018-03-11")).countP
  (fun row => row.tree.subtrees.any (fun n =>
    Tree.tokens n == ["农村", "集体", "经济", "组织"] &&
    n.children.map Tree.tokens == [["农村"], ["集体"], ["经济"], ["组织"]] &&
    (n.children.take 3).all (fun child => child.value.cat.dependency == some .compound))) == 2
open boundedRuralRights in
#guard boundedRuralRights.syntax.subtrees.any fun part =>
  part.value.cat.dependency == some .obj &&
    ((ClauseTree.nominalFrames part).map fun frames =>
      frames.map fun frame => (frame.head, frame.qualifiers)) ==
      some [(land, []), (hill, []), (sidelineHead, [sidelineHousehold])]
#guard boundedRuralRights.sidelineCharacter.subject == boundedRuralRights.sidelineHead
#guard rightForScopeSource .established (fun _ _ _ => .established)
  (fun _ _ => .undetermined) (fun _ _ _ => .established)
  boundedRuralRights.operate boundedRuralRights.sidelineHead == some .undetermined
#guard rightForScopeSource .established (fun _ _ _ => .established)
  (fun statute provision =>
    if statute == boundedRuralRights.scopeLaw && provision == boundedRuralRights.scopePrescription
    then .established else .negated)
  (fun _ _ _ => .established) boundedRuralRights.raise boundedRuralRights.livestock == some .established

private def ruralHistoricalSlots (edition : Edition) (isCommune isLinkedContract : Bool) : Bool :=
  ((ruralCooperatives.retainedSyntax edition).join).any fun tree =>
    ((ruralCooperatives.communeScopeAtNode tree).join.isSome == isCommune) &&
    ((ruralCooperatives.outputLinkAtNode tree).join.isSome == isLinkedContract) &&
    ((ruralCooperatives.historicContractingAtNode tree).join.isSome == isLinkedContract) &&
    ((ruralCooperatives.priorityAtNode tree).join.isSome == isLinkedContract) &&
    ((ruralCooperatives.waysAtNode tree).join == some ruralCooperatives.ways)

#guard ruralHistoricalSlots .enacted1982 true false
#guard ruralHistoricalSlots .amended1988 true false
#guard ruralHistoricalSlots .amended1993 false true
#guard [Edition.amended1999, .amended2004, .amended2018].all fun e =>
  ruralHistoricalSlots e false false

#guard urbanCooperatives.classifiedFormCharacter.subject == urbanCooperatives.form
#guard urbanCooperatives.classifiedOwnershipCharacter.subject == urbanCooperatives.category
#guard urbanCooperatives.ownershipForIndustryScope false (fun _ => .established)
  (fun _ _ => .established) == (.established, some urbanCooperatives.category)
#guard urbanCooperatives.ownershipForIndustryScope false (fun _ => .established)
  (fun aspect _ => if aspect == urbanCooperatives.urbanCooperation then .undetermined else .established) ==
  (.undetermined, none)
#guard protectAndSupport.developmentCharacter.head == protectAndSupport.development
#guard (protectAndSupport.developmentCharacter.modifierAt? .nmod).any
  (fun bound => bound.value == protectAndSupport.promotionDomain &&
    protectAndSupport.developmentCharacter.qualifications.any (fun edge =>
      edge.governed == bound && edge.role == .compound && edge.modifier.value == protectAndSupport.promotedCollective))
#guard editions.all fun edition =>
  (protectAndSupport.developmentCharacter.queryAt edition).any fun query =>
    query.hasSelectedProvision && query.value.head == protectAndSupport.development &&
    (query.value.modifierAt? .nmod).any (fun bound =>
      bound.value == protectAndSupport.promotionDomain &&
      query.value.qualifications.any (fun edge => edge.governed == bound &&
        edge.role == .compound && edge.modifier.value == protectAndSupport.promotedCollective))
-- A same-text wrong nested attachment cannot retain the original legal modifier.
#guard
  let tree : ClauseTree LegalModel.ReviewTypeBinding := protectAndSupport.syntax
  let changed : ClauseTree LegalModel.ReviewTypeBinding := tree.fold fun label children =>
    let node : ClauseTree LegalModel.ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``protectAndSupport.promotedCollective then node.withDependency .obj else node
  changed.components.map (·.text) == tree.components.map (·.text) &&
    !(changed.nominalFrameFor? ``protectAndSupport.developmentCharacter).any fun frame =>
      (frame.modifierAt? .nmod).any fun bound =>
        frame.qualifications.any fun edge => edge.governed == bound &&
          edge.role == .compound && edge.modifier.value == protectAndSupport.promotedCollective
#guard (article8.reviewProjection.get.sentences.filter (·.source.provision.edition == "2018-03-11")).any
  (fun row => row.tree.subtrees.any (fun n =>
    Tree.tokens n == ["城乡", "集体", "经济", "组织"] &&
    n.children.map Tree.tokens == [["城乡"], ["集体"], ["经济"], ["组织"]] &&
    (n.children.take 3).all (fun child => child.value.cat.dependency == some .compound)))

private def limitedActions :=
  [(boundedRuralRights.operate, boundedRuralRights.land),
   (boundedRuralRights.operate, boundedRuralRights.hill),
   (boundedRuralRights.operate, boundedRuralRights.sidelineHead),
   (boundedRuralRights.raise, boundedRuralRights.livestock)]
private def onlyScopeFor (record request : CnLaw.Objects.ObjectId × CnLaw.Objects.ObjectId)
    (lawStatus scopeStatus : Organization.FactStatus) :=
  rightForScopeSource .established (fun _ _ _ => .established)
    (fun law prescription =>
      if (law, prescription) == (boundedRuralRights.scopeLaw, boundedRuralRights.scopePrescription) then lawStatus else .negated)
    (fun scope act target =>
      if scope == boundedRuralRights.statutoryScope && (act, target) == record then scopeStatus
      else .undetermined)
    request.1 request.2
-- 固定生效及主体条件。跨项记录没有证明力，明确否定仍优先于缺证。
private def states8 : List Organization.FactStatus := [.established, .negated, .undetermined]
#guard limitedActions.eraseDups.length == 4
private def allPairs :=
  [boundedRuralRights.operate, boundedRuralRights.raise].flatMap fun act =>
    [boundedRuralRights.land, boundedRuralRights.hill, boundedRuralRights.sidelineHead,
      boundedRuralRights.livestock].map (act, ·)
#guard allPairs.eraseDups.length == 8
#guard allPairs.all fun record => allPairs.all fun request =>
  states8.all fun law => states8.all fun member =>
    onlyScopeFor record request law member ==
      some (if limitedActions.contains request then
        law.and (if record == request then member else .undetermined)
       else .negated)

private def ruralPrinting (e : Edition) : Nat :=
  if [.enacted1982, .amended1988].contains e then 0 else if e == .amended1993 then 1 else 2

#guard editions.all fun e =>
  (ruralCooperatives.modelAt e).any fun m =>
    let (named, examples, forms, category, isOpen, _) := m.expected
    named == (match ruralPrinting e with
      | 0 => [ruralCooperatives.communes, ruralCooperatives.cooperatives]
      | 1 => [ruralCooperatives.responsibility]
      | _ => []) &&
    examples == [ruralCooperatives.production, ruralCooperatives.supply,
      ruralCooperatives.credit, ruralCooperatives.consumption] &&
    examples.eraseDups.length == 4 && isOpen && forms == ruralCooperatives.forms &&
    category == EconomicSystem.publicOwnershipFoundation.collectiveOwnership

-- The generated query selects the same typed legal model and the
-- requested edition, even when two editions print identical words.
-- Heterogeneous, versioned phrase payloads use the same selected evaluator.
#guard [Edition.enacted1982, .amended1988].all fun edition =>
  (ruralCooperatives.earlyForms.queryAt edition).any fun query =>
    (query.evaluate SourceNodeCase.selected).toOption.any fun selected =>
      selected.model.expected.1 == ruralCooperatives.communeScope &&
      selected.model.expected.2.1 == [ruralCooperatives.communes, ruralCooperatives.cooperatives]
#guard (ruralCooperatives.earlyForms.queryAt .amended1993).isNone &&
  (ruralCooperatives.earlyForms.queryAt .amended2018).isNone
#guard (ruralCooperatives.householdForm.queryAt .amended1993).any fun query =>
  (query.evaluate SourceNodeCase.selected).toOption.any fun selected =>
    selected.model.expected.2.1 == ruralCooperatives.responsibility
#guard (ruralCooperatives.householdForm.queryAt .enacted1982).isNone &&
  (ruralCooperatives.householdForm.queryAt .amended2018).isNone

-- The node itself is now a generated, edition-specific query entrance.
#guard [Edition.enacted1982, .amended1988].all fun edition =>
  (ruralCooperatives.communeScope.queryAt edition).any fun query =>
    query.reference.isNone &&
    (query.evaluate SourceNodeCase.selected).toOption.any fun selected =>
      selected.model.expected == ruralCooperatives.communeScope &&
      selected.model.reading.source == query.reading.source &&
      (ruralCooperatives.queryAt edition).any (fun sentence => sentence.reading.source == query.reading.source)
#guard [Edition.amended1993, .amended1999, .amended2004, .amended2018].all fun edition =>
  (ruralCooperatives.communeScope.queryAt edition).isNone
#guard (ruralCooperatives.historicContracting.queryAt .amended1993).any fun query =>
  query.reference.isNone &&
  (query.evaluate SourceNodeCase.selected).toOption.any
    (fun selected => selected.model.expected == ruralCooperatives.historicContracting)
#guard (ruralCooperatives.historicContracting.queryAt .enacted1982).isNone &&
  (ruralCooperatives.historicContracting.queryAt .amended2018).isNone

#guard editions.all fun edition =>
  match ruralCooperatives.queryAt edition, ruralCooperatives.modelAt edition with
  | some query, some model =>
    match query.evaluate SourceModelCase.selected with
    | .ok selected =>
      selected.reading.source == model.reading.source &&
      selected.expected == model.expected &&
      String.join (query.tree.components.map (·.text)) == selected.reading.source.quotation
    | .error _ => false
  | _, _ => false

#guard
  match ruralCooperatives.queryAt .enacted1982, ruralCooperatives.queryAt .amended1988 with
  | some first, some second =>
    first.reading.source.provision.edition == "1982-12-04" &&
    second.reading.source.provision.edition == "1988-04-12" &&
    first.reading.source.quotation == second.reading.source.quotation
  | _, _ => false

-- 「其他」限定后面的合作经济，不能挂在公社、合作社一侧。
#guard ["1982-12-04", "1988-04-12"].all fun date =>
  ((paragraphOne date)[0]?).any fun row =>
    row.tree.subtrees.any fun node =>
      node.children.map (fun child => String.join ((PhraseStructure.Tree.terminals child).map (·.2))) ==
        ["其他", "生产、供销、信用、消费等各种形式的", "合作", "经济"]

#guard editions.all fun requested => editions.all fun supplied =>
  ((ruralCooperatives.retainedSyntax supplied).join).any fun tree =>
    (ruralCooperatives.retainedSource.evaluate requested tree).isSome ==
      (ruralPrinting requested == ruralPrinting supplied)

-- 旧版可无整个「农村中的」。生效后，少一个连接或重复一个连接均不成句。
#guard editions.all fun e =>
  ((ruralCooperatives.retainedSyntax e).join).any fun t =>
    let applicable := ruralPrinting e != 0
    ((ruralCooperatives.withinAreaAtNode t).join.isSome == applicable) &&
    ((ruralCooperatives.qualifyRangeAtNode t).join.isSome == applicable) &&
    (!applicable || [`withinArea, `qualifyRange].all fun key =>
      let edit := fun (copies : Nat) =>
        t.fold fun label (children : List (ClauseTree CnLaw.LegalModel.ReviewTypeBinding)) =>
          RoseTree.node label (children.flatMap fun child =>
            if child.value.cat.anchor.any (·.slot == key) then List.replicate copies child else [child])
      (ruralCooperatives.retainedSource.evaluate e (edit 0)).isNone &&
      (ruralCooperatives.retainedSource.evaluate e (edit 2)).isNone)

-- Keep every token, but move each operative binding into a wrong role.
#guard editions.all fun edition =>
  ((ruralCooperatives.retainedSyntax edition).join).any fun tree =>
    let keys := match ruralPrinting edition with
      | 0 => [`earlyCoordination, `otherCooperatives]
      | 1 => [`historicCoordination, `madePrimary]
      | _ => []
    (ruralCooperatives.retainedSource.evaluate edition tree).isSome &&
      keys.all fun key =>
        let wrong := RoseTree.map (fun label => match label with
          | .terminal category token =>
            let anchor := category.anchor.map fun anchor =>
              if anchor.slot == key then { anchor with role := .sentence } else anchor
            .terminal { category with anchor := anchor } token
          | _ => label) tree
        (PhraseStructure.Tree.terminals wrong).map (·.2.text) ==
            (PhraseStructure.Tree.terminals tree).map (·.2.text) &&
          (ruralCooperatives.retainedSource.evaluate edition wrong).isNone

#guard urbanCooperatives.ownershipForIndustryScope true
  (fun location => if location == urbanCooperatives.urban then .established else .negated)
  (fun aspect subject =>
    if subject == urbanCooperatives.form &&
      [urbanCooperatives.industryDomain, ruralCooperatives.ways, ruralCooperatives.cooperationCharacter].contains aspect
    then .established else .negated) == (.established, some urbanCooperatives.category)

-- A range and its two alternative actions are separate source conditions.
-- The action choice comes from .any, not a function-built list.
#guard (boundedRuralRights.syntax.fieldOccurrence? ``boundedRuralRights.rule).any fun (_, part) =>
  (part.compileTuple `holder [`operate, `statutoryScope, `raise]).toOption.isNone &&
  (part.compileTuple `holder [`statutoryScope, `operate, `raise]).toOption.any fun plan =>
    let states := [CnLaw.Organization.FactStatus.established, .negated, .undetermined]
    states.all fun scope => states.all fun worker => states.all fun legal =>
      states.all fun operate => states.all fun raise =>
        let expected := scope.and (worker.and (legal.and (operate.or raise)))
        rule.activeStatus (scope, byActivityKey worker legal operate raise) == expected &&
          scope.and (plan.evaluate (worker, legal, operate, raise)) == expected

-- Only the selected relation, organization and activity may supply evidence.
-- Both activity pairs are in the text. The other pair's evidence is insufficient.
open boundedRuralRights in
#guard
  let observed := fun (subject relation group scope action target : CnLaw.Objects.ObjectId) =>
    rightFor .established
      (fun h r g => if (h, r, g) == (subject, relation, group) then .established else .undetermined)
      (fun s a t => if (s, a, t) == (scope, action, target) then .established else .undetermined)
      operate land
  observed holder participates participatingOrganization statutoryScope operate land == some .established &&
  observed participatingOrganization participates holder statutoryScope operate land == some .undetermined &&
  observed holder scopePrescription participatingOrganization statutoryScope operate land == some .undetermined &&
  observed holder participates rightsEconomicScope statutoryScope operate land == some .undetermined &&
  observed holder participates participatingOrganization scopeLaw operate land == some .undetermined &&
  observed holder participates participatingOrganization statutoryScope operate hill == some .undetermined &&
  observed holder participates participatingOrganization statutoryScope raise livestock == some .undetermined

-- A changed grammatical object or a non-distributive legal-range attachment
-- cannot be treated as an unknown fact or silently fall back to another pair.
#guard
  let query := boundedRuralRights.rule.query
  let facts : RuleCase ActivityRangeEvidence :=
    ⟨.established, ⟨fun _ _ _ => .established, some (fun _ _ => .established),
      fun _ _ _ => .established, boundedRuralRights.raise, boundedRuralRights.livestock⟩⟩
  let wrongObject : ClauseTree LegalModel.ReviewTypeBinding := query.tree.fold fun label children =>
    let node : ClauseTree LegalModel.ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``boundedRuralRights.livestock then node.withDependency .obl else node
  let wrongRange : ClauseTree LegalModel.ReviewTypeBinding := query.tree.fold fun label children =>
    let revised := match label with
      | .phrase cat kind =>
        .phrase { cat with note := cat.note.map (fun note =>
          if note.adjunctDistribution == .distributive then
            { note with adjunctDistribution := .collective } else note) } kind
      | _ => label
    RoseTree.node revised children
  (query.evaluate facts).toOption.any (·.status == .established) &&
  wrongObject.components.map (·.text) == query.tree.components.map (·.text) &&
  wrongRange.components.map (·.text) == query.tree.components.map (·.text) &&
  (({query with originCertificate := none, tree := wrongObject}).evaluate facts).toOption.isNone &&
  (({query with originCertificate := none, tree := wrongRange}).evaluate facts).toOption.isNone

CNLAW-END-TESTS -/
