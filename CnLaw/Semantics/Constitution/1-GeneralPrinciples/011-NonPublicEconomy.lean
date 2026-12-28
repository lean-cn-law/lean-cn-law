import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«006-EconomicSystem»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«015-EconomicOrder»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»

/-!
# 宪法总纲：个体、私营和其他非公有制经济

1988 年增加私营经济条款，1999 年改写经济地位，2004 年扩展保障并明示依法监管。
经济地位、允许存在发展、保护合法权益、促进发展和监督管理分别建模。
-/
namespace CnLaw.Semantics.Constitution.NonPublicEconomy

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.LegalModel CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.EconomicSystem (publicOwnershipFoundation)
open CnLaw.Semantics.Constitution.EconomicOrder
open CnLaw.Semantics.Constitution.EthnicRelations

formalized_article article11
  retained_from .enacted1982
  where
  | S individualSupplement source 11 "1" retained_from .enacted1982 through .amended1993
    -- AI 层级原文：句子｜在法律规定范围内的城乡劳动者个体经济，是社会主义公有制经济的补充。
    | NOUN  -- AI 层级原文：名词短语｜在法律规定范围内的城乡劳动者个体经济
      | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜在法律规定范围内的
        | ADP "在",
            { explanation := "与内共同引出同一法定范围。", value := .term individualSupplement.statutorilyWithin }
        | NOUN model statutorilyWithin := Observation.inProvision  -- AI 层级原文：名词短语｜法律规定范围
          | NOUN .adjunction as individualScopeAuthority  -- AI 层级原文：名词短语·修饰｜法律规定
            | NOUN "法律" .nmod =>
                model individualScopeLaw : ObjectId := ⟨"cn.constitution.art11.individualScopeLaw"⟩ =>
                  { explanation := "只有适用于该经济活动的法律可以供核对范围。" }
            | NOUN "规定" =>
                model individualScopePrescription : ObjectId := ⟨"cn.constitution.art11.individualScopePrescription"⟩ =>
                  { explanation := "要求该法律确有相关规定。" }
          | NOUN "范围" =>
              model individualScope : ObjectId := ⟨"cn.constitution.art11.individualPermittedScope"⟩ =>
                { explanation := "原文范围限定同一经济活动，不能凭经济类型判断其已在范围内。" }
        | ADP "内", { explanation := "核同一法律、规定和范围的证据。", value := .term individualSupplement.statutorilyWithin }
        | PART "的" =>
            model restrictIndividual := FactStatus.and =>
              { explanation := "上述范围限定后接的个体经济。" }
      | NOUN  -- AI 层级原文：名词短语｜城乡劳动者个体经济
        | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜城乡劳动者
          | NOUN "城乡" =>
              model workerAreas : ObjectId := ⟨"cn.constitution.art11.urbanAndRuralWorkers"⟩ =>
                { explanation := "不只限定城镇或乡村其中之一。" }
          | NOUN "劳动者" =>
              model individualWorkers : ObjectId := ⟨"cn.constitution.art11.individualEconomyWorkers"⟩ =>
                { explanation := "限定为劳动者的经济活动，不由其身份自动建立许可。" }
        | NOUN export_term individualEconomyTerm  -- AI 层级原文：名词短语｜个体经济
          | ADJ "个体" =>
              model individualCharacter : ObjectId := ⟨"cn.constitution.art11.individualCharacter"⟩ =>
                { explanation := "个体性质不同于后来条文中的私营。" }
          | NOUN "经济" =>
              model individualHead : ObjectId := ⟨"cn.constitution.art11.individualEconomy"⟩ =>
                { explanation := "旧版有条件分类的个体经济，不等同于全部非公有制经济。" }
          , { formalization := fun node =>
                model individualEconomy := individualSupplement.individualHead =>
                model individualCharacterization :
                  (PropertyAttribution ObjectId (ObjectId × ObjectId × ObjectId)) :=
                  ⟨individualEconomy, (individualSupplement.individualCharacter,
                    individualSupplement.individualWorkers, individualSupplement.workerAreas)⟩ => node }
      , { description := "在法律规定范围内的限制作用于所说的城乡劳动者个体经济。",
          formalization := fun node =>
            model supplement :
              (FactStatus × FactStatus × FactStatus → FactStatus) :=
              (fun (inScope, individualWorkersEconomy, withinLaw) =>
                inScope.and (individualSupplement.restrictIndividual individualWorkersEconomy withinLaw)) => node }
    | PUNCT "，"
    | AUX "是" =>
        model assertSupplement :
          (ObjectId → ObjectId × ObjectId × ObjectId × ObjectId →
            PropertyAttribution ObjectId (ObjectId × ObjectId × ObjectId × ObjectId)) :=
          PropertyAttribution.mk =>
            { explanation := "把补充地位断定于前述有法定范围限制的个体经济。" }
    | NOUN  -- AI 层级原文：名词短语｜社会主义公有制经济的补充
      | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜社会主义公有制经济的
        | NOUN  -- AI 层级原文：名词短语｜社会主义公有制经济
          | NOUN "社会主义" =>
              use_term stateNature.socialismTerm as publicIdeology =>
                { explanation := "这里修饰被补充的公有制经济。" }
          | NOUN "公有制" =>
              model complementedPublic := publicOwnershipFoundation.publicOwnership =>
                { explanation := "复用第六条的所有制概念，不把经济制度本身当作个体经济。" }
          | NOUN "经济" =>
              model publicEconomyHead := publicOwnershipFoundation.economicDomain =>
                { explanation := "中心词指公有制经济领域，不是该所有制的具体资产。" }
        | PART "的" =>
            model complementContext : (ObjectId → ObjectId → ObjectId → ObjectId × ObjectId × ObjectId) :=
              (fun ownership economy ideology => (ownership, economy, ideology)) =>
                { explanation := "把公有制经济作为补充所指向的对象。" }
      | NOUN "补充" =>
          model supplementRelation : ObjectId := ⟨"cn.constitution.art11.supplementRelation"⟩ =>
            { explanation := "这是旧版规定的制度地位，不表示1999年后的组成部分。" }
      , { formalization := fun node =>
            model supplementTarget :
              (PropertyAttribution ObjectId (ObjectId × ObjectId × ObjectId × ObjectId)) :=
              (individualSupplement.assertSupplement individualSupplement.individualEconomy
                (individualSupplement.supplementRelation,
                  individualSupplement.complementContext individualSupplement.complementedPublic
                    individualSupplement.publicEconomyHead individualSupplement.publicIdeology)) =>
            model supplementWithSource :
              (FactStatus → (ObjectId → FactStatus) → (ObjectId → ObjectId → ObjectId → FactStatus) → FactStatus) :=
              (fun force isIndividual covered =>
                individualSupplement.supplement (force, isIndividual individualSupplement.individualEconomy,
                  individualSupplement.statutorilyWithin covered)) => node }
    | PUNCT "。"

  | S permitPrivateEconomy source 11 "3" retained_from .amended1988 through .amended1993
    -- AI 层级原文：句子｜国家允许私营经济在法律规定的范围内存在和发展。
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as permittingState =>
        { explanation := "国家为许可规范的主体；本句不指定审批人员。" }
    | VERB  -- AI 层级原文：动词短语｜允许私营经济在法律规定的范围内存在和发展
      | VERB "允许" =>
          model permissionModality : NKind := .permission =>
            { explanation := "旧版是有条件允许，不推定个案已经获批。" }
      | S .ccomp model permission := permitPrivateEconomy.permissionModality  -- AI 层级原文：从句｜私营经济在法律规定的范围内存在和发展
        | NOUN .nsubj condition privateHead export_term privateEconomyTerm as privateCharacterization : (PropertyAttribution ObjectId ObjectId)  -- AI 层级原文：名词短语｜私营经济
          | ADJ "私营" .amod =>
              model privateCharacter : ObjectId := ⟨"cn.constitution.art11.privateCharacter"⟩ =>
                { explanation := "限定经营形态，不与个体经济同义。" }
          | NOUN "经济" =>
              model privateHead : ObjectId := ⟨"cn.constitution.art11.privateEconomy"⟩ =>
                { explanation := "句中主体的经济类别，与其存在和发展分别核证。" }
        | VERB  -- AI 层级原文：动词短语｜在法律规定的范围内存在和发展
          | ADP .adjunction .advmod condition privateScope  -- AI 层级原文：介词短语·修饰｜在法律规定的范围内
            | ADP "在",
                { explanation := "与内共同引出存在和发展的法定范围。", value := .term permitPrivateEconomy.withinPrivateScope }
            | NOUN .obl model withinPrivateScope := Observation.inProvision  -- AI 层级原文：名词短语｜法律规定的范围
              | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜法律规定的
                | NOUN model privateScopeAuthority := PropertyAttribution.mk  -- AI 层级原文：名词短语｜法律规定
                  | NOUN "法律" .nmod =>
                      model privateScopeLaw : ObjectId := ⟨"cn.constitution.art11.privateScopeLaw"⟩ =>
                        { explanation := "须为适用于私营经济活动的法源。" }
                  | NOUN "规定" =>
                      model privateScopePrescription : ObjectId := ⟨"cn.constitution.art11.privateScopePrescription"⟩ =>
                        { explanation := "须核对具体规定，不以笼统合法推定范围。" }
                | PART "的", { explanation := "把范围限定为这个法律的具体规定。" }
              | NOUN "范围" =>
                  model privateScope : ObjectId := ⟨"cn.constitution.art11.privatePermittedScope"⟩ =>
                    { explanation := "法律规定范围共同限定存在和发展。" }
            | ADP "内" .case, { explanation := "只读取上述法律规定的范围证据。", value := .term permitPrivateEconomy.withinPrivateScope }
          | VERB .any  -- AI 层级原文：动词短语｜存在和发展
            | VERB "存在" =>
                model existence : ObjectId := ⟨"cn.constitution.art11.privateExistence"⟩ =>
                  { explanation := "存在是受条件允许的分支之一。" }
            | CCONJ "和", { explanation := "连接共同受法定范围限定的存在与发展。" }
            | VERB "发展" .conj =>
                model development : ObjectId := ⟨"cn.constitution.art11.privateDevelopment"⟩ =>
                  { explanation := "发展也在允许的范围内，不增加获得资助的权利。" }
      , { description := "存在、发展共受法律范围限制，不替代经营许可或个案审批。" }
    | PUNCT "。"

  | S marketComponent source 11 "1" retained_from .amended1999
    -- AI 层级原文：句子｜在法律规定范围内的个体经济、私营经济等非公有制经济，是社会主义市场经济的重要组成部分。
    | NOUN  -- AI 层级原文：名词短语｜在法律规定范围内的个体经济、私营经济等非公有制经济
      | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜在法律规定范围内的
        | ADP "在", { explanation := "与内共同标明法定范围。", value := .term marketComponent.statutoryRange }
        | NOUN model statutoryRange := Observation.inProvision  -- AI 层级原文：名词短语｜法律规定范围
          | NOUN .adjunction as marketScopeAuthority  -- AI 层级原文：名词短语·修饰｜法律规定
            | NOUN "法律" .nmod =>
                model marketScopeLaw : ObjectId := ⟨"cn.constitution.art11.marketScopeLaw"⟩ =>
                  { explanation := "指规范同一非公有制经济活动的法律。" }
            | NOUN "规定" =>
                model marketScopeProvision : ObjectId := ⟨"cn.constitution.art11.marketScopeProvision"⟩ =>
                  { explanation := "须有该法律规定的具体范围依据。" }
          | NOUN "范围" =>
              model marketScope : ObjectId := ⟨"cn.constitution.art11.marketScope"⟩ =>
                { explanation := "同时限定个体、私营和列举之外的非公有制经济。" }
        | ADP "内", { explanation := "在…内共同要求有相应法律规定的范围依据。", value := .term marketComponent.statutoryRange }
        | PART "的" =>
            model restrictTo := FactStatus.and =>
              { explanation := "法律范围修饰整个列举及其上位类别。" }
      | NOUN  -- AI 层级原文：名词短语｜个体经济、私营经济等非公有制经济
        | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜个体经济、私营经济等
          | NOUN use_term individualSupplement.individualEconomyTerm  -- AI 层级原文：名词短语｜个体经济
            | ADJ "个体" =>
                model listedIndividualCharacter := individualSupplement.individualCharacter =>
                  { explanation := "复用本条旧句的个体性质，不能据此推出劳动者身份。" }
            | NOUN "经济" =>
                model listedIndividualHead := individualSupplement.individualEconomy =>
                  { explanation := "是列举中的个体经济一支。" }
          | PUNCT "、"
          | NOUN .conj use_term permitPrivateEconomy.privateEconomyTerm  -- AI 层级原文：名词短语｜私营经济
            | ADJ "私营" =>
                model listedPrivateCharacter := permitPrivateEconomy.privateCharacter =>
                  { explanation := "复用同条旧句的私营性质。" }
            | NOUN "经济" =>
                model listedPrivateHead := permitPrivateEconomy.privateHead =>
                  { explanation := "是列举中的私营经济一支。" }
          | PART "等" =>
              model includingOthers : (FactStatus → FactStatus → FactStatus → FactStatus) :=
                (fun individual privateEconomy other => individual.or (privateEconomy.or other)) =>
                  { explanation := "列举不封闭，其他类别仍需归属证据。" }
        | NOUN export_term nonPublicEconomyTerm  -- AI 层级原文：名词短语｜非公有制经济
          | ADJ "非公有制" =>
              model nonPublicCharacter : ObjectId := ⟨"cn.constitution.art11.nonPublicOwnershipCharacter"⟩ =>
                { explanation := "是未封闭列举的上位所有制性质，不表示任何不属于公有的对象都是经济活动。" }
          | NOUN "经济" =>
              model nonPublicHead : ObjectId := ⟨"cn.constitution.art11.nonPublicEconomy"⟩ =>
                { explanation := "整个主语归在非公有制经济下。" }
          , { formalization := fun node =>
                model nonPublicEconomy := marketComponent.nonPublicHead => node }
    | PUNCT "，"
    | AUX "是" =>
        model component :
          (FactStatus × FactStatus × FactStatus × FactStatus × FactStatus → FactStatus) :=
          (fun (inScope, individual, privateEconomy, otherNonPublic, withinLaw) =>
            inScope.and (marketComponent.restrictTo
              (marketComponent.includingOthers individual privateEconomy otherNonPublic) withinLaw)) =>
            { explanation := "在法定范围内确立组成部分地位，不是对某项经营的许可。" }
    | NOUN  -- AI 层级原文：名词短语｜社会主义市场经济的重要组成部分
      | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜社会主义市场经济的
        | NOUN  -- AI 层级原文：名词短语｜社会主义市场经济
          | NOUN "社会主义" =>
              model marketSocialistQualifier := stateNature.ideology =>
                { explanation := "修饰市场经济，不能以此取代市场机制的含义。" }
          | NOUN "市场" =>
              model marketMechanism : ObjectId := ⟨"cn.constitution.art11.marketMechanism"⟩ =>
                { explanation := "标明体制中的市场机制，不表示个体或私营经济的个案许可。" }
          | NOUN "经济" =>
              model marketEconomyHead := establishSystem.market =>
                { explanation := "这是组成关系指向的经济体制，不是组成部分。" }
          , { formalization := fun node =>
                use_term marketComponent.marketEconomyTerm =>
                  model marketEconomy := marketComponent.marketEconomyHead => node }
        | PART "的" =>
            model partOf :
              (ObjectId → (ObjectId × ObjectId × ObjectId) → PropertyAttribution ObjectId (ObjectId × ObjectId × ObjectId)) :=
              PropertyAttribution.mk =>
                { explanation := "以社会主义市场经济为组成关系的整体。" }
      | ADJ "重要" .amod =>
          model importance : ObjectId := ⟨"cn.constitution.art11.importantComponent"⟩ =>
            { explanation := "重要评价修饰组成部分；不据此决定具体政策或审批。" }
      | VERB "组成" =>
          model composition : ObjectId := ⟨"cn.constitution.art11.constitutesPart"⟩ =>
            { explanation := "以整体和组成部分为两端的关系，异于旧文的补充。" }
      | NOUN "部分" =>
          model componentRole : ObjectId := ⟨"cn.constitution.art11.componentRole"⟩ =>
            { explanation := "主语在总体经济体制中的部分地位，不是该体制的全部。" }
      , { formalization := fun node =>
            model componentTarget :
              (PropertyAttribution ObjectId (ObjectId × ObjectId × ObjectId)) :=
              (marketComponent.partOf marketComponent.marketEconomy (marketComponent.importance,
                marketComponent.composition, marketComponent.componentRole)) =>
            model componentFromSource :
              (FactStatus → (ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → FactStatus) → FactStatus) :=
              (fun force qualifies covered =>
                marketComponent.component (force,
                  qualifies marketComponent.listedIndividualHead marketComponent.listedIndividualCharacter,
                  qualifies marketComponent.listedPrivateHead marketComponent.listedPrivateCharacter,
                  qualifies marketComponent.nonPublicEconomy marketComponent.nonPublicCharacter,
                  marketComponent.statutoryRange covered)) => node }
    | PUNCT "。"

  | S protectRights source 11 "1" retained_from .enacted1982 through .amended1993
    -- AI 层级原文：句子｜国家保护个体经济的合法的权利和利益。
      source 11 "2" retained_from .amended1999
      ({ conclusion := "保护当版所列经济的合法权利和利益。",
         scopeNote := "旧版首款第二句仅列个体；1999 年移到第二款并列私营，2004 年扩至其他非公有制经济；权利和利益历版都分别核证。",
         value := some protection })
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state =>
        { explanation := "国家负有保障职责，不直接指定负责处理个案的机关。" }
    | VERB  -- AI 层级原文：保护个体经济的合法的权利和利益
      | VERB "保护" =>
          model protectAction : ObjectId := ⟨"cn.constitution.art11.protectLegalInterests"⟩ =>
            { explanation := "国家保护当版所列经济的合法权利和利益。" }
      | NOUN .obj model protection := NKind.duty
        | NOUN .adjunction .nmod
          | NOUN .any
            | NOUN condition individualScope as individualCoverage use_term individualSupplement.individualEconomyTerm  -- AI 层级原文：名词短语｜个体经济
              | ADJ "个体" .amod =>
                  model individualCharacter := individualSupplement.individualCharacter =>
                    { explanation := "此项是个体经济，不把它和后来增加的私营、其他经济混同。" }
              | NOUN "经济" =>
                  model individualScope := individualSupplement.individualEconomy =>
                    { explanation := "保护对象所属的第一个经济类别，历版沿用。" }
            | NOUN .conj retained_from .amended1999 condition privateScope as privateEconomy
              -- AI 层级原文：名词短语｜、私营经济
              | PUNCT "、"
              | ADJ "私营" .amod =>
                  model privateCharacter := permitPrivateEconomy.privateCharacter =>
                    { explanation := "私营是本项经济的性质，不修饰相邻的个体经济。" }
              | NOUN "经济" =>
                  model privateScope := permitPrivateEconomy.privateHead =>
                    { explanation := "此句自 1999 年起另列私营经济。" }
            | NOUN .conj retained_from .amended2004
              -- AI 层级原文：名词短语｜等非公有制经济
              | PART "等", { explanation := "纳入经核属非公有制的其他经济。" }
              | NOUN condition otherScope as other  -- AI 层级原文：名词短语｜非公有制经济
                | ADJ "非公有制" .amod =>
                    model otherCharacter := marketComponent.nonPublicCharacter =>
                      { explanation := "2004 年扩展时的上位所有制性质。" }
                | NOUN "经济" =>
                    model otherScope := marketComponent.nonPublicEconomy =>
                      { explanation := "2004 年本句扩到其他经查属非公有制的经济。" }
          | PART "的", { explanation := "列举的经济类别共用后面的权利和利益。" }
          , { description := "归属条件分别适用权利和利益。", adjunctDistribution := .distributive }
        | ADJ .adjunction .amod condition lawfulness
          | ADJ "合法" =>
              model lawfulness : ObjectId := ⟨"cn.constitution.art11.lawfulProtectionObject"⟩ =>
                  { explanation := "权利与利益各自需要合法性证据。" }
          | PART "的", { explanation := "合法性同时限定两项，分别取证。" }
          , { description := "合法性条件分别适用每个成员。", adjunctDistribution := .distributive }
        | NOUN  -- AI 层级原文：名词短语｜权利和利益
          | NOUN "权利" =>
              model right : ObjectId := ⟨"cn.constitution.art11.protectedRight"⟩ =>
                  { explanation := "保护客体之一，与利益分别取证。" }
          | CCONJ "和", { explanation := "权利和利益并列受保护。" }
          | NOUN "利益" .conj =>
              model interest : ObjectId := ⟨"cn.constitution.art11.protectedInterest"⟩ =>
                  { explanation := "不从权利合法直接推出利益合法。" }
    | PUNCT "。"

  | S administerIndividual source 11 "2" retained_from .enacted1982 through .amended1993
    -- AI 层级原文：句子｜国家通过行政管理，指导、帮助和监督个体经济。
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state => { explanation := "国家是本句三项行为的主体。" }
    | VERB as actions
      -- AI 层级原文：动词短语｜通过行政管理，指导、帮助和监督个体经济
      , { description := "指导、帮助和监督共享对象和途径；不据此赋予任意措施。" }
      | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜通过行政管理
        | ADP "通过" => model instrumentRole : ArgumentStructure.ThetaRole := .instrument =>
            { explanation := "同一行政管理途径分别关联三个行为。" }
        | NOUN .obl export_term administrativeMeansTerm as meansKind : (PropertyAttribution ObjectId ObjectId)  -- AI 层级原文：名词短语｜行政管理
          | NOUN "行政" .compound =>
              model publicAdministration : ObjectId := ⟨"cn.constitution.art11.administrativeCapacity"⟩ =>
                { explanation := "把管理途径限定为行政管理，而不是泛称一切管理。" }
          | NOUN "管理" =>
              model administrativeMeans : ObjectId := ⟨"cn.constitution.art11.administrativeMeans"⟩ =>
                { explanation := "三项行为共用的途径是整个行政管理，不是任意管理。" }
      | PUNCT "，"
      | VERB  -- AI 层级原文：动词短语｜指导、帮助和监督
        | VERB "指导" =>
            model guideIndividual : ObjectId := ⟨"cn.constitution.art11.guideIndividual"⟩ =>
              { explanation := "通过行政管理，针对个体经济采取本项行为。" }
        | PUNCT "、"
        | VERB "帮助" .conj =>
            model helpIndividual : ObjectId := ⟨"cn.constitution.art11.helpIndividual"⟩ =>
              { explanation := "通过行政管理，针对个体经济采取本项行为。" }
        | CCONJ "和", { explanation := "依原文合为一组行为，各项保留自己的证据。" }
        | VERB "监督" .conj =>
            model superviseIndividual : ObjectId := ⟨"cn.constitution.art11.superviseIndividual"⟩ =>
              { explanation := "通过行政管理，针对个体经济采取本项行为。" }
      | NOUN .obj use_term individualSupplement.individualEconomyTerm  -- AI 层级原文：名词短语｜个体经济
        | ADJ "个体" .amod =>
            model objectCharacter := individualSupplement.individualCharacter =>
              { explanation := "旧款只列个体经济，不能扩大到全部非公有制经济。" }
        | NOUN "经济" =>
            model regulatedEconomy := individualSupplement.individualEconomy =>
              { explanation := "三项行为共享的是这一个经济类别。" }
    | PUNCT "。"

  | S privateSupplement source 11 "3" retained_from .amended1988 through .amended1993
    -- AI 层级原文：句子｜私营经济是社会主义公有制经济的补充。
    | NOUN use_term permitPrivateEconomy.privateEconomyTerm  -- AI 层级原文：名词短语｜私营经济
      | ADJ "私营" =>
          model subjectCharacter := permitPrivateEconomy.privateCharacter =>
            { explanation := "旧版以私营性质限定本句主语，不是个体经济。" }
      | NOUN "经济" =>
          model subjectEconomy := permitPrivateEconomy.privateHead =>
            { explanation := "这是补充关系的主体，不是它补充的对象。" }
    | AUX "是" =>
        model attributeSupplement :
          (ObjectId → ObjectId × ObjectId × ObjectId →
            PropertyAttribution ObjectId (ObjectId × ObjectId × ObjectId)) :=
          PropertyAttribution.mk =>
            { explanation := "把补充地位赋给私营经济。" }
    | NOUN  -- AI 层级原文：名词短语｜社会主义公有制经济的补充
      | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜社会主义公有制经济的
        | NOUN  -- AI 层级原文：名词短语｜社会主义公有制经济
          | NOUN "社会主义" =>
              use_term stateNature.socialismTerm as complementedIdeology =>
                { explanation := "修饰补充关系的客体。" }
          | NOUN "公有制" =>
              model complementedOwnership := publicOwnershipFoundation.publicOwnership =>
                { explanation := "客体的所有制取自第六条，不改变私营经济本身的性质。" }
          | NOUN "经济" =>
              model complementedDomain := publicOwnershipFoundation.economicDomain =>
                { explanation := "以公有制经济为被补充者，而非某一资产。" }
        | PART "的" =>
            model supplementObject := individualSupplement.complementContext =>
                { explanation := "其后的补充地位以社会主义公有制经济为对象。" }
      | NOUN "补充" =>
          model supplement :
            (FactStatus × FactStatus → FactStatus) :=
            (fun (inScope, privateEconomy) => inScope.and privateEconomy) =>
              { explanation := "旧第三款定性为补充，不与 1999 年的市场经济组成部分混同。" }
      , { formalization := fun node =>
            model supplementRelation :
              (PropertyAttribution ObjectId (ObjectId × ObjectId × ObjectId)) :=
              (privateSupplement.attributeSupplement privateSupplement.subjectEconomy
                (privateSupplement.supplementObject privateSupplement.complementedDomain
                  privateSupplement.complementedOwnership privateSupplement.complementedIdeology)) =>
            model supplementFromSource :
              (FactStatus → (ObjectId → ObjectId → FactStatus) → FactStatus) :=
              (fun withinEdition classifies => privateSupplement.supplement
                (withinEdition, classifies privateSupplement.subjectEconomy privateSupplement.subjectCharacter)) => node }
    | PUNCT "。"

  | S protectAndAdministerPrivate source 11 "3" retained_from .amended1988 through .amended1993
    -- AI 层级原文：句子｜国家保护私营经济的合法的权利和利益，对私营经济实行引导、监督和管理。
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state =>
        { explanation := "这是该版句中的义务主体，并未指出具体执法机关。" }
    | VERB  -- AI 层级原文：动词短语｜保护私营经济的合法的权利和利益，对私营经济实行引导、监督和管理
      | VERB  -- AI 层级原文：动词短语｜保护私营经济的合法的权利和利益
        | VERB "保护" =>
            model protectionKind : NKind := .duty =>
              { explanation := "仅表达保护职责，不指明个案救济或管理措施。" }
        | NOUN model protection := protectAndAdministerPrivate.protectionKind  -- AI 层级原文：名词短语｜私营经济的合法的权利和利益
          | NOUN .adjunction condition protectedPrivate  -- AI 层级原文：名词短语·修饰｜私营经济的
            , { description := "同一私营经济归属限定两项保护对象。", adjunctDistribution := .distributive }
            | NOUN use_term permitPrivateEconomy.privateEconomyTerm  -- AI 层级原文：名词短语｜私营经济
              | ADJ "私营" .amod =>
                  model protectedCharacter := permitPrivateEconomy.privateCharacter =>
                    { explanation := "限定保护一支的经济性质。" }
              | NOUN "经济" =>
                  model protectedPrivate := permitPrivateEconomy.privateHead =>
                    { explanation := "保护一支对应的私营经济类别。" }
            | PART "的" .case, { explanation := "保护客体归属于相应私营经济。" }
          | ADJ .adjunction condition lawfulness  -- AI 层级原文：形容词短语·修饰｜合法的
            , { description := "两项对象的合法性分别核查。", adjunctDistribution := .distributive }
            | ADJ "合法" =>
                model lawfulness : ObjectId := ⟨"cn.constitution.art11.privateLawfulProtectionObject"⟩ =>
                  { explanation := "权利和利益分别核对合法性。" }
            | PART "的", { explanation := "权利和利益各自读取合法性证据。" }
          | NOUN  -- AI 层级原文：名词短语｜权利和利益
            | NOUN "权利" =>
                model right : ObjectId := ⟨"cn.constitution.art11.privateProtectedRight"⟩ =>
                  { explanation := "保护客体之一。" }
            | CCONJ "和", { explanation := "权利和利益都进入保护判断。" }
            | NOUN "利益" .conj =>
                model interest : ObjectId := ⟨"cn.constitution.art11.privateProtectedInterest"⟩ =>
                  { explanation := "保护利益并不由权利的证据代替。" }

      | PUNCT "，"
      | VERB .conj as regulation
        -- AI 层级原文：动词短语｜对私营经济实行引导、监督和管理
        | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜对私营经济
          | ADP "对" => model targetRole : ArgumentStructure.ThetaRole := .theme =>
                  { explanation := "监管分支独立判定其对象。" }
          | NOUN .obl use_term permitPrivateEconomy.privateEconomyTerm  -- AI 层级原文：名词短语｜私营经济
            | ADJ "私营" .amod =>
                model regulatedCharacter := permitPrivateEconomy.privateCharacter =>
                  { explanation := "限定监管一支的经济性质。" }
            | NOUN "经济" =>
                model regulatedPrivate := permitPrivateEconomy.privateHead =>
                  { explanation := "监管一支对应的私营经济类别。" }
        | VERB "实行" .compound, { explanation := "语法支撑词，非另一个监管行为。" }
        | VERB  -- AI 层级原文：动词短语｜引导、监督和管理
          | VERB "引导" =>
              model guide : ObjectId := ⟨"cn.constitution.art11.guideRegulated"⟩ =>
                { explanation := "是本版监管并列中的独立行为。" }
          | PUNCT "、"
          | VERB "监督" .conj =>
              model supervise : ObjectId := ⟨"cn.constitution.art11.superviseRegulated"⟩ =>
                { explanation := "是本版监管并列中的独立行为。" }
          | CCONJ "和", { explanation := "连接引导、监督和管理，共用私营经济对象。" }
          | VERB "管理" .conj =>
              model manage : ObjectId := ⟨"cn.constitution.art11.manageRegulated"⟩ =>
                { explanation := "是本版监管并列中的独立行为。" }
        , { description := "此分支共同适用于私营经济，不以前项个案权益的合法性作为监管条件。" }
    | PUNCT "。"

  | S administerIndividualAndPrivate source 11 "2" retained_from .amended1999 through .amended1999
    -- AI 层级原文：句子｜国家对个体经济、私营经济实行引导、监督和管理。
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state =>
        { explanation := "这是该版句中的义务主体，并未指出具体执法机关。" }
    | VERB as regulation  -- AI 层级原文：动词短语｜对个体经济、私营经济实行引导、监督和管理
      | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜对个体经济、私营经济
        | ADP "对" => model targetRole : ArgumentStructure.ThetaRole := .theme => { explanation := "两个实际监管对象。" }
        | NOUN .obl  -- AI 层级原文：名词短语｜个体经济、私营经济
          | NOUN use_term individualSupplement.individualEconomyTerm  -- AI 层级原文：名词短语｜个体经济
            | ADJ "个体" .amod =>
                model individualCharacter := individualSupplement.individualCharacter =>
                  { explanation := "取本句列举的两类经济之一，不扩大到其余类别。" }
            | NOUN "经济" =>
                model individualObject := individualSupplement.individualEconomy =>
                  { explanation := "取本句列举的两类经济之一，不扩大到其余类别。" }
          | PUNCT "、"
          | NOUN .conj use_term permitPrivateEconomy.privateEconomyTerm  -- AI 层级原文：名词短语｜私营经济
            | ADJ "私营" .amod =>
                model privateCharacter := permitPrivateEconomy.privateCharacter =>
                  { explanation := "取本句列举的两类经济之一，不扩大到其余类别。" }
            | NOUN "经济" =>
                model privateObject := permitPrivateEconomy.privateHead =>
                  { explanation := "取本句列举的两类经济之一，不扩大到其余类别。" }
      | VERB "实行" .compound, { explanation := "语法支撑词，不另造独立监管行为。" }
      | VERB  -- AI 层级原文：动词短语｜引导、监督和管理
        | VERB "引导" =>
            model guide := protectAndAdministerPrivate.guide =>
              { explanation := "是本版监管并列中的独立行为。" }
        | PUNCT "、"
        | VERB "监督" .conj =>
            model supervise := protectAndAdministerPrivate.supervise =>
              { explanation := "是本版监管并列中的独立行为。" }
        | CCONJ "和", { explanation := "连接对两个所列对象实施的三项行为。" }
        | VERB "管理" .conj =>
            model manage := protectAndAdministerPrivate.manage =>
              { explanation := "是本版监管并列中的独立行为。" }
    | PUNCT "。"

  | S promoteAndSupervise source 11 "2" retained_from .amended2004
    -- AI 层级原文：句子｜国家鼓励、支持和引导非公有制经济的发展，并对非公有制经济依法实行监督和管理。
    -- 同一主体，两支分别取证；依法只限定监管。
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state =>
        { explanation := "国家是两支的主体；本句不指定具体机关。" }
    | VERB model policyModality : NKind := .duty  -- AI 层级原文：动词短语｜鼓励、支持和引导非公有制经济的发展，并对非公有制经济依法实行监督和管理
      | VERB as promotion
        -- AI 层级原文：动词短语｜鼓励、支持和引导非公有制经济的发展
        | VERB  -- AI 层级原文：动词短语｜鼓励、支持和引导
          | VERB "鼓励" =>
              model encourage : ObjectId := ⟨"cn.constitution.art11.encourage"⟩ =>
                  { explanation := "促进发展，并不决定具体资助。" }
          | PUNCT "、"
          | VERB "支持" .conj =>
              model support : ObjectId := ⟨"cn.constitution.art11.support"⟩ =>
                  { explanation := "与鼓励、引导共用发展对象。" }
          | CCONJ "和", { explanation := "三项促进行为共用发展对象。" }
          | VERB "引导" .conj =>
              model guide : ObjectId := ⟨"cn.constitution.art11.guide"⟩ =>
                  { explanation := "此处是促进发展，不是依法监管。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜非公有制经济的发展
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜非公有制经济的
            | NOUN use_term marketComponent.nonPublicEconomyTerm  -- AI 层级原文：名词短语｜非公有制经济
              | ADJ "非公有制" .amod =>
                  model promotionCharacter := marketComponent.nonPublicCharacter =>
                    { explanation := "限定经济类别，不由动作是否具有法律依据反推。" }
              | NOUN "经济" =>
                  model promotionEconomy := marketComponent.nonPublicEconomy =>
                    { explanation := "本分支的经济对象，与另一分支分别由树定位。" }
            | PART "的" .case, { explanation := "发展的类别归属。" }
          | NOUN "发展" =>
              model development : ObjectId := ⟨"cn.constitution.art11.nonPublicDevelopment"⟩ =>
                  { explanation := "三项促进动作共同指向发展，不要求发展结果已经发生。" }
      | PUNCT "，"
      | VERB .conj as regulation
        -- AI 层级原文：动词短语｜并对非公有制经济依法实行监督和管理
        | CCONJ "并" .cc, { explanation := "两支并列，各自取证。" }
        | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜对非公有制经济
          | ADP "对" => model targetRole : ArgumentStructure.ThetaRole := .theme => { explanation := "依法监管指向本分支的经济对象，不读取另一分支的发展结果。" }
          | NOUN .obl use_term marketComponent.nonPublicEconomyTerm  -- AI 层级原文：名词短语｜非公有制经济
            | ADJ "非公有制" .amod =>
                model supervisionCharacter := marketComponent.nonPublicCharacter =>
                  { explanation := "限定经济类别，不由动作是否具有法律依据反推。" }
            | NOUN "经济" =>
                model supervisionEconomy := marketComponent.nonPublicEconomy =>
                  { explanation := "本分支的经济对象，与另一分支分别由树定位。" }
        | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜依法
          | ADP "依" => model basisMarker : CnLaw.NormativeBasis := .sourceRequired => { explanation := "分别核对监督、管理的法律依据。" }
          | NOUN "法" .obl =>
              model legalBasis : ObjectId := ⟨"cn.constitution.art11.legalBasis"⟩ =>
                  { explanation := "依法限定监督和管理；由实际法律依据取证。" }
        | VERB "实行" .compound, { explanation := "语法支撑词。" }
        | VERB  -- AI 层级原文：动词短语｜监督和管理
          | VERB "监督" =>
              model supervise : ObjectId := ⟨"cn.constitution.art11.supervise"⟩ =>
                  { explanation := "对非公有制经济依法实施监督。" }
          | CCONJ "和", { explanation := "两项行为分别核对法律依据。" }
          | VERB "管理" .conj =>
              model manage : ObjectId := ⟨"cn.constitution.art11.manage"⟩ =>
                  { explanation := "对非公有制经济依法实施管理。" }
      , { description := "两支政策职责各自取证。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.NonPublicEconomy

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Query.SourceQueries.PredicateCases
import CnLaw.Kernel.Syntax.Query.SourceQueries.Cases
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«011-NonPublicEconomy»

open CnLaw CnLaw.Organization CnLaw.Syntax CnLaw.LegalModel CnLaw.Objects CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.NonPublicEconomy

private def sentences := article11.reviewProjection.get.sentences
#guard sentences.length == 24
private def rights := sentences.filter (·.legacyDeclarationKey == `protectRights)
#guard rights.length == 6
#guard rights.map (·.source.provision.paragraph) == ["1", "1", "1", "2", "2", "2"]

#guard individualSupplement.model.expected.supplement (.established, .established, .undetermined)
  == .undetermined
#guard marketComponent.model.expected.component (.established, .negated, .negated, .established, .established)
  == .established
#guard marketComponent.model.expected.component (.established, .established, .negated, .negated, .negated)
  == .negated
#guard marketComponent.model.expected.component (.established, .negated, .negated, .undetermined, .established)
  == .undetermined

private def protectionStatus (edition : Edition) (individual privateStatus other lawful : FactStatus) :=
  (protectRights.protection.queryAt edition).bind fun query =>
    (query.evaluate (⟨.established, fun object =>
      if object == protectRights.individualScope then individual
      else if object == protectRights.privateScope then privateStatus
      else if object == protectRights.otherScope then other
      else if object == protectRights.lawfulness then lawful
      else .undetermined⟩ : RuleCase (ObjectId → FactStatus))).toOption.map (·.status)

private def rightsQuery (edition : Edition) (scope : FactStatus) (party : ObjectId)
    (classify : ObjectId → FactStatus) (lawful : ObjectId → ObjectId → FactStatus) :=
  (protectRights.protection.queryAt edition).bind fun query =>
    (query.evaluate (⟨scope, party, fun object nature =>
      if (object == protectRights.individualScope && nature == protectRights.individualCharacter) ||
        (object == protectRights.privateScope && nature == protectRights.privateCharacter) ||
        (object == protectRights.otherScope && nature == protectRights.otherCharacter)
      then classify object else .negated, lawful⟩ : PartyQualifiedMemberCase)).toOption

#guard protectionStatus .enacted1982 .negated .established .negated .established == some .negated
#guard protectionStatus .amended1999 .negated .established .negated .established == some .established
#guard protectionStatus .amended1999 .negated .negated .established .established == some .negated
#guard protectionStatus .amended2004 .negated .negated .established .established == some .established
#guard protectionStatus .amended2018 .established .negated .negated .undetermined == some .undetermined

-- The historical subject choice and each protected object's own evidence
-- are read from the selected tree, not from generic unlinked inputs.
#guard rightsQuery .amended1999 .established protectRights.state
    (fun id => if id == permitPrivateEconomy.privateHead then .established else .negated)
    (fun law target => if law == protectRights.lawfulness && target == protectRights.right
      then .established else .undetermined)
  == some [(.duty, protectRights.right, .established), (.duty, protectRights.interest, .undetermined)]
#guard (rightsQuery .enacted1982 .established protectRights.state
    (fun id => if id == permitPrivateEconomy.privateHead then .established else .negated)
    (fun _ _ => .established)).any (fun values => values.all (·.2.2 == .negated))

-- Independent case oracle: the generated rule queries its actual objects.
private def privatePermissionFacts (who basis first second : FactStatus) (object : ObjectId) : FactStatus :=
  if object == permitPrivateEconomy.privateHead then who
  else if object == permitPrivateEconomy.privateScope then basis
  else if object == permitPrivateEconomy.existence then first
  else if object == permitPrivateEconomy.development then second
  else .negated

#guard permitPrivateEconomy.model.expected.permission.effect == .permission
#guard permitPrivateEconomy.model.expected.permission.activeStatus
  (.established, privatePermissionFacts .established .established .negated .established) == .established
#guard permitPrivateEconomy.model.expected.permission.activeStatus
  (.established, privatePermissionFacts .established .undetermined .established .negated) == .undetermined
#guard protectAndAdministerPrivate.model.expected.protection.activeStatus
  (.established, .established, .negated) == .negated

private def competenceExample (e : Edition) (supervise manage : FactStatus) (development : FactStatus := .established) :
    Option (List (NKind × CnLaw.Objects.ObjectId × FactStatus) × List (NKind × CnLaw.Objects.ObjectId × FactStatus)) := do
    let some promotion := promoteAndSupervise.promotion.queryAt e | none
    let some regulation := promoteAndSupervise.regulation.queryAt e | none
    let promotes : List (SourcePredicateFrame × List NormativeMemberReport) ← (promotion.evaluate
      (⟨promoteAndSupervise.state, .dependency .obj, fun frame member =>
        match frame.qualifiedObject? with
        | some nominal =>
          if nominal.head == promoteAndSupervise.development &&
             member.value == some nominal.head &&
             (nominal.modifierAt? .nmod).map (fun (binding : SourceBinding CnLaw.Objects.ObjectId) => binding.value) == some marketComponent.nonPublicEconomy &&
             nominal.qualifiers.contains marketComponent.nonPublicCharacter
          then development else .negated
        | none => .undetermined, some .established⟩ : PredicateMemberCase)).toOption
    let regulates : List (SourcePredicateFrame × List NormativeMemberReport) ← (regulation.evaluate
      (⟨promoteAndSupervise.state, .thematic .theme, fun frame member =>
        if member.value != some marketComponent.nonPublicEconomy ||
           frame.legalBasisBinding?.map (fun (binding : SourceBinding CnLaw.Objects.ObjectId) => binding.value) != some promoteAndSupervise.legalBasis
        then .negated
        else
          (Observation.predicateMemberQualifications frame member
            (fun _ target qualifier =>
              if target == marketComponent.nonPublicEconomy && qualifier == marketComponent.nonPublicCharacter
              then .established else .negated)).and
            (if frame.predicate == some promoteAndSupervise.supervise then supervise
             else if frame.predicate == some promoteAndSupervise.manage then manage else .undetermined),
        some .established⟩ : PredicateMemberCase)).toOption
    let some modality := promoteAndSupervise.policyModality.queryAt e | none
    let outputs (rows : List (SourcePredicateFrame × List NormativeMemberReport)) : List (NKind × CnLaw.Objects.ObjectId × FactStatus) :=
      rows.filterMap fun (frame, members) => do
        let action ← frame.predicate
        let [member] := members | none
        return (modality.value, action, member.status)
    return (outputs promotes, outputs regulates)

private def competenceExamples (e : Edition) (supervise manage : FactStatus) (development : FactStatus := .established) :=
  (competenceExample e supervise manage development).toList

#guard (competenceExamples .amended1999 .established .established).isEmpty
#guard (competenceExamples .amended2004 .negated .established).any (fun (promote, supervise) =>
  promote == [(.duty, promoteAndSupervise.encourage, .established),
              (.duty, promoteAndSupervise.support, .established),
              (.duty, promoteAndSupervise.guide, .established)] &&
  supervise == [(.duty, promoteAndSupervise.supervise, .negated), (.duty, promoteAndSupervise.manage, .established)])
#guard (competenceExamples .amended2018 .established .undetermined).any (fun (promote, supervise) =>
  promote.all (·.2.2 == .established) &&
  supervise == [(.duty, promoteAndSupervise.supervise, .established), (.duty, promoteAndSupervise.manage, .undetermined)])

private def withoutLegalMarker (tree : ClauseTree ReviewTypeBinding) : ClauseTree ReviewTypeBinding :=
  tree.fold fun tag children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node tag children
    if tag.terminal?.any (fun (_, token) => token.text == "法") then
      node.withDependency .obj
    else node

#guard [Edition.amended2004, .amended2018].all fun e =>
  (promoteAndSupervise.regulation.queryAt e).any fun q =>
    let bad := withoutLegalMarker q.tree
    bad.components.map (·.text) == q.tree.components.map (·.text) &&
      match ({ q with originCertificate := none, tree := bad }).evaluate
        (⟨promoteAndSupervise.state, .thematic .theme, fun _ _ => .established,
          some .established⟩ : PredicateMemberCase) with
      | .error .invalidScope => true
      | _ => false

#guard individualSupplement.termEntries.get.any (fun e => e.declaresTerm && e.spelling == "个体经济" &&
  e.source.provision.edition == "1982-12-04")
#guard permitPrivateEconomy.termEntries.get.any (fun e => e.declaresTerm && e.spelling == "私营经济" &&
  e.source.provision.edition == "1988-04-12")
#guard marketComponent.termEntries.get.any (fun e => e.declaresTerm && e.spelling == "非公有制经济" &&
  e.source.provision.edition == "1999-03-15")
#guard marketComponent.termEntries.get.any (fun e => !e.declaresTerm && e.spelling == "社会主义市场经济" &&
  e.source.provision.edition == "1999-03-15")
#guard marketComponent.marketEconomy ==
  CnLaw.Semantics.Constitution.EconomicOrder.establishSystem.market


private def individualRegulation (e : Edition) (scope : FactStatus) (party : CnLaw.Objects.ObjectId)
    (classify : CnLaw.Objects.ObjectId → FactStatus)
    (means : CnLaw.Objects.ObjectId → CnLaw.Objects.ObjectId → FactStatus) :
    Option (List (CnLaw.Objects.ObjectId × FactStatus)) := do
  let some q := administerIndividual.actions.queryAt e | none
  let rows : List (SourcePredicateFrame × List NormativeMemberReport) ← (q.evaluate
    (⟨party, .dependency .obj, fun frame member =>
      match frame.predicate, member.value, frame.membersFor? (.thematic .instrument) with
      | some action, some target, some [method] =>
        match method.value with
        | some id => (classify target).and (means action id)
        | none => .undetermined
      | _, _, _ => .undetermined, some scope⟩ : PredicateMemberCase)).toOption
  return rows.filterMap fun (frame, members) => do
    let action ← frame.predicate
    let [member] := members | none
    return (action, member.status)

private def assessIndividualRegulation (scope : FactStatus) (party : CnLaw.Objects.ObjectId)
    (classify : CnLaw.Objects.ObjectId → FactStatus)
    (means : CnLaw.Objects.ObjectId → CnLaw.Objects.ObjectId → FactStatus) :=
  (individualRegulation .enacted1982 scope party classify means).getD []

#guard [Edition.enacted1982, .amended1988, .amended1993].all fun e =>
  individualRegulation e .established administerIndividual.state
    (fun id => if id == individualSupplement.individualEconomy then .established else .negated)
    (fun action means => if means != administerIndividual.administrativeMeans then .negated
      else if action == administerIndividual.helpIndividual then .undetermined else .established)
  == some [(administerIndividual.guideIndividual, .established),
      (administerIndividual.helpIndividual, .undetermined),
      (administerIndividual.superviseIndividual, .established)]
#guard (individualRegulation .amended1999 .established administerIndividual.state
  (fun _ => .established) (fun _ _ => .established)).isNone
#guard administerIndividual.termEntries.get.any (fun e =>
  e.declaresTerm && e.spelling == "行政管理" && e.source.provision.edition == "1982-12-04")

#guard individualSupplement.supplementTarget.subject == individualSupplement.individualEconomy
#guard individualSupplement.supplementWithSource .established (fun _ => .established)
  (fun _ _ _ => .undetermined) == .undetermined
#guard individualSupplement.supplementWithSource .established (fun _ => .established)
  (fun statute rule scope =>
    if statute == individualSupplement.individualScopeLaw &&
      rule == individualSupplement.individualScopePrescription && scope == individualSupplement.individualScope
    then .established else .negated) == .established
-- The old authored query is gone. The actual generated entry derives the
-- governing authority from the clausal complement and its overt subject.
private def privatePermissionStatus (party : CnLaw.Objects.ObjectId) (scope : Organization.FactStatus)
    (belongs : CnLaw.Objects.ObjectId → Organization.FactStatus)
    (covers : CnLaw.Objects.ObjectId → CnLaw.Objects.ObjectId → CnLaw.Objects.ObjectId → Organization.FactStatus)
    (conduct : CnLaw.Objects.ObjectId → Organization.FactStatus) : Option Organization.FactStatus :=
  (permitPrivateEconomy.permission.query.evaluate (⟨scope, party, ⟨belongs, covers, conduct⟩⟩ : ScopedAuthorityCase)).toOption.map (·.status)

#guard [permitPrivateEconomy.existence, permitPrivateEconomy.development].all (fun branch =>
  privatePermissionStatus permitPrivateEconomy.permittingState .established
    (fun key => if key == permitPrivateEconomy.privateHead then .established else .negated)
    (fun _ _ _ => .established)
    (fun key => if key == branch then .established else .negated) == some .established)
#guard privatePermissionStatus permitPrivateEconomy.permittingState .established
  (fun _ => .established) (fun _ _ _ => .undetermined) (fun _ => .established) == some .undetermined
#guard privatePermissionStatus ⟨"fixture.otherAuthority"⟩ .established
  (fun _ => .established) (fun _ _ _ => .established) (fun _ => .established) == some .negated

-- The outer permission head is an NKind, not an invented legal object.
-- Its whole content clause is a named grammatical argument, with an
-- independently resolved subject of its own.
#guard
  let tree := permitPrivateEconomy.permission.query.tree
  (tree.predicateFrameAt? ⟨[1]⟩).any fun outer =>
    outer.head == some ``permitPrivateEconomy.permissionModality && outer.predicate.isNone &&
    outer.membersAt? .nsubj == some [permitPrivateEconomy.permittingState] &&
    (outer.clauseAt? .ccomp).any fun content =>
      content == ⟨[1, 1]⟩ && tree.subjectObject? content == some permitPrivateEconomy.privateHead

-- Changing the actual complement attachment must not preserve a
-- content argument just because its wording and object model agree.
#guard
  let tree := permitPrivateEconomy.permission.query.tree
  let changed : ClauseTree ReviewTypeBinding := tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.dependency == some .ccomp then node.withDependency .acl else node
  changed.components.map (·.text) == tree.components.map (·.text) &&
  (changed.predicateFrameAt? ⟨[1]⟩).any fun frame =>
    frame.clauseAt? .ccomp == none

-- Only an actual content-clause edge can borrow the governing party.
#guard
  let query := permitPrivateEconomy.permission.query
  let changed : ClauseTree ReviewTypeBinding := query.tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``permitPrivateEconomy.permission then node.withDependency .acl else node
  changed.components.map (·.text) == query.tree.components.map (·.text) &&
  (match ({ query with originCertificate := none, tree := changed }).evaluate
    (⟨.established, permitPrivateEconomy.permittingState,
      ⟨fun _ => .established, fun _ _ _ => .established, fun _ => .established⟩⟩ : ScopedAuthorityCase) with
   | .error .invalidScope => true
   | _ => false)

-- Protection for one historical form cannot supply the other form's scope.
#guard privatePermissionStatus permitPrivateEconomy.permittingState .established
  (fun _ => .established)
  (fun statute prescription scope =>
    if statute == individualSupplement.individualScopeLaw &&
      prescription == individualSupplement.individualScopePrescription &&
      scope == individualSupplement.individualScope then .established else .negated)
  (fun _ => .established) == some .negated

#guard marketComponent.componentTarget.subject == marketComponent.marketEconomy
#guard marketComponent.componentTarget.property.2.1 != individualSupplement.supplementRelation
#guard marketComponent.componentFromSource .established
  (fun head character =>
    if head == marketComponent.nonPublicEconomy && character == marketComponent.nonPublicCharacter
      then .established else .negated)
  (fun statute provision scope =>
    if statute == marketComponent.marketScopeLaw && provision == marketComponent.marketScopeProvision &&
        scope == marketComponent.marketScope then .established else .negated) == .established
#guard marketComponent.componentFromSource .established
  (fun head character =>
    if head == marketComponent.listedPrivateHead && character == marketComponent.listedPrivateCharacter
      then .established else .negated)
  (fun _ _ _ => .undetermined) == .undetermined
#guard marketComponent.componentFromSource .established
  (fun head character =>
    if head == marketComponent.listedPrivateHead && character == marketComponent.listedIndividualCharacter
      then .established else .negated)
  (fun _ _ _ => .established) == .negated

-- Later inclusion of other non-public economies must not change rights in the earlier edition.
private def otherRightsAt (edition : Edition) (rightsStatus interestsStatus : FactStatus) :=
  rightsQuery edition .established protectRights.state
      (fun id => if id == marketComponent.nonPublicEconomy then .established else .negated)
      (fun law target => if law != protectRights.lawfulness then .negated
        else if target == protectRights.right then rightsStatus
        else if target == protectRights.interest then interestsStatus else .negated)

#guard otherRightsAt .amended1999 .established .established
  == some [(.duty, protectRights.right, .negated), (.duty, protectRights.interest, .negated)]
#guard otherRightsAt .amended2004 .negated .undetermined
  == some [(.duty, protectRights.right, .negated), (.duty, protectRights.interest, .undetermined)]
#guard otherRightsAt .amended2018 .undetermined .established
  == some [(.duty, protectRights.right, .undetermined), (.duty, protectRights.interest, .established)]

#guard administerIndividual.meansKind.subject == administerIndividual.administrativeMeans
#guard (assessIndividualRegulation .established administerIndividual.state (fun _ => .established)
  (fun _ means => if means == administerIndividual.publicAdministration then .established else .undetermined)).all
  (fun (_, status) => status == .undetermined)
open administerIndividual in
#guard
  assessIndividualRegulation .established state (fun _ => .established) (fun action method =>
    if action == guideIndividual && method == administrativeMeans then .established
    else .undetermined) ==
    [(guideIndividual, .established), (helpIndividual, .undetermined), (superviseIndividual, .undetermined)] &&
  (assessIndividualRegulation .established ⟨"other-actor"⟩ (fun _ => .established) (fun _ _ => .established)).all
    (·.2 == .negated)
#guard privateSupplement.supplementRelation.subject == permitPrivateEconomy.privateHead
#guard privateSupplement.supplementRelation.property.1 != permitPrivateEconomy.privateHead
#guard privateSupplement.supplementFromSource .established
  (fun subject character =>
    if subject == permitPrivateEconomy.privateHead && character == permitPrivateEconomy.privateCharacter
      then .established else .negated) == .established
#guard privateSupplement.supplementFromSource .established
  (fun subject character =>
    if subject == individualSupplement.individualEconomy && character == individualSupplement.individualCharacter
      then .established else .negated) == .negated
#guard privateSupplement.supplementFromSource .undetermined (fun _ _ => .established) == .undetermined

#guard (protectAndAdministerPrivate.protection.query.evaluate
  (⟨.established, protectAndAdministerPrivate.state,
    fun id nature => if id == permitPrivateEconomy.privateHead && nature == permitPrivateEconomy.privateCharacter
      then .established else .negated,
    fun _ key => if key == protectAndAdministerPrivate.right then .negated else .undetermined⟩ : PartyQualifiedMemberCase)).toOption
  == some [(.duty, protectAndAdministerPrivate.right, .negated), (.duty, protectAndAdministerPrivate.interest, .undetermined)]
#guard (protectAndAdministerPrivate.protection.query.evaluate
  (⟨.established, ⟨"fixture.otherParty"⟩, fun _ _ => .established, fun _ _ => .established⟩ : PartyQualifiedMemberCase)).toOption ==
  some [(.duty, protectAndAdministerPrivate.right, .negated), (.duty, protectAndAdministerPrivate.interest, .negated)]
-- Removing the actual paired modifier's role must not be compensated by
-- an otherwise positive per-member reader.
#guard
  let tree : ClauseTree LegalModel.ReviewTypeBinding := protectAndAdministerPrivate.syntax
  let altered : ClauseTree LegalModel.ReviewTypeBinding := tree.fold fun label children =>
    let node : ClauseTree LegalModel.ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``protectAndAdministerPrivate.protectedCharacter then node.withDependency .obj else node
  match ({ protectAndAdministerPrivate.protection.query with originCertificate := none, tree := altered }).evaluate
    (⟨.established, protectAndAdministerPrivate.state,
      fun _ _ => .established, fun _ _ => .established⟩ : PartyQualifiedMemberCase) with
  | .error .invalidScope => true
  | _ => false
private def privateRegulation (e : Edition) (scope : FactStatus) (party : CnLaw.Objects.ObjectId)
    (classify : CnLaw.Objects.ObjectId → CnLaw.Objects.ObjectId → FactStatus)
    (applies : CnLaw.Objects.ObjectId → FactStatus) : Option (List (CnLaw.Objects.ObjectId × FactStatus)) := do
  let some q := protectAndAdministerPrivate.regulation.queryAt e | none
  let rows : List (SourcePredicateFrame × List NormativeMemberReport) ← (q.evaluate
    (⟨party, .thematic .theme, fun frame member =>
      match frame.predicate with
      | some action =>
        (Observation.predicateMemberQualifications frame member (fun _ target facet => classify target facet)).and
          (applies action)
      | none => .undetermined, some scope⟩ : PredicateMemberCase)).toOption
  return rows.filterMap fun (frame, members) => do
    let action ← frame.predicate
    let [member] := members | none
    return (action, member.status)

#guard [Edition.amended1988, .amended1993].all fun e =>
  privateRegulation e .established protectAndAdministerPrivate.state
    (fun id _ => if id == permitPrivateEconomy.privateHead then .established else .negated)
    (fun key => if key == protectAndAdministerPrivate.supervise then .undetermined else .established)
  == some [(protectAndAdministerPrivate.guide, .established), (protectAndAdministerPrivate.supervise, .undetermined),
      (protectAndAdministerPrivate.manage, .established)]
#guard (privateRegulation .amended1988 .established protectAndAdministerPrivate.state
  (fun id _ => if id == individualSupplement.individualEconomy then .established else .negated)
  (fun _ => .established)).any (fun rows => rows.map (·.2) == [.negated,.negated,.negated])
#guard (privateRegulation .amended1988 .established protectAndAdministerPrivate.state
  (fun _ _ => .established) (fun _ => .established)).any
    (fun rows => rows.map (·.2) == [.established,.established,.established])
#guard (privateRegulation .amended1999 .established protectAndAdministerPrivate.state
  (fun _ _ => .established) (fun _ => .established)).isNone

private def historicalRegulation (scope : FactStatus) (party : CnLaw.Objects.ObjectId)
    (classify : CnLaw.Objects.ObjectId → CnLaw.Objects.ObjectId → FactStatus)
    (applies : CnLaw.Objects.ObjectId → FactStatus) : Option (List (CnLaw.Objects.ObjectId × FactStatus)) := do
    let some q := administerIndividualAndPrivate.regulation.queryAt .amended1999 | none
    let rows : List (SourcePredicateFrame × List NormativeMemberReport) ← (q.evaluate
      (⟨party, .thematic .theme, fun frame member =>
        match frame.predicate with
        | some action =>
          (Observation.predicateMemberQualifications frame member (fun _ target facet => classify target facet)).and
            (applies action)
        | none => .undetermined, some scope⟩ : PredicateMemberCase)).toOption
    return rows.filterMap fun (frame, members) => do
      let action ← frame.predicate
      guard (members.length == 2)
      return (action, FactStatus.any (members.map (·.status)))

private def assessHistoricalRegulation (scope : FactStatus) (party : CnLaw.Objects.ObjectId)
    (classify : CnLaw.Objects.ObjectId → CnLaw.Objects.ObjectId → FactStatus)
    (applies : CnLaw.Objects.ObjectId → FactStatus) :=
  (historicalRegulation scope party classify applies).getD []

#guard assessHistoricalRegulation .established administerIndividualAndPrivate.state
  (fun id nature => if id == individualSupplement.individualEconomy && nature == individualSupplement.individualCharacter
    then .established else .negated)
  (fun key => if key == protectAndAdministerPrivate.manage then .undetermined else .established)
  == [(protectAndAdministerPrivate.guide, .established), (protectAndAdministerPrivate.supervise, .established),
      (protectAndAdministerPrivate.manage, .undetermined)]
#guard (assessHistoricalRegulation .established administerIndividualAndPrivate.state
  (fun id _ => if id == marketComponent.nonPublicEconomy then .established else .negated)
  (fun _ => .established)).map Prod.snd == [.negated, .negated, .negated]

-- Only the private-economy branch is established. Each regulatory action
-- still needs its own evidence.
#guard (assessHistoricalRegulation .established administerIndividualAndPrivate.state
  (fun id kind => if id == permitPrivateEconomy.privateHead && kind == permitPrivateEconomy.privateCharacter
    then .established else .negated)
  (fun _ => .established)).map Prod.snd == [.established, .established, .established]
#guard (assessHistoricalRegulation .undetermined administerIndividualAndPrivate.state
  (fun _ _ => .established) (fun _ => .established)).map Prod.snd ==
    [.undetermined, .undetermined, .undetermined]
#guard (assessHistoricalRegulation .established ⟨"fixture.otherParty"⟩
  (fun _ _ => .established) (fun _ => .established)).map Prod.snd == [.negated, .negated, .negated]

-- Unknown development scope affects every promotion duty, not either regulatory duty.
#guard (competenceExamples .amended2018 .established .established .undetermined).any (fun (promotion, regulation) =>
  promotion.all (·.2.2 == .undetermined) && regulation.all (·.2.2 == .established))

-- 对监督、管理、发展分别给三态证据。未识别的动作不得借用管理依据。
private def allStates11 := [FactStatus.established, .negated, .undetermined]
#guard [Edition.amended2004, .amended2018].all fun edition =>
  allStates11.all fun a => allStates11.all fun b => allStates11.all fun development =>
    (competenceExamples edition a b development).any fun (promotion, regulation) =>
      promotion.map (·.2.2) == [development, development, development] &&
      regulation.map (·.2.2) == [a, b]

-- 旧版另有私营经济条款，不能因此把它提前加入本句。
private def editions11 :=
  [Edition.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018]

private def classCount : Edition → Nat
  | .amended2018 | .amended2004 => 3
  | .amended1999 => 2
  | _ => 1

#guard editions11.all fun e =>
  (protectRights.protection.queryAt e).isSome &&
    let query := rightsQuery e
    let kinds := [individualSupplement.individualEconomy, permitPrivateEconomy.privateHead,
      marketComponent.nonPublicEconomy]
    let expected := fun (a b : FactStatus) =>
      some [(NKind.duty, protectRights.right, a), (.duty, protectRights.interest, b)]
    query .established ⟨"other"⟩ (fun _ => .established) (fun _ _ => .established) ==
      expected .negated .negated &&
    query .undetermined CnLaw.Semantics.Constitution.GeneralPrinciple.stateNature.subject (fun _ => .established) (fun _ _ => .established) ==
      expected .undetermined .undetermined &&
    kinds.zipIdx.all fun (kind, i) =>
      allStates11.all fun status =>
        let facts := fun id => if id == kind then status else FactStatus.negated
        let covered := if i < classCount e then status else FactStatus.negated
        query .established CnLaw.Semantics.Constitution.GeneralPrinciple.stateNature.subject facts (fun key target =>
          if key != protectRights.lawfulness then .negated
          else if target == protectRights.right then .established else .undetermined) ==
            expected covered (covered.and .undetermined)

-- The generated nominal model is selected from the actual edition tree.
#guard editions11.all fun edition =>
  (protectRights.individualCoverage.queryAt edition).any fun query =>
    (query.evaluate SourceNodeCase.selected).toOption.any fun selected =>
      selected.model.expected.head == individualSupplement.individualEconomy &&
      selected.model.expected.qualifiers == [individualSupplement.individualCharacter]

#guard editions11.all fun edition =>
  ((protectRights.privateEconomy.queryAt edition).isSome) == (classCount edition >= 2) &&
  ((protectRights.other.queryAt edition).isSome) == (classCount edition >= 3)

#guard [Edition.amended2004, .amended2018].all fun edition =>
  (protectRights.other.queryAt edition).any fun query =>
    (query.evaluate SourceNodeCase.selected).toOption.any fun selected =>
      selected.model.expected.head == marketComponent.nonPublicEconomy &&
      selected.model.expected.qualifiers == [marketComponent.nonPublicCharacter]

-- Same printed tokens, names, dependencies and anchors, but an altered
-- object identity cannot impersonate the authoritative edition model.
#guard
  ((protectRights.retainedSyntax .amended2004).join).any fun original =>
    let altered : ClauseTree ReviewTypeBinding := original.fold fun label children =>
      let changed := match label with
      | .terminal category token =>
        if category.fields.contains ``protectRights.otherCharacter then
          .terminal { category with payloads := category.payloads.map fun payload =>
            if payload.declaration == some ``protectRights.otherCharacter then
              { payload with identity := some ⟨"fixture.alteredOwnership"⟩ }
            else payload } token
        else label
      | _ => label
      RoseTree.node changed children
    altered.components.map (·.text) == original.components.map (·.text) &&
    altered.layout.requiredAnchors == original.layout.requiredAnchors &&
    (altered.nominalFrameFor? `CnLaw.Semantics.Constitution.NonPublicEconomy.protectRights.other).any (fun frame =>
      frame.qualifiers == [⟨"fixture.alteredOwnership"⟩]) &&
    (protectRights.retainedSource.evaluate .amended2004 altered).isNone

-- 相同字面下对调两个经济类别，或撤掉合法性证据落点。
private def corruptRights (tree : ClauseTree ReviewTypeBinding) (swap : Bool) :
    ClauseTree ReviewTypeBinding :=
  tree.fold fun tag children =>
    let label := match tag with
      | .terminal category token =>
        if !swap && token.text == "合法" then
          .terminal { category with tokenLayout := .token, anchor := none } token
        else if swap && token.text == "经济" then
          match category.anchor with
          | some a =>
            let bad := { a with slot := if a.slot == `individualScope then `privateScope
              else if a.slot == `privateScope then `individualScope else a.slot }
            .terminal { category with tokenLayout := .anchored bad, anchor := some bad } token
          | none => tag
        else tag
      | _ => tag
    RoseTree.node label children

#guard editions11.all fun e =>
  ((protectRights.retainedSyntax e).join).any fun tree =>
    ([false, true].all fun swap =>
      let bad := corruptRights tree swap
      bad.components.map (·.text) == tree.components.map (·.text) &&
        (protectRights.retainedSource.evaluate e bad).isNone) &&
    editions11.all fun other =>
      (protectRights.retainedSource.evaluate other tree).isSome == (classCount e == classCount other)

private def children11 (row : SentenceProjection) (whole : String) (parts : List String)
    (conjuncts : List Nat := []) (modifiers : List Nat := []) : Bool :=
  row.tree.subtrees.any fun node =>
    String.join (Tree.tokens node) == whole && node.children.map (String.join ∘ Tree.tokens) == parts &&
    node.children.zipIdx.all fun (child, i) =>
      ((child.value.cat.dependency == some .conj) == conjuncts.contains i) &&
      ((match child.value with | .phrase _ .adjunction => true | _ => false) == modifiers.contains i)

#guard rights.all fun row =>
  let group := (row.source.quotation.dropEnd 1).drop "国家保护".length
  let owners := (group.dropEnd "合法的权利和利益".length).toString
  children11 row group.toString [owners, "合法的", "权利和利益"] [] [0, 1] &&
    children11 row "权利和利益" ["权利", "和", "利益"] [2]

#guard (sentences.filter (·.legacyDeclarationKey == `promoteAndSupervise)).length == 2
#guard sentences.all fun row => row.legacyDeclarationKey != `promoteAndSupervise ||
  (children11 row "鼓励、支持和引导非公有制经济的发展" ["鼓励、支持和引导", "非公有制经济的发展"] &&
   children11 row "鼓励、支持和引导" ["鼓励", "、", "支持", "和", "引导"] [2, 4] &&
   children11 row "非公有制经济的发展" ["非公有制经济的", "发展"] [] [0] &&
   children11 row "并对非公有制经济依法实行监督和管理" ["并", "对非公有制经济", "依法", "实行", "监督和管理"] [] [1, 2] &&
   children11 row "监督和管理" ["监督", "和", "管理"] [2])

-- Compare the generated rule with the source group, including unknown evidence.
open CnLaw.Syntax in
#guard (protectAndAdministerPrivate.syntax.fieldOccurrence? ``protectAndAdministerPrivate.protection).any fun (_, part) =>
  part.value.cat.conditionGrouping == some .all &&
  (ClauseTree.compileTuple part `protectedPrivate [`lawfulness]).toOption.any fun plan =>
    let states := [FactStatus.established, .negated, .undetermined]
    states.all fun a => states.all fun b =>
      protectAndAdministerPrivate.protection.activeStatus (.established, a, b) ==
        plan.evaluate (a, b)

open CnLaw.Syntax CnLaw.Organization in
#guard (permitPrivateEconomy.syntax.fieldOccurrence? ``permitPrivateEconomy.permission).any fun (_, part) =>
  part.value.cat.conditionGrouping == some .all &&
  (ClauseTree.compileTuple part `privateHead [`privateScope, `existence, `development]).toOption.any fun plan =>
    let states := [FactStatus.established, .negated, .undetermined]
    states.all fun who => states.all fun basis =>
    states.all fun a => states.all fun b =>
      let expected := (who.and basis).and (a.or b)
      plan.evaluate (who, basis, a, b) == expected &&
        permitPrivateEconomy.permission.activeStatus (.established, privatePermissionFacts who basis a b) == expected
-- Exhaustively compare the generated case query to the independent
-- four-fact expression. It must pass exactly the original legal objects
-- to the instrument and action providers, not just yield a matching Boolean.
private def privateCaseAgreement (who : FactStatus) : Bool :=
  let states := [FactStatus.established, .negated, .undetermined]
  states.all fun basis => states.all fun a => states.all fun b =>
    privatePermissionStatus permitPrivateEconomy.permittingState .established
      (fun object => if object == permitPrivateEconomy.privateHead then who else .negated)
      (fun law provision scope =>
        if law == permitPrivateEconomy.privateScopeLaw &&
           provision == permitPrivateEconomy.privateScopePrescription &&
           scope == permitPrivateEconomy.privateScope then basis else .negated)
      (fun action =>
        if action == permitPrivateEconomy.existence then a
        else if action == permitPrivateEconomy.development then b else .negated) ==
      some ((who.and basis).and (a.or b))

#guard privateCaseAgreement .established
#guard privateCaseAgreement .negated
#guard privateCaseAgreement .undetermined

-- The shared provider rejects a mistyped provision qualifier before
-- any alternative can short-circuit evaluation of the actual plan.
open CnLaw.Syntax in
#guard (let tree := permitPrivateEconomy.syntax
  let wrong : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := tree.fold fun label children =>
    let node : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := RoseTree.node label children
    if label.cat.objectBinding.any (·.1 == ``permitPrivateEconomy.privateScopeLaw) then node.withDependency .obj else node
  let facts : ScopedPredicateEvidence := ⟨fun _ => .established, fun _ _ _ => .established, fun _ => .established⟩
  let field := clause_field permitPrivateEconomy.model.Shape.permission
  (tree.queryRule permitPrivateEconomy.model field .established facts (agreement := none)).toOption.any
      (·.status == .established) &&
    (wrong.queryRule permitPrivateEconomy.model field .established facts (agreement := none)).toOption.isNone)

-- Same words, identical law and provision IDs, and identical inner role
-- tags. Moving the instrument into an unrelated unmarked branch must not
-- silently turn it into the provision's modifier.
open CnLaw.Syntax in
#guard
  let tree := permitPrivateEconomy.syntax
  let wrong : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := tree.fold fun label children =>
    let node : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := RoseTree.node label children
    if label.cat.objectBinding.any (·.1 == ``permitPrivateEconomy.privateScopeLaw) then
      ClauseTree.nativePhrase .NOUN .projection [node]
    else node
  let facts : ScopedPredicateEvidence := ⟨fun _ => .established, fun _ _ _ => .established, fun _ => .established⟩
  let field := clause_field permitPrivateEconomy.model.Shape.permission
  tree.components.map (·.text) == wrong.components.map (·.text) &&
    (wrong.queryRule permitPrivateEconomy.model field .established facts (agreement := none)).toOption.isNone

CNLAW-END-TESTS -/
