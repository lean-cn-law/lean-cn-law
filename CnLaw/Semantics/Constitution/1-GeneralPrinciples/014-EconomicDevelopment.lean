import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 宪法总纲：发展生产力、民生与社会保障

「通过」统领发展生产力的措施；改善民生须区分发展生产的基础与其他政策安排。
2004 年单独新增社会保障第四款，不把制度层面的职责当作已成立的个案待遇。
-/
namespace CnLaw.Semantics.Constitution.EconomicDevelopment
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article14
  retained_from .enacted1982
  where
  | S developProductivity source 14 "1"
    -- AI 层级原文：句子｜国家通过提高劳动者的积极性和技术水平，推广先进的科学技术，完善经济管理体制和企业经营管理制度，实行各种形式的社会主义责任制，改进劳动组织，以不断提高劳动生产率和经济效益，发展社会生产力。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜国家
      | NOUN "国家" => use_term protectionAndRelations.stateActorTerm as state =>
          { explanation := "措施、目标及发展生产力的共同主体。" }
      , { description := "默认读法的主语。"
          syntaxRef := some `productivityMainSubject }
    | ADP .adjunction .advcl
      -- AI 层级原文：介词短语·修饰｜通过提高劳动者的积极性和技术水平，推广先进的科学技术，完善经济管理体制和企业经营管理制度，实行各种形式的社会主义责任制，改进劳动组织
      | ADP "通过" => model instrumentRole : ArgumentStructure.ThetaRole := .instrument =>
          { explanation := "措施与其实际限定证据共同核对，不以政策目标代替措施。" }
      | VERB .xcomp as measures
        -- AI 层级原文：动词短语｜提高劳动者的积极性和技术水平，推广先进的科学技术，完善经济管理体制和企业经营管理制度，实行各种形式的社会主义责任制，改进劳动组织
        | VERB  -- AI 层级原文：动词短语｜提高劳动者的积极性和技术水平
          | VERB "提高" =>
              model developWorkers : ObjectId := ⟨"cn.constitution.art14.developWorkers"⟩ =>
                { explanation := "措施作用于劳动者积极性和技术水平两方面。" }
          | NOUN .obj  -- AI 层级原文：名词短语｜劳动者的积极性和技术水平
            | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜劳动者的
              | NOUN "劳动者" =>
                  model workers : ObjectId := ⟨"cn.constitution.art14.productivityWorkers"⟩ =>
                    { explanation := "同时限定积极性和技术水平，以劳动者为归属者。" }
              | PART "的" .case, { explanation := "领属标记。" }
              , { description := "共同归属。", adjunctDistribution := .distributive }
            | NOUN  -- AI 层级原文：名词短语｜积极性和技术水平
              | NOUN "积极性" =>
                  model workerInitiative : ObjectId := ⟨"cn.constitution.art14.workerInitiative"⟩ =>
                    { explanation := "劳动者的积极性，不等于第三条地方积极性。" }
              | CCONJ "和", { explanation := "提高支配两个独立对象。" }
              | NOUN .conj  -- AI 层级原文：名词短语｜技术水平
                | NOUN "技术" .nmod =>
                    model skillDomain : ObjectId := ⟨"cn.constitution.art14.workerSkills"⟩ =>
                      { explanation := "技术方面是本项水平的对象，而非任意水平。" }
                | NOUN "水平" =>
                    model skills : ObjectId := ⟨"cn.constitution.art14.skills"⟩ =>
                      { explanation := "同由提高所支配的劳动者技术水平。" }
        | PUNCT "，"
        | VERB .conj  -- AI 层级原文：动词短语｜推广先进的科学技术
          | VERB "推广" =>
              model diffuseScience : ObjectId := ⟨"cn.constitution.art14.diffuseScience"⟩ =>
                { explanation := "推广先进科学技术是一项措施。" }
          | NOUN .obj  -- AI 层级原文：名词短语｜先进的科学技术
            | ADJ .adjunction .amod  -- AI 层级原文：形容词短语·修饰｜先进的
              | ADJ "先进" =>
                  model advanced : ObjectId := ⟨"cn.constitution.art14.advancedCharacter"⟩ =>
                    { explanation := "限制推广对象，不能用任意科学技术代替。" }
              | PART "的" .case, { explanation := "限定标记。" }
            | NOUN "科学" .nmod =>
                model science : ObjectId := ⟨"cn.constitution.art14.scienceAndTechnologyDomain"⟩ =>
                  { explanation := "与技术共同形成被先进所限定的推广对象。" }
            | NOUN "技术" =>
                model advancedScience : ObjectId := ⟨"cn.constitution.art14.advancedScience"⟩ =>
                  { explanation := "推广的客体是整个经「先进」限定的科学技术。" }
        | PUNCT "，"
        | VERB .conj  -- AI 层级原文：动词短语｜完善经济管理体制和企业经营管理制度
          | VERB "完善" =>
              model improveManagement : ObjectId := ⟨"cn.constitution.art14.improveManagement"⟩ =>
                { explanation := "同时面向经济管理体制与企业经营管理制度。" }
          | NOUN .obj  -- AI 层级原文：名词短语｜经济管理体制和企业经营管理制度
            | NOUN  -- AI 层级原文：名词短语｜经济管理体制
              | NOUN "经济" .nmod =>
                  model managementEconomicDomain := publicOwnershipFoundation.economicDomain =>
                    { explanation := "限定第一种管理体制属于经济管理。" }
              | NOUN "管理" .nmod =>
                  model economicManagementAction : ObjectId := ⟨"cn.constitution.art14.economicManagementAction"⟩ =>
                    { explanation := "管理是第一种体制的内容，不等同于经营活动。" }
              | NOUN "体制" =>
                  model economicManagement : ObjectId := ⟨"cn.constitution.art14.economicManagement"⟩ =>
                    { explanation := "完善的第一个制度对象。" }
            | CCONJ "和",
                { explanation := "完善统领两个对象，分别核证。" }
            | NOUN .conj  -- AI 层级原文：名词短语｜企业经营管理制度
              | NOUN "企业" .nmod =>
                  model enterprise : ObjectId := ⟨"cn.constitution.art14.enterprise"⟩ =>
                    { explanation := "统领经营与管理的机构类别，不是具体公司。" }
              | VERB "经营" .acl =>
                  model enterpriseOperations : ObjectId := ⟨"cn.constitution.art14.enterpriseOperations"⟩ =>
                    { explanation := "限制第二种制度的经营方面。" }
              | NOUN "管理" .nmod =>
                  model enterpriseAdministration : ObjectId := ⟨"cn.constitution.art14.enterpriseAdministration"⟩ =>
                    { explanation := "第二种制度中企业经营管理，与经济管理体制分别处理。" }
              | NOUN "制度" =>
                  model enterpriseManagement : ObjectId := ⟨"cn.constitution.art14.enterpriseManagement"⟩ =>
                    { explanation := "完善的另一对象，不能由经济管理体制直接替代。" }
        | PUNCT "，"
        | VERB .conj  -- AI 层级原文：动词短语｜实行各种形式的社会主义责任制
          | VERB "实行" =>
              model useAccountability : ObjectId := ⟨"cn.constitution.art14.useAccountability"⟩ =>
                { explanation := "实行各种形式的社会主义责任制，不列封闭形式清单。" }
          | NOUN .obj  -- AI 层级原文：名词短语｜各种形式的社会主义责任制
            | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜各种形式的
              | DET "各种" .det =>
                  model variedForms : CnLaw.Interpretation.EnumerationExtent := .nonExhaustive =>
                      { explanation := "各种限定责任制的形式，不指定种类或数量。" }
              | NOUN "形式" =>
                  model responsibilityForm : ObjectId := ⟨"cn.constitution.art14.responsibilityForm"⟩ =>
                    { explanation := "形式不封闭枚举，但不能与另一制度的形式混用。" }
              | PART "的" .case, { explanation := "形式的多样性只限定本责任制。" }
            | NOUN  -- AI 层级原文：名词短语｜社会主义责任制
              | NOUN "社会主义" .nmod =>
                  model responsibilitySocialism := stateNature.ideology =>
                    { explanation := "修饰责任制，不认定任意责任制均符合本项。" }
              | NOUN "责任制" =>
                  model socialistResponsibility : ObjectId := ⟨"cn.constitution.art14.socialistResponsibility"⟩ =>
                    { explanation := "实行的对象；「各种形式」不构成封闭清单。" }
        | PUNCT "，"
        | VERB .conj  -- AI 层级原文：动词短语｜改进劳动组织
          | VERB "改进" =>
              model improveWork : ObjectId := ⟨"cn.constitution.art14.improveWork"⟩ =>
                { explanation := "作用于劳动组织安排，不把这里的「组织」认作具体法人。" }
          | NOUN .obj  -- AI 层级原文：名词短语｜劳动组织
            | NOUN "劳动" .nmod =>
                model workOrganized : ObjectId := ⟨"cn.constitution.art14.workOrganized"⟩ =>
                  { explanation := "被组织的是劳动，不把组织读成一个法律主体。" }
            | NOUN "组织" =>
                model laborOrganization : ObjectId := ⟨"cn.constitution.art14.laborOrganization"⟩ =>
                  { explanation := "这里指劳动的组织安排，不代表一个具体法人。" }
        , { description := "五个措施的同一隐含主体受本句国家主体控制。", controlledSubject := true }
    | PUNCT "，"
    | ADP .adjunction .advcl  -- AI 层级原文：介词短语·修饰｜以不断提高劳动生产率和经济效益
      | ADP "以" => model goalRole : ArgumentStructure.ThetaRole := .goal =>
            { explanation := "保留「以」引出的目的与主谓语的区别；只有显式竞争读法才可把末项纳入目的。" }
      | VERB .xcomp  -- AI 层级原文：动词短语｜不断提高劳动生产率和经济效益
        | ADV "不断" .advmod =>
            model continuously : ObjectId :=
              ⟨"cn.constitution.art14.continuously"⟩ =>
                { explanation := "不断限定提高两个指标，不另设时间阈值。" }
        | VERB "提高" =>
            model increaseResults : ObjectId := ⟨"cn.constitution.art14.increaseProductivityResults"⟩ =>
              { explanation := "用于目的从句，支配生产率和经济效益，不是第一项手段中的提高。" }
        | NOUN .obj as aims  -- AI 层级原文：名词短语｜劳动生产率和经济效益
          | NOUN export_term laborProductivityTerm  -- AI 层级原文：名词短语｜劳动生产率
            | NOUN "劳动" .compound =>
                model workProductivity := developProductivity.workOrganized =>
                  { explanation := "限定生产率具体量度劳动。" }
            | NOUN "生产率" =>
                model productivity : ObjectId := ⟨"cn.constitution.art14.productivity"⟩ =>
                  { explanation := "目的之一，劳动生产率与后项经济效益不等同。" }
          | CCONJ "和", { explanation := "提高同时指向两个指标。" }
          | NOUN .conj export_term economicBenefitTerm  -- AI 层级原文：名词短语｜经济效益
            | NOUN "经济" .compound =>
                model benefitEconomicDomain := publicOwnershipFoundation.economicDomain =>
                  { explanation := "限定效益的领域，不推定其他效益。" }
            | NOUN "效益" =>
                model economicBenefit : ObjectId := ⟨"cn.constitution.art14.economicBenefit"⟩ =>
                  { explanation := "目的之二；并列不代表一个指标同时证明两个目标。" }
      , { description := "「以」引出前述措施的目的；默认不覆盖最后一个谓语。"
          syntaxRef := some `productivityPurposes }
    | PUNCT "，"
    | VERB model modality : NKind := .purpose  -- AI 层级原文：动词短语｜发展社会生产力
      | VERB "发展" =>
          model developMain : ObjectId := ⟨"cn.constitution.art14.developProductiveForces"⟩ =>
            { explanation := "默认主谓语；不同于目的从句中的提高。" }
      | NOUN .obj export_term productiveForcesTerm  -- AI 层级原文：名词短语｜社会生产力
        | NOUN "社会" .nmod =>
            model socialScope : ObjectId := ⟨"cn.constitution.art14.socialProductionScope"⟩ =>
              { explanation := "限定生产力的层面，不把个人产量直接当成社会生产力。" }
        | NOUN "生产力" =>
            model productiveForces : ObjectId := ⟨"cn.constitution.art14.productiveForces"⟩ =>
              { explanation := "主干所指的发展目标；与用来评价措施的生产率和效益分别记录。" }
      , { description := "默认是「国家通过……发展社会生产力」的主谓语；不证明目标已经实现。"
          syntaxCandidates := [{
            key := some `sharedProductivityPurpose
            fromTargets := [`productivityMainSubject]
            target := `productivityPurposes
            reason := "末项也可与「不断提高……」并列而共用「以」；默认保留「国家通过……发展社会生产力」这一完整主干。" }] }
    | PUNCT "。"

  | S economize source 14 "2"  -- AI 层级原文：句子｜国家厉行节约，反对浪费。
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state => { explanation := "政策主体，不是个案处罚机关。" }
    | VERB as nativePolicyActions model modality : NKind := .purpose  -- AI 层级原文：动词短语｜厉行节约，反对浪费
      | VERB  -- AI 层级原文：动词短语｜厉行节约
        | VERB "厉行" =>
            model practiceThrift : ObjectId := ⟨"cn.constitution.art14.practiceThrift"⟩ =>
              { explanation := "支配节约，表积极采取措施而不是单纯反对浪费。" }
        | NOUN "节约" .obj =>
            model thrift : ObjectId := ⟨"cn.constitution.art14.thrift"⟩ =>
              { explanation := "国家厉行的政策目的；未指明具体限额或处罚。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜反对浪费
        | VERB "反对" =>
            model opposeWaste : ObjectId := ⟨"cn.constitution.art14.opposeWaste"⟩ =>
              { explanation := "对象是浪费，不推出有权处罚。" }
        | NOUN "浪费" .obj =>
            model waste : ObjectId := ⟨"cn.constitution.art14.waste"⟩ =>
              { explanation := "与节约相配合，不从反对推得任何机关享有处罚权。" }
    | PUNCT "。"

  | S improveLiving source 14 "3"
    -- AI 层级原文：句子｜国家合理安排积累和消费，兼顾国家、集体和个人的利益，在发展生产的基础上，逐步改善人民的物质生活和文化生活。
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state => { explanation := "三个政策分支的共同主体。" }
    | VERB model policyGoal : NKind := .purpose
      -- AI 层级原文：动词短语｜合理安排积累和消费，兼顾国家、集体和个人的利益，在发展生产的基础上，逐步改善人民的物质生活和文化生活
      | VERB as arrangement  -- AI 层级原文：动词短语｜合理安排积累和消费
        | ADV "合理" .advmod =>
            model reasonable : ObjectId :=
              ⟨"cn.constitution.art14.reasonable"⟩ =>
                { explanation := "合理限定安排，未指定固定比例。" }
        | VERB "安排" =>
            model arrange : ObjectId := ⟨"cn.constitution.art14.arrange"⟩ =>
              { explanation := "合理安排积累和消费，不预定固定比例。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜积累和消费
          | NOUN "积累" =>
              model accumulation : ObjectId := ⟨"cn.constitution.art14.accumulation"⟩ =>
                { explanation := "安排的一个对象，与消费并列，不预定配比。" }
          | CCONJ "和", { explanation := "安排的两个对象分别评价。" }
          | NOUN "消费" .conj =>
              model consumption : ObjectId := ⟨"cn.constitution.art14.consumption"⟩ =>
                { explanation := "安排的另一个对象。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜兼顾国家、集体和个人的利益
        | VERB "兼顾" =>
            model balance : ObjectId := ⟨"cn.constitution.art14.balance"⟩ =>
              { explanation := "三个利益主体都纳入考量，不预定优先次序。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜国家、集体和个人的利益
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜国家、集体和个人的
            | NOUN  -- AI 层级原文：名词短语｜国家、集体和个人
              | NOUN "国家" =>
                  model nationalInterestHolder := stateNature.subject =>
                    { explanation := "在本短语里是利益主体，而不是独立出现的执行机关。" }
              | PUNCT "、"
              | NOUN "集体" .conj =>
                  model collectiveInterestHolder : ObjectId := ⟨"cn.constitution.art14.collectiveInterestHolder"⟩ =>
                    { explanation := "独立核对集体一类人的利益。" }
              | CCONJ "和", { explanation := "国家、集体、个人并列，不引入优先次序。" }
              | NOUN "个人" .conj =>
                  model personalInterestHolder : ObjectId := ⟨"cn.constitution.art14.personalInterestHolder"⟩ =>
                    { explanation := "按个人一类利益核对，不依列表次序设优先权。" }
            | PART "的" .case, { explanation := "三类主体共享利益中心词。" }
          | NOUN "利益" =>
              model interest : ObjectId := ⟨"cn.constitution.art14.interestsForBalance"⟩ =>
                { explanation := "兼顾的是三类主体利益，不是给三类主体分别下命令。" }
        , { description := "三类利益都纳入兼顾，不得仅凭并列顺序推出优先级。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜在发展生产的基础上，逐步改善人民的物质生活和文化生活
        | ADP .adjunction .obl condition productionBasis  -- AI 层级原文：介词短语·修饰｜在发展生产的基础上
          , { adjunctDistribution := .distributive }
          | ADP "在", { explanation := "与上共同标出只限定改善生活的生产基础。" }
          | NOUN .obl  -- AI 层级原文：名词短语｜发展生产的基础
            | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜发展生产的
              | VERB "发展" =>
                  model developProduction : ObjectId := ⟨"cn.constitution.art14.developProduction"⟩ =>
                    { explanation := "使生产发展，形成改善生活的共同基础。" }
              | NOUN "生产" .obj =>
                  model production : ObjectId := ⟨"cn.constitution.art14.production"⟩ =>
                    { explanation := "发展生产事实不能用经济增长这一单一表述或消费代替。" }
              | PART "的" .case, { explanation := "发展生产整体作为改善生活的基础。" }
            | NOUN "基础" =>
                model productionBasis : ObjectId := ⟨"cn.constitution.art14.productionBasis"⟩ =>
                  { explanation := "本分支共同的生产发展基础，不前移到另两项政策。" }
          | ADP "上" .case, { explanation := "生产发展只限定物质与文化生活两项改善。" }
        | PUNCT "，"
        | ADV "逐步" .advmod =>
            model progressively : ObjectId := ⟨"cn.constitution.art14.progressively"⟩ =>
              { explanation := "说明发展的过程性，不给出自定期限。" }
        | VERB "改善" =>
            model improve : ObjectId := ⟨"cn.constitution.art14.improvePeopleLife"⟩ =>
              { explanation := "改善统领两种生活；不是独立的资格或待遇。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜人民的物质生活和文化生活
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜人民的
            | NOUN "人民" =>
                use_term popularSovereignty.peopleTerm as people =>
                  { explanation := "两类生活均属人民，复用第二条的主体概念。" }
            | PART "的" .case, { explanation := "人民共同限定两类生活。" }
            , { description := "共同归属。", adjunctDistribution := .distributive }
          | NOUN  -- AI 层级原文：名词短语｜物质生活和文化生活
            | NOUN  -- AI 层级原文：名词短语｜物质生活
              | ADJ "物质" .amod =>
                  model materialAspect : ObjectId := ⟨"cn.constitution.art14.materialAspect"⟩ =>
                    { explanation := "此处限定生活的物质方面。" }
              | NOUN "生活" =>
                  model materialLife : ObjectId := ⟨"cn.constitution.art14.materialLife"⟩ =>
                    { explanation := "改善的独立方面，事实不能由另一方面代替。" }
            | CCONJ "和", { explanation := "物质生活与文化生活分开取证。" }
            | NOUN .conj  -- AI 层级原文：名词短语｜文化生活
              | ADJ "文化" .amod =>
                  model culturalAspect : ObjectId := ⟨"cn.constitution.art14.culturalAspect"⟩ =>
                    { explanation := "此处限定生活的文化方面。" }
              | NOUN "生活" =>
                  model culturalLife : ObjectId := ⟨"cn.constitution.art14.culturalLife"⟩ =>
                    { explanation := "改善的独立方面，事实不能由另一方面代替。" }
        , { description := "发展生产只限定末支，不作为安排积累消费或兼顾利益的前置条件。" }
    | PUNCT "。"

  | S establishSocialSecurity source 14 "4" retained_from .amended2004
    -- AI 层级原文：句子｜国家建立健全同经济发展水平相适应的社会保障制度。
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state =>
        { explanation := "制度建设义务的主体，并不直接决定个人待遇。" }
    | VERB model duty := NKind.duty  -- AI 层级原文：动词短语｜建立健全同经济发展水平相适应的社会保障制度
      | VERB as systemActions  -- AI 层级原文：动词短语｜建立健全
        | VERB "建立" =>
            model establish : ObjectId := ⟨"cn.constitution.art14.establishSocialSecurity"⟩ =>
              { explanation := "建立制度是本款建设职责的内容之一。" }
        | VERB "健全" .conj =>
            model improveSystem : ObjectId := ⟨"cn.constitution.art14.completeSocialSecurity"⟩ =>
              { explanation := "健全针对同一制度，建立了不等于健全。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜同经济发展水平相适应的社会保障制度
        | VERB .adjunction .acl as standard  -- AI 层级原文：动词短语·修饰｜同经济发展水平相适应的
          | ADP .adjunction .obl as reference  -- AI 层级原文：介词短语·修饰｜同经济发展水平
            | ADP "同",
                  { explanation := "以经济发展水平为社会保障制度的适配参照，不以适配事实决定建制义务。" }
            | NOUN .obl  -- AI 层级原文：名词短语｜经济发展水平
              | NOUN "经济" .compound =>
                  model economicDomain := publicOwnershipFoundation.economicDomain =>
                    { explanation := "制度所参照的是经济方面的水平。" }
              | VERB "发展" .compound =>
                  model development : ObjectId := ⟨"cn.constitution.art14.economicDevelopment"⟩ =>
                    { explanation := "衡量的是经济发展水平，不是该制度设立程度。" }
              | NOUN "水平" =>
                model level : ObjectId := ⟨"cn.constitution.art14.economicDevelopmentLevel"⟩ =>
                  { explanation := "是制度适配所参照的经济发展水平，不是义务产生的门槛。" }
          | ADV "相" =>
              model orientation : CnLaw.Syntax.RelationClaims.Orientation := .symmetric =>
                { explanation := "此处按两者相互适配理解，反向证据也指向同一关系，制度仍是建设对象。" }
          | VERB "适应" =>
              model fitRelation : ObjectId := ⟨"cn.constitution.art14.adequacyToEconomicLevel"⟩ =>
                { explanation := "连接制度和经济发展水平，不是义务生效前提。" }
          | PART "的", { explanation := "适配要求限定制度。", value := .term establishSocialSecurity.standard }
        | NOUN export_term socialSecurityTerm  -- AI 层级原文：名词短语｜社会保障制度
          | NOUN "社会" .compound =>
              model socialScope : ObjectId := ⟨"cn.constitution.art14.socialSecurityScope"⟩ =>
                { explanation := "制度定位于社会层面，不指定个案。" }
          | NOUN "保障" .compound =>
              model securityPurpose : ObjectId := ⟨"cn.constitution.art14.socialSecurityPurpose"⟩ =>
                { explanation := "制度用于保障，不能因此假定某一给付已经成立。" }
          | NOUN "制度" =>
              model system : ObjectId := ⟨"cn.constitution.art14.socialSecuritySystem"⟩ =>
                { explanation := "一个制度，不是某种个案社会保障待遇。" }
      , { description := "适应经济发展水平是制度所应达到的标准，不是国家职责产生的前提；未指定待遇或个人资格。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.EconomicDevelopment

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Tree.Relation
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Kernel.Syntax.Tree.Attachments
import CnLaw.Semantics.Constitution.Tests.Sources.Geometry
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«006-EconomicSystem»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«014-EconomicDevelopment»

namespace CnLaw.ConstitutionArticle14Checks
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Syntax.Static CnLaw.LegalModel
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.EconomicDevelopment
open CnLaw.Semantics.Constitution.Tests.Sources

private def inputs := [GeneralPrinciple.article1, GeneralPrinciple.article2,
  EthnicRelations.article4, EconomicSystem.article6, article14]
private def database := History.registryFor inputs
private def id14 (suffix : String) : ObjectId := ⟨"cn.constitution.art14." ++ suffix⟩
private def state14 : ObjectId := ⟨"cn-prc"⟩
private def values14 := [FactStatus.established,.negated,.undetermined]
private def sites14 := (HistoricalCorpus.checkedSites inputs article14).getD []
#guard sites14.length == 20
#guard (sites14.filter (·.source.provision.paragraph == "4")).map (·.source.provision.edition)
  == ["2004-03-14", "2018-03-11"]
#guard (sites14.filter (·.source.provision.paragraph == "1")).length == 6

private def field14 {db : Registry Edition} {key : ProvisionId} (s : Selected db key)
    (name : Lean.Name) : Option (Cursor s) := (query s name).toOption.map (·.cursor)

private def members14 {db : Registry Edition} {key : ProvisionId} {s : Selected db key}
    (p : Predication s) : Option (List ObjectId) :=
  p.object.participantIds.toOption

private def identities14 {db : Registry Edition} {key : ProvisionId} {s : Selected db key}
    (cs : List (Cursor s)) : Option (List ObjectId) :=
  cs.mapM (fun c => do (← c.nominalHead.toOption).objectId.toOption)

private def productivity14 (e : Edition) : Bool := (show Option Bool from do
  let db ← database.toOption
  let s ← (db.atEdition (article14.key `developProductivity) e).toOption
  let get := field14 s
  let actions := [`developProductivity.developWorkers,`developProductivity.diffuseScience,
    `developProductivity.improveManagement,`developProductivity.useAccountability,
    `developProductivity.improveWork]
  let expected := [["workerInitiative","skills"],["advancedScience"],
    ["economicManagement","enterpriseManagement"],["socialistResponsibility"],["laborOrganization"]]
  let root ← get `developProductivity
  let main ← (← get `developProductivity.developMain).predication.toOption
  guard (main.modality == some .purpose && (← main.subject.nominalHead.toOption).objectId.toOption == some state14 &&
    (← main.object.nominalHead.toOption).identity == some (id14 "productiveForces"))
  let means ← (← get `developProductivity.measures).coordination
  guard (means.members.length == 5)
  let mut seen : List ObjectId := []
  for (name, targets) in actions.zip expected do
    let act ← get name
    let p ← act.predication.toOption
    let c ← act.openComplement.toOption
    let actor ← c.subject
    guard ((← actor.nominalHead.toOption).objectId.toOption == some state14 &&
      c.preposition.binding.bind (·.meaning) == some (.participantRole .instrument) &&
      c.complement.id == (← get `developProductivity.measures).id &&
      members14 p == some (targets.map id14) &&
      means.members.any (fun member => member.node.start ≤ act.id && act.id ≤ member.id))
    let actId ← act.identity
    seen := seen ++ (targets.map id14)
    let bound ← p.targets.toOption
    guard (bound.length == targets.length && identities14 (bound.map (·.member)) == some (targets.map id14))
    for t in bound do
      let member ← t.member.nominalHead.toOption
      let target ← member.identity
      let [key] ← (t.participationDemands (1 : Nat)).toOption | none
      let .participation demand := key.role | none
      if target == id14 "enterpriseManagement" then
        let enterpriseOperations ← get `developProductivity.enterpriseOperations
        let [rel] := demand.relative | none
        guard (rel.actual.predicate.identity == some (id14 "enterpriseOperations") &&
          rel.actual.predicate.occurrence == enterpriseOperations.id &&
          rel.actual.clause == enterpriseOperations.id && rel.actual.subject.isNone &&
          rel.actual.object.isNone && rel.clausalModifiers.isEmpty)
        let wrongRelative := {key with role := .participation {demand with relative := []}}
        guard (key.read [(wrongRelative,.established)] == .undetermined)
      let qualifiers ← key.participationQualificationDemands
      guard (demand.subject.identity == .object state14 && demand.target.identity == target &&
        demand.predicate.identity == some actId)
      let facts := (key :: qualifiers).map (fun k => (k,FactStatus.established))
      let some good := key.qualifiedParticipationReport .established state14 facts | none
      let some wrong := key.qualifiedParticipationReport .established ⟨"wrong"⟩ facts | none
      let some denied := key.qualifiedParticipationReport .established state14 [(key,.negated)] | none
      guard (good.applicability.and good.observed == .established &&
        wrong.applicability.and wrong.observed == .negated &&
        denied.applicability.and denied.observed == .negated &&
        key.read [({key with instanceId := 2},.established)] == .undetermined)
  guard (seen.length == 7 && seen.eraseDups.length == 7)
  let workers ← (← get `developProductivity.developWorkers).predication.toOption
  let [initiative,skill] ← workers.targets.toOption | none
  let owner ← get `developProductivity.workers
  for target in [initiative,skill] do
    let [scope] := target.modifiers | none
    guard ((← scope.nominalHead.toOption).id == owner.id)
  let qualifiers ← (skill.member.nominalDependents (· == .nmod)).toOption
  guard (identities14 qualifiers == some [id14 "workerSkills"] &&
    (initiative.member.nominalDependents (· == .nmod)).toOption.any List.isEmpty)
  let [feature] := qualifiers | none
  let [skillKey] ← (skill.participationDemands (1 : Nat)).toOption | none
  let [initiativeKey] ← (initiative.participationDemands (1 : Nat)).toOption | none
  let skillQualifiers ← skillKey.participationQualificationDemands
  let initiativeQualifiers ← initiativeKey.participationQualificationDemands
  let [skillFeature] := skillQualifiers.filter (·.occurrence == feature.id) | none
  guard (!initiativeQualifiers.any (·.occurrence == feature.id))
  for evidence in values14 do
    let facts := (skillKey :: initiativeKey :: skillQualifiers ++ initiativeQualifiers).map
      (fun k => (k,if k == skillFeature then evidence else .established))
    let other ← initiativeKey.qualifiedParticipationReport .established state14 facts
    let actual ← skillKey.qualifiedParticipationReport .established state14 facts
    guard (actual.applicability.and actual.observed == evidence &&
      other.applicability.and other.observed == .established)
  let science ← (← get `developProductivity.diffuseScience).predication.toOption
  guard (identities14 (← (science.object.nominalDependents (· == UD.DepRel.amod)).toOption) ==
    some [id14 "advancedCharacter"])
  let accountability ← (← get `developProductivity.useAccountability).predication.toOption
  let extent ← get `developProductivity.variedForms
  let modifiers ← (accountability.object.nominalDependents (· == .nmod)).toOption
  let [forms] := modifiers.filter (fun m => m.node.start ≤ extent.id && extent.id ≤ m.id) | none
  guard (forms.node.start ≤ extent.id && extent.id ≤ forms.id &&
    extent.binding.bind (·.meaning) == some (.enumerationExtent .nonExhaustive) &&
    accountability.object.node.start ≤ forms.node.start && forms.id ≤ accountability.object.id)
  let goal ← (← get `developProductivity.increaseResults).openComplement.toOption
  let aims ← goal.object.participantIds.toOption
  guard (goal.preposition.binding.bind (·.meaning) == some (.participantRole .goal) &&
    aims == [id14 "productivity",id14 "economicBenefit"] &&
    (aims ++ [id14 "productiveForces"]).eraseDups.length == 3)
  let [choice] ← s.attachments.toOption | none
  guard (choice.key == `sharedProductivityPurpose &&
    choice.host.node.start ≤ main.predicate.id && main.predicate.id ≤ choice.host.id &&
    choice.prior.map Cursor.spelling == ["国家"] &&
    choice.target.spelling == "以不断提高劳动生产率和经济效益" &&
    root.node.start ≤ choice.target.id && choice.target.id ≤ root.id)
  let noRules : List (SyntaxModelAlternative 0 (fun (n : Nat) (_ : Unit) => n)) := []
  let .ok 0 := s.selectSyntaxModel none 0 noRules | none
  let .error .unknownCandidate := s.selectSyntaxModel (some `notAnArticle14Reading) 0 noRules | none
  let .error .noRuleForCandidate := s.selectSyntaxModel (some choice.key) 0 noRules | none
  -- The two legal query readings distinguish the actual host object.
  let mainTarget ← (← main.object.nominalHead.toOption).identity
  let baseline : List ObjectId × Option ObjectId := (aims,some mainTarget)
  let alternate : List ObjectId × Option ObjectId := (aims ++ [mainTarget],none)
  if h : alternate ≠ baseline then
    let model : SyntaxModelAlternative baseline (fun a (_ : Unit) => a) :=
      ⟨choice.key,alternate,.different () h⟩
    let .ok unchanged := s.selectSyntaxModel none baseline [model] | none
    let .ok changed := s.selectSyntaxModel (some choice.key) baseline [model] | none
    guard (unchanged == ([id14 "productivity",id14 "economicBenefit"],some (id14 "productiveForces")) &&
      changed == ([id14 "productivity",id14 "economicBenefit",id14 "productiveForces"],none))
  else return false
  let rows := s.record.tree.rows.zipIdx.map fun (row,i) =>
    if i == choice.target.id then {row with grammar.details.syntaxRef := none} else row
  let wrongTree ← certify rows
  let replace (k : ProvisionId) (atEdition : Edition) : Except Failure (Record Label Bindings) :=
    if k == article14.key `developProductivity && atEdition == e then
      .ok ⟨s.record.site,wrongTree⟩ else db.record k atEdition
  let wrongArchive : Registry Edition := {db with record := replace}
  let wrong ← (wrongArchive.atEdition (article14.key `developProductivity) e).toOption
  let .error .invalidCandidateTree := wrong.selectSyntaxModel (some choice.key) 0 noRules | none
  guard (wrong.record.tree.index.text == s.record.tree.index.text)
  return true).getD false

#guard History.supportedEditions.all productivity14

private def policies14 (e : Edition) : Bool := (show Option Bool from do
  let db ← database.toOption
  let t ← (db.atEdition (article14.key `economize) e).toOption
  let thrift ← (← field14 t `economize.practiceThrift).predication.toOption
  let waste ← (← field14 t `economize.opposeWaste).predication.toOption
  guard (thrift.modality == some .purpose && waste.modality == some .purpose &&
    members14 thrift == some [id14 "thrift"] && members14 waste == some [id14 "waste"])
  let a : FactKey Nat := ⟨t.record.site,thrift.predicate.id,1,
    .relation state14 (id14 "practiceThrift") (id14 "thrift")⟩
  let b : FactKey Nat := ⟨t.record.site,waste.predicate.id,1,
    .relation state14 (id14 "opposeWaste") (id14 "waste")⟩
  guard (a.read [(a,.established)] == .established &&
    b.read [(a,.established)] == .undetermined)
  let s ← (db.atEdition (article14.key `improveLiving) e).toOption
  let get := field14 s
  let arrange ← (← get `improveLiving.arrange).predication.toOption
  let balance ← (← get `improveLiving.balance).predication.toOption
  let improve ← (← get `improveLiving.improve).predication.toOption
  guard ([arrange,balance,improve].all (fun p => p.modality == some .purpose) &&
    [arrange,balance,improve].all (fun p => (p.subject.nominalHead.toOption.bind (fun c => c.objectId.toOption)) == some state14))
  let [accumulation,consumption] ← arrange.targets.toOption | none
  guard (identities14 [accumulation.member,consumption.member] == some
    [id14 "accumulation",id14 "consumption"] && accumulation.modifiers.isEmpty && consumption.modifiers.isEmpty)
  let manner ← (← arrange.predicate.parent?).role .advmod
  guard (manner.identity == some (id14 "reasonable"))
  let [holder] ← (balance.object.nominalDependents (· == .nmod)).toOption | none
  let holders ← holder.projectedGroup
  let holderIds ← identities14 holders.members
  guard (holderIds.length == 3 && holderIds[1]? == some (id14 "collectiveInterestHolder") &&
    holderIds[2]? == some (id14 "personalInterestHolder") &&
    (← balance.object.nominalHead.toOption).identity == some (id14 "interestsForBalance"))
  let [balanceTarget] ← balance.targets.toOption | none
  let [balanceKey] ← (balanceTarget.participationDemands (1 : Nat)).toOption | none
  let holderKeys ← balanceKey.participationQualificationDemands
  let [national,collective,personal] := holderKeys | none
  let evidence := [(balanceKey,.established),(national,.established),(collective,.undetermined),(personal,.established)]
  let some holderReport := balanceKey.qualifiedParticipationReport .established state14 evidence | none
  guard (holderKeys.map (·.read evidence) == [.established,.undetermined,.established] &&
    holderReport.applicability.and holderReport.observed == .undetermined &&
    collective.read [(national,.established),(personal,.established)] == .undetermined)
  let [material,cultural] ← improve.targets.toOption | none
  guard (identities14 [material.member,cultural.member] ==
    some [id14 "materialLife",id14 "culturalLife"])
  let person ← get `improveLiving.people
  let basis ← (← improve.predicate.parent?).role .obl
  let progressively ← (← improve.predicate.parent?).role .advmod
  guard (progressively.identity == some (id14 "progressively") &&
    basis.node.row.input == some `improveLiving.productionBasis &&
    !arrange.distributed.any (·.id == basis.id) && !balance.distributed.any (·.id == basis.id))
  let some (_,basisNoun) := basis.adposition .obl | none
  let [development] ← (basisNoun.nominalDependents (· == .acl)).toOption | none
  let basisAct ← get `improveLiving.developProduction
  let basisObject ← development.role .obj
  guard ((← basisNoun.nominalHead.toOption).identity == some (id14 "productionBasis") &&
    development.node.start ≤ basisAct.id && basisAct.id ≤ development.id &&
    basisAct.identity == some (id14 "developProduction") &&
    basisObject.identity == some (id14 "production"))
  for (target,aspect) in [(material,"materialAspect"),(cultural,"culturalAspect")] do
    guard (target.modifiers.any (·.id == basis.id) &&
      target.modifiers.any (fun m => m.node.start ≤ person.id && person.id ≤ m.id) &&
      identities14 (← (target.member.nominalDependents (· == .amod)).toOption) == some [id14 aspect])
  let [materialKey] ← (material.participationDemands (1 : Nat)).toOption | none
  let [culturalKey] ← (cultural.participationDemands (1 : Nat)).toOption | none
  let [accKey] ← (accumulation.participationDemands (1 : Nat)).toOption | none
  let [consKey] ← (consumption.participationDemands (1 : Nat)).toOption | none
  let materialQual ← materialKey.participationQualificationDemands
  let culturalQual ← culturalKey.participationQualificationDemands
  let accQual ← accKey.participationQualificationDemands
  let consQual ← consKey.participationQualificationDemands
  let .participation acc := accKey.role | none
  let .participation cons := consKey.role | none
  let .participation mat := materialKey.role | none
  let .participation cult := culturalKey.role | none
  guard (acc.manner.map (·.identity) == [id14 "reasonable"] &&
    cons.manner.map (·.identity) == [id14 "reasonable"] &&
    mat.manner.map (·.identity) == [id14 "progressively"] &&
    cult.manner.map (·.identity) == [id14 "progressively"])
  let some basisInput := basis.node.row.input | none
  for first in values14 do
    for second in values14 do
      for other in values14 do
        let values : Facts := fun field => if field == basisInput then first else .undetermined
        let m ← (material.conditionAssessment values).toOption
        let c ← (cultural.conditionAssessment values).toOption
        let x ← (accumulation.conditionAssessment values).toOption
        let y ← (consumption.conditionAssessment values).toOption
        guard (m.status == first && c.status == first && x.status == .established && y.status == .established)
        let facts := (materialKey,second) :: (culturalKey,other) ::
          (accKey,.established) :: (consKey,.established) ::
          ((materialQual ++ culturalQual ++ accQual ++ consQual).map (fun q => (q,.established)))
        let a ← materialKey.qualifiedParticipationReport m.status state14 facts
        let b ← culturalKey.qualifiedParticipationReport c.status state14 facts
        let l ← accKey.qualifiedParticipationReport x.status state14 facts
        let r ← consKey.qualifiedParticipationReport y.status state14 facts
        let outside ← materialKey.qualifiedParticipationReport m.status ⟨"wrong"⟩ facts
        guard (a.applicability.and a.observed == first.and second &&
          b.applicability.and b.observed == first.and other &&
          l.applicability.and l.observed == .established &&
          r.applicability.and r.observed == .established &&
          outside.applicability.and outside.observed == .negated)
  for presence in values14 do
    for decision in values14 do
      let facts := [(accKey,presence),(consKey,decision)] ++
        (accQual ++ consQual).map (fun q => (q,.established))
      let x ← accKey.qualifiedParticipationReport .established state14 facts
      let y ← consKey.qualifiedParticipationReport .established state14 facts
      let wrongX ← accKey.qualifiedParticipationReport .established ⟨"wrong"⟩ facts
      let wrongY ← consKey.qualifiedParticipationReport .established ⟨"wrong"⟩ facts
      guard (x.applicability.and x.observed == presence && y.applicability.and y.observed == decision &&
        wrongX.applicability.and wrongX.observed == .negated && wrongY.applicability.and wrongY.observed == .negated)
      let [accManner] := accQual.filter (·.occurrence == manner.id) | none
      let [consManner] := consQual.filter (·.occurrence == manner.id) | none
      guard (accManner != consManner && accManner.read [(consManner,.established)] == .undetermined)
      let missingManner := facts.filter (fun (key,_) => key != accManner)
      let unresolved ← accKey.qualifiedParticipationReport .established state14 missingManner
      guard (unresolved.observed == presence.and .undetermined)
  return true).getD false

#guard History.supportedEditions.all policies14

private def security14 (e : Edition) : Bool := (show Option Bool from do
  let db ← database.toOption
  let selected := db.atEdition (article14.key `establishSocialSecurity) e
  if ![Edition.amended2004,.amended2018].contains e then return selected.toOption.isNone
  let s ← selected.toOption
  let get := field14 s
  let a ← (← get `establishSocialSecurity.establish).predication.toOption
  let b ← (← get `establishSocialSecurity.improveSystem).predication.toOption
  let standard ← a.object.objectStandard.toOption
  let standard2 ← b.object.objectStandard.toOption
  let subject ← a.subject.nominalHead.toOption
  guard (a.modality == some .duty && b.modality == some .duty &&
    subject.objectId.toOption == some state14 && a.subject.id == b.subject.id &&
    a.object.id == b.object.id && standard.predicate.id == standard2.predicate.id &&
    a.predicate.id != b.predicate.id && a.distributed.isEmpty && b.distributed.isEmpty &&
    standard.subject == id14 "socialSecuritySystem" &&
    standard.reference == id14 "economicDevelopmentLevel" &&
    standard.relation == id14 "adequacyToEconomicLevel" &&
    standard.orientation == .symmetric &&
    a.predicate.identity == some (id14 "establishSocialSecurity") &&
    b.predicate.identity == some (id14 "completeSocialSecurity"))
  let levelTerm ← get `establishSocialSecurity.level
  let econ ← get `establishSocialSecurity.economicDomain
  let development ← get `establishSocialSecurity.development
  let ref ← get `establishSocialSecurity.reference
  let some (_,reference) := ref.adposition .obl | none
  let compounds ← (reference.nominalDependents (· == .compound)).toOption
  guard ((← reference.nominalHead.toOption).id == levelTerm.id &&
    compounds.map Cursor.id == [econ.id,development.id] &&
    standard.complement.id == reference.id)
  let term ← get `establishSocialSecurity.system
  let some phrase := term.parent? | none
  guard (phrase.node.row.exports.any (fun name => name.getString! == "socialSecurityTerm"))
  let reading : ConceptReading := {
    source := s.record.site.source
    methods := [.literal]
    conclusion := "同经济发展水平相适应"
    scopeNote := "第四款" }
  let record (reverse answer : Bool) (key reference : ObjectId) :
      CnLaw.Objects.RelationClaims.DatedClaim Nat CnLaw.LawSource.SourceText :=
    let subject := standard.subject
    let endpoints := [(⟨"role.subject"⟩,if reverse then reference else subject),
      (⟨"role.reference"⟩,if reverse then subject else reference)]
    let id : ObjectId := ⟨"case.observation"⟩
    ⟨fun role => endpoints.lookup role, ⟨id,[],[⟨id,key,answer,
      ⟨fun time => time == 1⟩,.recorded reading.source⟩]⟩⟩
  let evidence : RelationClaims.EvidenceAt Nat :=
    ⟨1,[⟨standard.relation,[reading],[]⟩],[],fun _ _ => true⟩
  let yes := record false true standard.relation standard.reference
  let no := record false false standard.relation standard.reference
  let reverse := record true true standard.relation standard.reference
  let assess := fun rows => standard.assessAt {evidence with records := rows}
  guard (assess [yes] == .established && assess [reverse] == .established &&
    assess [no] == .negated && assess [yes,no,reverse] == .undetermined &&
    assess [] == .undetermined && assess [record false true (id14 "establishSocialSecurity") standard.reference] == .undetermined &&
    assess [record false true standard.relation state14] == .undetermined &&
    standard.assessAt {evidence with instant := 2,records := [reverse]} == .undetermined)
  let observeFit := fun status (target key reference : ObjectId) =>
    if target == standard.subject && key == standard.relation && reference == standard.reference then status
    else .undetermined
  guard (standard.assess (fun x _ _ => if x == standard.subject then .established else .negated) == .undetermined)
  for reversed in [true,false] do
    let fit := fun target relation reference =>
      if target == (if reversed then standard.reference else standard.subject) &&
        reference == (if reversed then standard.subject else standard.reference) &&
        relation == standard.relation then FactStatus.established else .undetermined
    let r ← (a.standardPerformance .established state14 (fun _ _ => .established)
      (fun _ => .established) fit).toOption
    guard (r.due == .established && r.standard == .established)
  for x in values14 do
    for y in values14 do
      for fit in values14 do
        let action := fun key target =>
          if target != standard.subject then FactStatus.undetermined
          else if key == id14 "establishSocialSecurity" then x
          else if key == id14 "completeSocialSecurity" then y else .undetermined
        let presence := fun target => if target == standard.subject then x else .negated
        let aReport ← (a.standardPerformance .established state14 action presence (observeFit fit)).toOption
        let bReport ← (b.standardPerformance .established state14 action presence (observeFit fit)).toOption
        let wrong ← (a.standardPerformance .established ⟨"wrong"⟩ action presence (observeFit fit)).toOption
        let uncertain ← (a.standardPerformance .undetermined state14 action presence (observeFit fit)).toOption
        guard (aReport.due == .established && bReport.due == .established &&
          aReport.action == x && bReport.action == y &&
          aReport.standard == x.and fit && bReport.standard == x.and fit &&
          wrong.due == .negated && wrong.standard == .negated && wrong.action == .negated &&
          uncertain.due == .undetermined)
  let rows := s.record.tree.rows.zipIdx.map fun (row,i) =>
    if i == reference.id then {row with grammar.dependency := some .obj} else row
  let wrongTree ← certify rows
  let replace (k : ProvisionId) (atEdition : Edition) : Except Failure (Record Label Bindings) :=
    if k == article14.key `establishSocialSecurity && atEdition == e then
      .ok ⟨s.record.site,wrongTree⟩ else db.record k atEdition
  let wrongArchive : Registry Edition := {db with record := replace}
  let wrong ← (wrongArchive.atEdition (article14.key `establishSocialSecurity) e).toOption
  let wrongVerb ← field14 wrong `establishSocialSecurity.establish
  let wrongFrame ← wrongVerb.predication.toOption
  guard (wrong.record.tree.index.text == s.record.tree.index.text &&
    wrongFrame.object.objectStandard.toOption.isNone)
  return true).getD false

#guard History.supportedEditions.all security14

private def group14 (index : Index Label Bindings) (whole : String) (parts : List String)
    (modifiers conjuncts : List Nat) : Bool := (Geometry.ofIndex index).any fun g =>
  g.positions.any fun position =>
    position.phrase && g.text position == whole &&
    (index.nodes[position.id]?).any fun node =>
      node.children.map (fun id => (g.positions[id]?).map g.text) == parts.map some &&
      node.children.zipIdx.all (fun (id,i) => (index.nodes[id]?).any fun c =>
        (!c.children.isEmpty && c.row.grammar.adjunction) == modifiers.contains i &&
        (c.row.grammar.dependency == some .conj) == conjuncts.contains i)

private def groups14 (site : Site) (index : Index Label Bindings) : Bool :=
  let group14 := group14 index
  match site.source.provision.paragraph with
  | "1" =>
    let phrases := ["提高劳动者的积极性和技术水平", "推广先进的科学技术",
      "完善经济管理体制和企业经营管理制度", "实行各种形式的社会主义责任制", "改进劳动组织"]
    let measures := String.intercalate "，" phrases
    group14 ("通过" ++ measures) ["通过", measures] [] [] &&
    group14 measures (phrases.intersperse "，") [] [2, 4, 6, 8] &&
    group14 "劳动者的积极性和技术水平" ["劳动者的", "积极性和技术水平"] [0] [] &&
    group14 "积极性和技术水平" ["积极性", "和", "技术水平"] [] [2] &&
    group14 "各种形式的社会主义责任制" ["各种形式的", "社会主义责任制"] [0] [] &&
    group14 "经济管理体制和企业经营管理制度" ["经济管理体制", "和", "企业经营管理制度"] [] [2] &&
    group14 "不断提高劳动生产率和经济效益" ["不断", "提高", "劳动生产率和经济效益"] [] [] &&
    group14 "劳动生产率和经济效益" ["劳动生产率", "和", "经济效益"] [] [2]
  | "2" => group14 "厉行节约，反对浪费" ["厉行节约", "，", "反对浪费"] [] [2]
  | "3" =>
    group14 "积累和消费" ["积累", "和", "消费"] [] [2] &&
    group14 "国家、集体和个人的利益" ["国家、集体和个人的", "利益"] [0] [] &&
    group14 "国家、集体和个人" ["国家", "、", "集体", "和", "个人"] [] [2, 4] &&
    group14 "人民的物质生活和文化生活" ["人民的", "物质生活和文化生活"] [0] [] &&
    group14 "物质生活和文化生活" ["物质生活", "和", "文化生活"] [] [2] &&
    group14 "在发展生产的基础上，逐步改善人民的物质生活和文化生活"
      ["在发展生产的基础上", "，", "逐步", "改善", "人民的物质生活和文化生活"] [0] []
  | "4" => group14 "建立健全" ["建立", "健全"] [] [1] &&
    group14 "同经济发展水平相适应的社会保障制度" ["同经济发展水平相适应的", "社会保障制度"] [0] []
  | _ => false

#guard (HistoricalCorpus.checkedSites inputs article14 groups14).any (·.length == 20)
end CnLaw.ConstitutionArticle14Checks

CNLAW-END-TESTS -/
