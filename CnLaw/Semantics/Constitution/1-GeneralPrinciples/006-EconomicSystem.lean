import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 宪法总纲：社会主义经济制度、所有制与分配

把经济制度的基础、公有制列举、原则以及初级阶段的两项制度分开。
1999 年合并旧第二款、调整一处标点并新增第二款；法源版次、款号和
适用的社会主义初级阶段不是同一条件。本文不据所有制类型认定具体财产权。
-/

namespace CnLaw.Semantics.Constitution.EconomicSystem
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article6
  retained_from .enacted1982
  where
  | S publicOwnershipFoundation source 6 "1"
    -- AI 层级原文：句子｜中华人民共和国的社会主义经济制度的基础是生产资料的社会主义公有制，即全民所有制和劳动群众集体所有制。
    | NOUN model basisOf : SourceOperation := .attribution  -- AI 层级原文：名词短语｜中华人民共和国的社会主义经济制度的基础
      | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜中华人民共和国的社会主义经济制度的
        | NOUN model nationalSystem : SourceOperation := .attribution  -- AI 层级原文：名词短语｜中华人民共和国的社会主义经济制度
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜中华人民共和国的
            | PROPN "中华人民共和国" => use_term stateNature.prcTerm as state =>
                { explanation := "复用第一条国家主体；这里限定经济制度的归属。" }
            | PART "的", { explanation := "国家限定整个经济制度。" }
          | NOUN export_term economicSystemTerm model economicSystemCharacter : SourceOperation := .attribution
            -- AI 层级原文：名词短语｜社会主义经济制度
            , { description := "被说明其基础的是整个社会主义经济制度，不等同于某一个所有制形式。" }
            | NOUN "社会主义" .nmod =>
                use_term stateNature.socialismTerm as systemDescription =>
                  { explanation := "这里限定经济制度，不把它代替本句具体的经济制度概念。" }
            | NOUN model economicDomainCharacter : SourceOperation := .attribution  -- AI 层级原文：名词短语｜经济制度
              | NOUN "经济" .compound =>
                  model economicDomain : ObjectId := ⟨"cn.constitution.art6.economicDomain"⟩ =>
                    { explanation := "限定制度属于经济，区别于法律或政治制度。" }
              | NOUN "制度" =>
                  model economicSystem : ObjectId := ⟨"cn.constitution.art6.socialistEconomicSystem"⟩ =>
                    { explanation := "制度为整个经济制度，不是其基础中的一种所有制。" }
        | PART "的", { explanation := "说明这个经济制度的基础，不能反读为基础的制度。" }
      | NOUN "基础" =>
          model basisRelation : ObjectId := ⟨"cn.constitution.art6.economicBasis"⟩ =>
            { explanation := "说明何者构成该经济制度的基础，不把基础等同于制度的全部。" }
    | AUX "是" =>
        model modality : CnLaw.NKind := .definition =>
          { explanation := "界定社会主义经济制度的基础，不是对个案的许可。" }
    | NOUN as ownershipForms  -- AI 层级原文：名词短语｜生产资料的社会主义公有制，即全民所有制和劳动群众集体所有制
      | NOUN  -- AI 层级原文：名词短语｜生产资料的社会主义公有制
        | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜生产资料的
          | NOUN export_term productionMeansTerm as productionPurpose  -- AI 层级原文：名词短语｜生产资料
            , { description := "限定公有制所指的财产对象范围，不指认个案资产归属。" }
            | NOUN "生产" .compound =>
                model productiveUse : ObjectId := ⟨"cn.constitution.art6.productionUse"⟩ =>
                  { explanation := "限定资料用于生产，范围不等同于一切资料或财产。" }
            | NOUN "资料" =>
                model productionMeans : ObjectId := ⟨"cn.constitution.art6.meansOfProduction"⟩ =>
                  { explanation := "中心词是资料；生产用途限定其在本句中的对象范围。" }
          | PART "的", { explanation := "把公有制的客体限定为生产资料。" }
        | NOUN export_term publicOwnershipTerm as publicOwnershipCharacter  -- AI 层级原文：名词短语｜社会主义公有制
          , { description := "本句把生产资料的社会主义公有制设为制度基础，后面再说明两种形式。" }
          | NOUN "社会主义" .nmod =>
              use_term stateNature.socialismTerm as publicOwnershipQualifier =>
                { explanation := "此处限定公有制，不把社会主义等同于任一具体所有制形式。" }
          | NOUN "公有制" =>
              model publicOwnership : ObjectId := ⟨"cn.constitution.art6.socialistPublicOwnership"⟩ =>
                { explanation := "指本句的社会主义公有制，不等同于个案财产权。" }
      | PUNCT "，"
      | NOUN .appos  -- AI 层级原文：名词短语｜即全民所有制和劳动群众集体所有制
        , { description := "「即」说明社会主义公有制在本句中的两种构成形式。" }
        | ADV "即" .advmod => model ownershipReading : CnLaw.Interpretation.AppositionReading := .specifies =>
            { explanation := "指回本句的社会主义公有制并引出两种形式，不是追加一个治理目标。" }
        | NOUN  -- AI 层级原文：名词短语｜全民所有制和劳动群众集体所有制
          | NOUN export_term ownershipByAllTerm  -- AI 层级原文：名词短语｜全民所有制
            , { description := "公有制形式之一，不推出每个人对具体资产有同一份额。" }
            | NOUN "全民" .nmod =>
                model allPeopleOwner : ObjectId := ⟨"cn.constitution.art6.allPeopleOwner"⟩ =>
                  { explanation := "归属表述为全民，不等同于各个人各自持有资产份额。" }
            | NOUN "所有制" =>
                model ownershipByAll : ObjectId := ⟨"cn.constitution.art6.ownershipByAllPeople"⟩ =>
                  { explanation := "在全民限定下的所有制形式，不推定个人份额。" }
          | CCONJ "和", { explanation := "两种形式都接到前面的社会主义公有制。" }
          | NOUN .conj export_term collectiveOwnershipTerm  -- AI 层级原文：名词短语｜劳动群众集体所有制
            , { description := "公有制的另一种形式，不确认具体集体或资产权利。" }
            | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜劳动群众集体
              | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜劳动群众
                | NOUN "劳动" .amod =>
                    model workerQualifier : ObjectId := ⟨"cn.constitution.art6.labourQualifier"⟩ =>
                      { explanation := "限定群众的语义范围，不用此句认定个人身份。" }
                | NOUN "群众" =>
                    model workersAsGroup : ObjectId := ⟨"cn.constitution.art6.workingPeople"⟩ =>
                      { explanation := "劳动群众是集体的来源，不能反推某人或某单位的成员。" }
              | NOUN "集体" =>
                  model collectiveOwner : ObjectId := ⟨"cn.constitution.art6.collectiveOwner"⟩ =>
                    { explanation := "所有制的归属单位是劳动群众集体，区别于每个人。" }
            | NOUN "所有制" =>
                model collectiveOwnership : ObjectId := ⟨"cn.constitution.art6.collectiveOwnershipByWorkers"⟩ =>
                  { explanation := "劳动群众集体的所有制形式，不等同于全民所有制。" }
      , { description := "生产资料限定公有制的宾域；公有制构成经济制度的基础，不等同于全部制度。" }
    | PUNCT "。"

  | S publicOwnershipPrinciples source 6 "2" retained_from .enacted1982 through .amended1993
    -- AI 层级原文：句子｜社会主义公有制消灭人剥削人的制度，实行各尽所能，按劳分配的原则。
      source 6 "1" retained_from .amended1999
      ({ conclusion := "同一公有制说明消灭人剥削人的制度，并实行各尽所能、按劳分配的原则。",
         scopeNote := "不把制度层面的表述作为个案事实；本句没有具体分配率。" })
    | NOUN  -- AI 层级原文：名词短语｜社会主义公有制
      | NOUN "社会主义" =>
          use_term stateNature.socialismTerm as retainedIdeology =>
            { explanation := "复用第一条的社会主义，只限定本句公有制。" }
      | NOUN "公有制" =>
          model owner := publicOwnershipFoundation.publicOwnership =>
            { explanation := "沿用首句所说的公有制，两项谓语均属于这个制度层次。" }
    | VERB  -- AI 层级原文：动词短语｜消灭人剥削人的制度，实行各尽所能，按劳分配的原则
      | VERB  -- AI 层级原文：动词短语｜消灭人剥削人的制度
        | VERB "消灭" =>
            model abolish : ObjectId := ⟨"cn.constitution.art6.eliminateExploitationSystem"⟩ =>
              { explanation := "本句以「人剥削人的制度」为对象，不由此推断个案没有剥削事实。" }
        | NOUN  -- AI 层级原文：名词短语｜人剥削人的制度
          | S .acl  -- AI 层级原文：从句｜人剥削人的
            | S as exploitationRoles
              -- AI 层级原文：从句｜人剥削人
              | NOUN "人" .nsubj =>
                  model exploiterKind := CnLaw.Objects.RelationClaims.Category.personRef =>
                      { explanation := "剥削关系的行为主体类别；不指认现实个人。" }
              | VERB "剥削" =>
                  model exploitationAct : ObjectId := ⟨"cn.constitution.art6.exploitationRelation"⟩ =>
                      { explanation := "制度限定所指的关系；本句不据此认定个案的事实或制裁。" }
              | NOUN "人" .obj =>
                  model exploitedKind := CnLaw.Objects.RelationClaims.Category.personRef =>
                      { explanation := "受剥削的一方属于人的类别；不等同于前面的行为主体。" }
            | PART "的", { explanation := "人剥削人整个关系限定制度。" }
          | NOUN "制度" =>
              model exploitation : ObjectId := ⟨"cn.constitution.art6.systemOfExploitation"⟩ =>
                { explanation := "被说明的对象是制度，不把两个「人」当成已经指明的现实个人。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜实行各尽所能，按劳分配的原则
        | VERB "实行" =>
            model implement : ObjectId := ⟨"cn.constitution.art6.implementDistributionPrinciples"⟩ =>
              { explanation := "作用于两个并列成分所限定的原则，不与消灭制度合成同一行为。" }
        | NOUN  -- AI 层级原文：名词短语｜各尽所能，按劳分配的原则
          | S .acl  -- AI 层级原文：从句｜各尽所能，按劳分配的
            | VERB as contributionRule
              -- AI 层级原文：动词短语｜各尽所能
              | ADV "各" .advmod =>
                  model eachContributor : CnLaw.LegalModel.ScopeQuantifier := .universal =>
                    { explanation := "分指各自所能，不把个人能力换成统一标准。" }
              | VERB "尽" =>
                  model contribution : ObjectId := ⟨"cn.constitution.art6.contributeAccordingToAbility"⟩ =>
                    { explanation := "贡献一侧的原则，不能从能力推定具体贡献数额。" }
              | NOUN .obj  -- AI 层级原文：名词短语｜所能
                | PART "所", { explanation := "所能整体作尽的宾语，能力归于各自。" }
                | AUX "能" =>
                    model ability : ObjectId := ⟨"cn.constitution.art6.individualAbility"⟩ =>
                      { explanation := "所能指各自的能力，不是分配数额的依据。" }
            | PUNCT "，" through .amended1993
            | PUNCT "、" retained_from .amended1999
            | VERB .conj export_term workBasedDistributionTerm as distributionRule  -- AI 层级原文：动词短语｜按劳分配
              , { description := "「按劳」限定整个分配原则；本层导出术语，版次模型由「分配」的类型化节点提供。" }
              | ADP .adjunction .advmod  -- AI 层级原文：介词短语·修饰｜按劳
                | ADP "按", { explanation := "按劳修饰分配，不修饰尽所能。" }
                | NOUN "劳" .obl =>
                    model distributionLabour : ObjectId := ⟨"cn.constitution.art6.distributionLabour"⟩ =>
                        { explanation := "「按」所引出的劳动依据；本句不定计量方法或比例。" }
              | VERB "分配" =>
                  model distribution : ObjectId := ⟨"cn.constitution.art6.distributeAccordingToWork"⟩ =>
                    { explanation := "分配一侧的原则；1999 年的顿号使并列读法更明确，但不独自证明法律含义变更。" }
            | PART "的", { explanation := "两项并列内容共同限定原则。" }
          | NOUN "原则" =>
              model principle : ObjectId := ⟨"cn.constitution.art6.contributionAndDistributionPrinciple"⟩ =>
                  { explanation := "同时承接各尽所能与按劳分配，不以一项代替另一项。" }
    | PUNCT "。"

  | S primaryStageSystems source 6 "2" retained_from .amended1999
    -- AI 层级原文：句子｜国家在社会主义初级阶段，坚持公有制为主体、多种所有制经济共同发展的基本经济制度，坚持按劳分配为主体、多种分配方式并存的分配制度。
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state =>
        { explanation := "国家是两项制度的共同主体；本款不指定具体机关。" }
    | VERB as stagePolicies
      -- AI 层级原文：动词短语｜在社会主义初级阶段，坚持公有制为主体、多种所有制经济共同发展的基本经济制度，坚持按劳分配为主体、多种分配方式并存的分配制度
      | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜在社会主义初级阶段
        , { description := "初级阶段共同限定两个坚持谓语。", adjunctDistribution := .distributive }
        | ADP "在", { explanation := "阶段限制同时修饰两个坚持。" }
        | NOUN .obl condition primaryStage export_term primaryStageTerm  -- AI 层级原文：名词短语｜社会主义初级阶段
          | NOUN "社会主义" .nmod =>
              use_term stateNature.socialismTerm as stageQualifier =>
                { explanation := "说明这个阶段属于哪个发展语境；不从词义计算阶段起止。" }
          | ADJ "初级" .amod =>
              model primaryStageQualifier : ObjectId := ⟨"cn.constitution.art6.primaryStageQualifier"⟩ =>
                { explanation := "限定所说的发展阶段，不从这个词计算起止或同修法日期对齐。" }
          | NOUN "阶段" =>
              model primaryStage : ObjectId := ⟨"cn.constitution.art6.primaryStageOfSocialism"⟩ =>
                { explanation := "两个「坚持」共享的阶段条件，是否处于阶段须另有证据。" }
          , { description := "限定两个「坚持」；修正生效日不等同于初级阶段起止日。" }
      | PUNCT "，" .punct
      | VERB as policies
        -- AI 层级原文：动词短语｜坚持公有制为主体、多种所有制经济共同发展的基本经济制度，坚持按劳分配为主体、多种分配方式并存的分配制度
        | VERB  -- AI 层级原文：动词短语｜坚持公有制为主体、多种所有制经济共同发展的基本经济制度
          | VERB "坚持" =>
              model retainEconomicSystem : ObjectId := ⟨"cn.constitution.art6.retainEconomicSystem"⟩ =>
                { explanation := "作用于「基本经济制度」，与另一处坚持共用阶段条件。" }
          | NOUN .obj  -- AI 层级原文：名词短语｜公有制为主体、多种所有制经济共同发展的基本经济制度
            | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜公有制为主体、多种所有制经济共同发展的
              | VERB  -- AI 层级原文：动词短语｜公有制为主体、多种所有制经济共同发展
                | S  -- AI 层级原文：从句｜公有制为主体
                  | NOUN "公有制" .nsubj =>
                      model publicComponent := publicOwnershipFoundation.publicOwnership =>
                        { explanation := "在基本经济制度中为主体，约束不同于首句「基础」。" }
                  | AUX "为" .cop, { explanation := "公有制居主体地位，不排除其他所有制。" }
                  | NOUN "主体" =>
                      model publicOwnershipPriority : ObjectId := ⟨"cn.constitution.art6.publicOwnershipPriority"⟩ =>
                        { explanation := "公有制在基本经济制度中居主体地位，不规定市场份额。" }
                | PUNCT "、"
                | S .conj  -- AI 层级原文：从句｜多种所有制经济共同发展
                  | NOUN .nsubj  -- AI 层级原文：名词短语｜多种所有制经济
                    | DET "多种" =>
                        model diverseOwnership : CnLaw.Semantics.ComparisonConditions.QuantityCriterion :=
                          (.exact ⟨.gt, 1, .count, ⟨"所有制类别", "不同类别标识去重计数"⟩⟩) =>
                          { explanation := "输入须已按所有制类别归组。本处仅对该类标识去重计数，不判定类别归属。" }
                    | NOUN "所有制" .nmod =>
                        model ownershipDiversity : ObjectId := ⟨"cn.constitution.art6.ownershipDiversity"⟩ =>
                          { explanation := "多种所有制限定经济类别；与多种分配方式是两个问题。" }
                    | NOUN "经济" =>
                        model multipleOwnership : ObjectId := ⟨"cn.constitution.art6.multipleOwnershipEconomies"⟩ =>
                          { explanation := "不同所有制经济共同发展；原文不列尽类别或固定市场份额。" }
                  | ADV "共同" .advmod as together,
                        { explanation := "共同发展联系不同所有制经济，不要求同速。", adjunctDistribution := .collective }
                  | VERB "发展" =>
                      model jointDevelopment : ObjectId := ⟨"cn.constitution.art6.jointDevelopment"⟩ =>
                        { explanation := "与「共同」合用，表示多种所有制经济共同发展，不要求速度相同。" }
              | PART "的", { explanation := "主体地位和共同发展并列限定基本经济制度。" }
            | NOUN  -- AI 层级原文：名词短语｜基本经济制度
              | ADJ "基本" .amod =>
                  model basicCharacter : ObjectId := ⟨"cn.constitution.art6.basicCharacter"⟩ =>
                    { explanation := "说明在经济制度中的地位，不推出具体市场比例。" }
              | NOUN "经济" .nmod =>
                  model policyEconomicDomain := publicOwnershipFoundation.economicDomain =>
                    { explanation := "沿用首款经济领域；不把分配制度与其两个定语混作一类。" }
              | NOUN "制度" =>
                  model basicEconomicSystem : ObjectId := ⟨"cn.constitution.art6.basicEconomicSystem"⟩ =>
                    { explanation := "两个定语并列共同限定同一个经济制度。" }
        | PUNCT "，"
        | VERB .conj  -- AI 层级原文：动词短语｜坚持按劳分配为主体、多种分配方式并存的分配制度
          | VERB "坚持" =>
              model retainDistributionSystem : ObjectId := ⟨"cn.constitution.art6.retainDistributionSystem"⟩ =>
                { explanation := "作用于「分配制度」，与另一处坚持共用阶段条件。" }
          | NOUN .obj  -- AI 层级原文：名词短语｜按劳分配为主体、多种分配方式并存的分配制度
            | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜按劳分配为主体、多种分配方式并存的
              | VERB  -- AI 层级原文：动词短语｜按劳分配为主体、多种分配方式并存
                | S  -- AI 层级原文：从句｜按劳分配为主体
                  | S .csubj use_term publicOwnershipPrinciples.workBasedDistributionTerm as workBasedDistribution  -- AI 层级原文：动词短语｜按劳分配
                    | ADP .adjunction .advmod  -- AI 层级原文：介词短语·修饰｜按劳
                      | ADP "按", { explanation := "沿用按劳修饰分配的关系。" }
                      | NOUN "劳" .obl =>
                          model primaryLabourBasis := publicOwnershipPrinciples.distributionLabour =>
                            { explanation := "复用上一款的劳动依据；主体地位不是排除其他方式。" }
                    | VERB "分配" =>
                        model primaryWorkDistribution := publicOwnershipPrinciples.distribution =>
                          { explanation := "术语所指仍是此前按劳分配原则。" }
                    , { description := "沿用此前的按劳分配原则；这里说明它在分配制度中的主体地位。" }
                  | AUX "为" .cop, { explanation := "按劳分配在分配制度中居主体地位。" }
                  | NOUN "主体" =>
                      model workDistributionPriority : ObjectId := ⟨"cn.constitution.art6.workDistributionPriority"⟩ =>
                        { explanation := "按劳分配在分配制度中居主体地位，不否定其他分配方式。" }
                | PUNCT "、"
                | S .conj  -- AI 层级原文：从句｜多种分配方式并存
                  | NOUN .nsubj  -- AI 层级原文：名词短语｜多种分配方式
                    | DET "多种" =>
                        model diverseMethods : CnLaw.Semantics.ComparisonConditions.QuantityCriterion :=
                          (.exact ⟨.gt, 1, .count, ⟨"分配方式", "不同方式标识去重计数"⟩⟩) =>
                          { explanation := "输入须已按分配方式归组。只复用去重算法，不能传入所有制类别。" }
                    | NOUN "分配" .nmod =>
                        model distributionDomain : ObjectId := ⟨"cn.constitution.art6.distributionDomain"⟩ =>
                          { explanation := "这些方式属于分配领域，不能统读为按劳分配。" }
                    | NOUN "方式" =>
                        model multipleMethods : ObjectId := ⟨"cn.constitution.art6.multipleDistributionMethods"⟩ =>
                          { explanation := "原文允许多种分配方式并存，不据此直接认定某一特定方式的适用。" }
                  | VERB "并存" =>
                      model coexistence : ObjectId := ⟨"cn.constitution.art6.distributionCoexistence"⟩ =>
                        { explanation := "不同分配方式可并存，不据此认定个案应适用某一方式。" }
              | PART "的", { explanation := "主体地位和多种方式并存共同限定分配制度。" }
            | NOUN  -- AI 层级原文：名词短语｜分配制度
              | NOUN "分配" .nmod =>
                  model policyDistributionDomain := primaryStageSystems.distributionDomain =>
                    { explanation := "制度属于分配领域，不等同于一种分配方式。" }
              | NOUN "制度" =>
                  model distributionSystem : ObjectId := ⟨"cn.constitution.art6.distributionSystem"⟩ =>
                    { explanation := "与前一分句的基本经济制度并列，不共享其中心词。" }
        , { description := "前置社会主义初级阶段同时限定两项制度；具体阶段为外部事实。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.EconomicSystem

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«006-EconomicSystem»
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.Tests.Sources.Geometry
import CnLaw.Kernel.Syntax.Tree.Predication
import CnLaw.Kernel.Syntax.Tree.Facts
import CnLaw.Kernel.Syntax.Tree.Nominal

namespace CnLaw.ConstitutionArticle6Checks
open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.GeneralPrinciple CnLaw.Semantics.Constitution.EthnicRelations CnLaw.Semantics.Constitution.EconomicSystem
open CnLaw.Semantics.Constitution.Tests.Sources
private def inputs6 := [article1,article4,article6]
private def old6 (e : Edition) : Bool := [.enacted1982,.amended1988,.amended1993].contains e
private def id6 (key : String) : ObjectId := ⟨"cn.constitution.art6." ++ key⟩
private def states6 : List FactStatus := [.established,.negated,.undetermined]
private def source6 := (HistoricalCorpus.checkedSites inputs6 article6).getD []
#guard source6.length == 15
#guard History.supportedEditions.all fun e => (HistoricalCorpus.checkedSitesAt inputs6 article6 e).any fun ss =>
  ss.map (·.source.provision.paragraph) == (if old6 e then ["1","2"] else ["1","1","2"]) &&
  ss[1]?.any (fun p => p.source.quotation.contains (if old6 e then '，' else '、') &&
    (p.source.quotation.splitOn (if old6 e then "各尽所能，" else "各尽所能、")).length == 2)

-- The recorded edition and paragraph stay independent of the semantic
-- identity of the retained sentence, even across the 1999 source relocation.
private def era6 (a b : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs6).toOption
  let key := article6.key `publicOwnershipPrinciples
  let chosen ← (db.atEdition key a).toOption
  let other ← (db.atEdition key b).toOption
  guard (chosen.record.site.source.provision.paragraph == (if old6 a then "2" else "1") &&
    other.record.site.source.provision.paragraph == (if old6 b then "2" else "1"))
  return (chosen.record.tree.rows == other.record.tree.rows) == (old6 a == old6 b) &&
    validate chosen other.record.site other.record.tree.rows == (a == b)).getD false
#guard History.supportedEditions.all fun a => History.supportedEditions.all (era6 a)

private def roles6 (e : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs6).toOption
  let s ← (db.atEdition (article6.key `publicOwnershipPrinciples) e).toOption
  let root := (← (query s `publicOwnershipPrinciples).toOption).cursor
  let [subject,group,_] ← root.children | none
  let [ideology,owner] ← subject.children | none
  let [abolish,_,implement] ← group.children | none
  let [a,arg] ← abolish.children | none
  let [modifier,head] ← arg.children | none
  let [clause,_] ← modifier.children | none
  let [person1,verb,person2] ← clause.children | none
  let [b,target] ← implement.children | none
  let [rule,principle] ← target.children | none
  let [contribution,stop,distribution,_] ← rule.children | none
  let [each,act,ability] ← contribution.children | none
  let [basis,distAct] ← distribution.children | none
  let [_,labour] ← basis.children | none
  let personRef := CnLaw.Objects.RelationClaims.Category.personRef
  let derived ← (ideology.resolve `stateNature.socialismTerm).toOption
  guard (derived.target.edition == e && derived.targetKey == article1.key `stateNature &&
    owner.identity == some (id6 "socialistPublicOwnership") &&
    [a,b].mapM Cursor.identity == some (["eliminateExploitationSystem","implementDistributionPrinciples"].map id6) &&
    head.identity == some (id6 "systemOfExploitation") && principle.identity == some (id6 "contributionAndDistributionPrinciple") &&
    modifier.node.row.grammar.dependency == some .acl && rule.node.row.grammar.dependency == some .acl &&
    person1.id != person2.id && person1.node.row.grammar.dependency == some .nsubj && person2.node.row.grammar.dependency == some .obj &&
    (← person1.binding).referent == some personRef && (← person2.binding).referent == some personRef &&
    verb.identity == some (id6 "exploitationRelation") &&
    each.node.row.grammar.dependency == some .advmod && (← each.binding).meaning == some (.quantifier .universal) &&
    act.identity == some (id6 "contributeAccordingToAbility") && ability.node.row.grammar.dependency == some .obj &&
    basis.node.row.grammar.dependency == some .advmod && labour.node.row.grammar.dependency == some .obl &&
    stop.spelling == (if old6 e then "，" else "、") && (← ability.nominalHead.toOption).identity != labour.identity &&
    distAct.id != act.id)
  return true).getD false
#guard History.supportedEditions.all roles6

private def ownership6 (e : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs6).toOption
  let s ← (db.atEdition (article6.key `publicOwnershipFoundation) e).toOption
  let root := (← (query s `publicOwnershipFoundation).toOption).cursor
  let [subject,cop,object,_] ← root.children | none
  let [modifier,basis] ← subject.children | none
  let [system,_] ← modifier.children | none
  let [state,qualified] ← system.children | none
  let [country,_] ← state.children | none
  let [ideology,domain] ← qualified.children | none
  let [economic,head] ← domain.children | none
  let [ownership,_,supplement] ← object.children | none
  let [means,publicPhrase] ← ownership.children | none
  let [production,_] ← means.children | none
  let [_,productionHead] ← production.children | none
  let [publicIdeology,publicHead] ← publicPhrase.children | none
  let [explanation,forms] ← supplement.children | none
  let group ← forms.coordination
  let [all,collective] := group.members | none
  let [allOwner,allHead] ← all.children | none
  let [workerGroup,collectiveHead] ← collective.children | none
  let [workers,collectiveOwner] ← workerGroup.children | none
  let [labour,workersHead] ← workers.children | none
  let ref ← (country.resolve `stateNature.prcTerm).toOption
  let socialism ← (ideology.resolve `stateNature.socialismTerm).toOption
  let publicSocialism ← (publicIdeology.resolve `stateNature.socialismTerm).toOption
  guard (ref.target.edition == e && ref.origin.identity == some ⟨"cn-prc"⟩ && socialism.origin.id == publicSocialism.origin.id &&
    basis.identity == some (id6 "economicBasis") && economic.identity == some (id6 "economicDomain") &&
    head.identity == some (id6 "socialistEconomicSystem") && modifier.node.row.grammar.dependency == some .nmod &&
    cop.modality == some .definition && productionHead.identity == some (id6 "meansOfProduction") &&
    publicHead.identity == some (id6 "socialistPublicOwnership") && means.node.row.grammar.dependency == some .nmod &&
    supplement.node.row.grammar.dependency == some .appos && explanation.spelling == "即" &&
    (← explanation.binding).meaning == some (.appositionReading .specifies) &&
    allHead.identity == some (id6 "ownershipByAllPeople") && collectiveHead.identity == some (id6 "collectiveOwnershipByWorkers") &&
    allOwner.identity == some (id6 "allPeopleOwner") && collectiveOwner.identity == some (id6 "collectiveOwner") &&
    labour.identity == some (id6 "labourQualifier") && workersHead.identity == some (id6 "workingPeople") &&
    (← all.nominalHead.toOption).id == allHead.id && (← collective.nominalHead.toOption).id == collectiveHead.id &&
    allOwner.id != collectiveOwner.id && (← all.nominalOwner.toOption) == some (id6 "allPeopleOwner") &&
    (← collective.nominalOwner.toOption) == some (id6 "collectiveOwner"))
  return true).getD false
#guard History.supportedEditions.all ownership6

open CnLaw.Semantics.ComparisonConditions in
private def stage6 (e : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs6).toOption
  let key := article6.key `primaryStageSystems
  if old6 e then return (db.atEdition key e).toOption.isNone
  let s ← (db.atEdition key e).toOption
  let root := (← (query s `primaryStageSystems).toOption).cursor
  let phase := (← (query s `primaryStageSystems.primaryStage).toOption).cursor
  let state := (← (query s `primaryStageSystems.state).toOption).cursor
  let [subject,clause,_] ← root.children | none
  let [scope,_,policies] ← clause.children | none
  let [_,phasePhrase] ← scope.children | none
  let [socialism,qualifier,head] ← phasePhrase.children | none
  let ref ← (state.resolve `protectionAndRelations.stateActorTerm).toOption
  guard (ref.target.edition == e && ref.targetKey == article4.key `protectionAndRelations && ref.origin.identity == some ⟨"cn-prc"⟩ &&
    subject.id == state.id && scope.node.row.grammar.dependency == some .obl && scope.node.row.grammar.distribution == .distributive &&
    phase.id == head.id && phase.identity == some (id6 "primaryStageOfSocialism") &&
    socialism.node.row.grammar.dependency == some .nmod && qualifier.node.row.grammar.dependency == some .amod &&
    qualifier.identity == some (id6 "primaryStageQualifier"))
  let [economic,_,distribution] ← policies.children | none
  let [action1,target1] ← economic.children | none
  let [action2,target2] ← distribution.children | none
  let first ← action1.predication.toOption
  let second ← action2.predication.toOption
  let [t1] ← first.targets.toOption | none
  let [t2] ← second.targets.toOption | none
  guard (first.subject.id == state.id && second.subject.id == state.id && first.object.id == target1.id && second.object.id == target2.id &&
    t1.member.id == target1.id && t2.member.id == target2.id && t1.modifiers.map (·.id) == [scope.id] && t2.modifiers.map (·.id) == [scope.id] &&
    action1.id != action2.id && [action1,action2].mapM Cursor.identity == some (["retainEconomicSystem","retainDistributionSystem"].map id6))
  for (t,expected) in [(t1,["basicEconomicSystem","publicOwnershipPriority","jointDevelopment"]),(t2,["distributionSystem","workDistributionPriority","distributionCoexistence"])] do
    let [rel,nominal] ← t.member.children | none
    let [parts,_] ← rel.children | none
    let [priority,_,other] ← parts.children | none
    let [holder,cop,pred] ← priority.children | none
    let some os := other.children | none
    let some last := os.getLast? | none
    let nominalHead ← nominal.nominalHead.toOption
    guard (rel.node.row.grammar.dependency == some .acl && cop.node.row.grammar.dependency == some .cop &&
      [nominalHead,pred,last].mapM Cursor.identity == some (expected.map id6) &&
      (if t.member.id == target1.id then holder.node.row.grammar.dependency == some .nsubj else holder.node.row.grammar.dependency == some .csubj) &&
      other.node.row.grammar.dependency == some .conj)
  guard (states6.all fun force => states6.all fun applicability => [t1,t2].all fun t =>
    t.evaluate force (fun m a obj => if m.id == scope.id && a.id == t.frame.predicate.id && obj.id == t.member.id then applicability else .undetermined) == force.and applicability)
  let owned := (← (query s `primaryStageSystems.diverseOwnership).toOption).cursor
  let methods := (← (query s `primaryStageSystems.diverseMethods).toOption).cursor
  let some (.quantity own) := (← owned.binding).meaning | none
  let some (.quantity method) := (← methods.binding).meaning | none
  guard (owned.id != methods.id && owned.node.row.grammar.category == .lex .DET && methods.node.row.grammar.category == .lex .DET && own.basis != method.basis)
  let one : List ObjectId := [⟨"a"⟩,⟨"a"⟩]
  let two : List ObjectId := [⟨"a"⟩,⟨"b"⟩]
  for q in [own,method] do
    for (ids,expected) in [([],FactStatus.negated),(one,.negated),(two,.established)] do
      let sample : QuantitySample := ⟨ids.eraseDups.length,q.unit,q.basis,"case6"⟩
      guard (q.assessFor "case6" sample none == expected && q.assessFor "other-case" sample none == .undetermined)
  return method.assessFor "case6" ⟨2,own.unit,own.basis,"case6"⟩ none == .undetermined &&
    own.assessFor "case6" ⟨2,method.unit,method.basis,"case6"⟩ none == .undetermined
  ).getD false
#guard History.supportedEditions.all stage6
#print axioms BoundTarget.evaluate_established_iff

private def archive6 : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs6).toOption
  let key := article6.key `publicOwnershipPrinciples
  let current ← (db.atEdition key .amended2018).toOption
  let old ← (db.atEdition key .enacted1982).toOption
  let missing : Registry Edition := {db with corpus := fun _ _ => none}
  let misplaced : Registry Edition := {db with corpus := fun id ref => if id == key then some old.record.site else db.corpus id ref}
  let swapped : CnLaw.Syntax.Static.Record Label Bindings := ⟨current.record.site,old.record.tree⟩
  let alternate (id : ProvisionId) (e : Edition) : Except Failure (CnLaw.Syntax.Static.Record Label Bindings) :=
    if id == key && e == .amended2018 then .ok swapped else db.record id e
  let wrongTree : Registry Edition := {db with record := alternate}
  return (missing.atEdition key .amended2018).toOption.isNone &&
    (misplaced.atEdition key .amended2018).toOption.isNone && (wrongTree.atEdition key .amended2018).toOption.isNone &&
    (History.registryFor (article6 :: inputs6)).toOption.isNone && (db.atEdition key .amended1980).toOption.isNone
  ).getD false
#guard archive6

private def malformed6 (e : Edition) (mode : Nat) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs6).toOption
  let key := article6.key (if mode == 0 then `publicOwnershipFoundation else `publicOwnershipPrinciples)
  let s ← (db.atEdition key e).toOption
  let field ← if mode == 0 then do
      let obj := (← (query s `publicOwnershipFoundation.ownershipForms).toOption).cursor
      let [_,_,appositive] ← obj.children | none
      pure appositive
    else if mode == 1 then do
      let labour := (← (query s `publicOwnershipPrinciples.distributionLabour).toOption).cursor
      labour.parent?
    else do
      let action := (← (query s `publicOwnershipPrinciples.contribution).toOption).cursor
      let inner ← action.parent?
      inner.parent?
  let wrong := if mode == 0 then UD.DepRel.nmod else if mode == 1 then .obj else .ccomp
  let changed := s.record.tree.rows.zipIdx.map fun (row,i) => if i == field.id then
    {row with grammar.dependency := some wrong} else row
  let tree ← certify changed
  return tree.index.text == s.record.tree.index.text && !validate s s.record.site changed
  ).getD false
#guard History.supportedEditions.all fun e => (List.range 3).all (malformed6 e)

private def terms6 (e : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs6).toOption
  for (owner,names) in [(`publicOwnershipFoundation,["生产资料","社会主义公有制","全民所有制","劳动群众集体所有制","社会主义经济制度"]),
      (`publicOwnershipPrinciples,["按劳分配"])] do
    let s ← (db.atEdition (article6.key owner) e).toOption
    let idx := s.record.tree.index
    let g ← Geometry.ofIndex idx
    let exports := idx.nodes.toList.zipIdx.filterMap fun (node,i) => if node.row.exports.isEmpty then none else (g.positions[i]?).map g.text
    guard (names.all exports.contains)
  if old6 e then return true
  let s ← (db.atEdition (article6.key `primaryStageSystems) e).toOption
  let idx := s.record.tree.index
  let g ← Geometry.ofIndex idx
  let exports := idx.nodes.toList.zipIdx.filterMap fun (node,i) => if node.row.exports.isEmpty then none else (g.positions[i]?).map g.text
  guard (exports.contains "社会主义初级阶段")
  let work := (← (query s `primaryStageSystems.workBasedDistribution).toOption).cursor
  let origin ← (work.resolve `publicOwnershipPrinciples.workBasedDistributionTerm).toOption
  let actual := (← (query origin.target `publicOwnershipPrinciples.distribution).toOption).cursor
  guard (origin.targetKey == article6.key `publicOwnershipPrinciples && origin.target.edition == e &&
    origin.origin.node.start ≤ actual.id && actual.id ≤ origin.origin.id && actual.identity == some (id6 "distributeAccordingToWork"))
  let field (name : Lean.Name) := (query s (`primaryStageSystems ++ name)).toOption.map (·.cursor)
  let ed ← field `policyEconomicDomain
  let bc ← field `basicCharacter
  let od ← field `ownershipDiversity
  let dd ← field `policyDistributionDomain
  let labour ← field `primaryLabourBasis
  let joint ← field `together
  let ehead ← field `basicEconomicSystem
  let dhead ← field `distributionSystem
  guard (ed.identity == some (id6 "economicDomain") && ed.node.row.grammar.dependency == some .nmod &&
    bc.identity == some (id6 "basicCharacter") && bc.node.row.grammar.dependency == some .amod && od.identity == some (id6 "ownershipDiversity") &&
    dd.identity == some (id6 "distributionDomain") && dd.node.row.grammar.dependency == some .nmod &&
    labour.identity == some (id6 "distributionLabour") && labour.node.row.grammar.dependency == some .obl &&
    joint.node.row.grammar.distribution == .collective &&
    (← ed.parent?).id == (← ehead.parent?).id && (← dd.parent?).id == (← dhead.parent?).id &&
    (← ed.parent?).id != (← dd.parent?).id && (← labour.parent?).node.row.grammar.dependency == some .advmod)
  return true).getD false
#guard History.supportedEditions.all terms6

private def attribution6 (e : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs6).toOption
  let s ← (db.atEdition (article6.key `publicOwnershipFoundation) e).toOption
  let field (name : Lean.Name) := (query s (`publicOwnershipFoundation ++ name)).toOption.map (·.cursor)
  let outer ← field `basisOf
  let national ← field `nationalSystem
  let qualified ← field `economicSystemCharacter
  let domain ← field `economicDomainCharacter
  let system ← field `economicSystem
  let modifier ← field `economicDomain
  let basis ← field `basisRelation
  let state ← field `state
  let ideology ← field `systemDescription
  let a ← domain.attribution.toOption
  let b ← qualified.attribution.toOption
  let c ← national.attribution.toOption
  let d ← outer.attribution.toOption
  guard (a.subject.id == system.id && a.subject.identity == some (id6 "socialistEconomicSystem") &&
    a.properties.mapM Cursor.identity == some [id6 "economicDomain"] &&
    b.subject.id == domain.id && b.properties.map (·.id) == [ideology.id] &&
    c.subject.id == qualified.id && c.properties.map (·.id) == [state.id] &&
    d.subject.id == basis.id && d.properties.map (·.id) == [national.id] &&
    modifier.attribution.toOption.isNone && state.attribution.toOption.isNone)
  let [basisOwner,basisHead] ← outer.children | none
  let [systemOwner,systemHead] ← national.children | none
  let [nationalInGenitive,_] ← basisOwner.children | none
  let [countryInGenitive,_] ← systemOwner.children | none
  let [socialist,domainInQualified] ← qualified.children | none
  guard (basisHead.id == basis.id && nationalInGenitive.id == national.id && systemHead.id == qualified.id &&
    countryInGenitive.id == state.id && socialist.id == ideology.id && domainInQualified.id == domain.id &&
    basisOwner.node.row.grammar.dependency == some .nmod && systemOwner.node.row.grammar.dependency == some .nmod &&
    socialist.node.row.grammar.dependency == some .nmod && modifier.node.row.grammar.dependency == some .compound &&
    (← outer.nominalHead.toOption).id == basis.id && (← national.nominalHead.toOption).id == system.id &&
    (← qualified.nominalHead.toOption).id == system.id)
  return true).getD false
#guard History.supportedEditions.all attribution6

-- The actual shared stage input is the same source for both policies.
-- Removing or borrowing that source cannot leave a valid independent plan.
private def stageScope6 (e : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs6).toOption
  let key := article6.key `primaryStageSystems
  if old6 e then return true
  let s ← (db.atEdition key e).toOption
  let hit ← (query s `primaryStageSystems.stagePolicies).toOption
  let plan ← (interpret hit).toOption
  let input := `primaryStageSystems.primaryStage
  guard (plan.inputs == [input] && states6.all fun status =>
    plan.evaluate (fun name => if name == input then status else .undetermined) == status)
  for mode in [0,1] do
    let rows := s.record.tree.rows
    let [(r,i)] := rows.zipIdx.filter (fun (r,_) => r.input == some input) | none
    let change := {r with input := if mode == 0 then none else some `primaryStageSystems.nonexistent}
    let altered := rows.take i ++ [change] ++ rows.drop (i+1)
    let tree ← certify altered
    guard (tree.index.text == s.record.tree.index.text && !validate s s.record.site altered)
    let alternate (id : ProvisionId) (edition : Edition) : Except Failure (CnLaw.Syntax.Static.Record Label Bindings) :=
      if id == key && edition == e then .ok ⟨s.record.site,tree⟩ else db.record id edition
    let modified : Registry Edition := {db with record := alternate}
    let chosen ← (modified.atEdition key e).toOption
    let alteredHit ← (query chosen `primaryStageSystems.stagePolicies).toOption
    guard ((interpret alteredHit).toOption.isNone)
  return true).getD false
#guard History.supportedEditions.all stageScope6

private def apposition6 (e : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs6).toOption
  let key := article6.key `publicOwnershipFoundation
  let s ← (db.atEdition key e).toOption
  let owner := (← (query s `publicOwnershipFoundation.publicOwnership).toOption).cursor
  let phrase := (← (query s `publicOwnershipFoundation.ownershipForms).toOption).cursor
  let a ← owner.apposition.toOption
  let [_,marker,appositive] ← phrase.children | none
  let [reading,group] ← appositive.children | none
  let members ← group.coordination
  let [first,second] := members.members | none
  let allHead ← first.nominalHead.toOption
  let workersHead ← second.nominalHead.toOption
  guard (a.reading == .specifies && a.head.id == owner.id && a.supplement.id == appositive.id &&
    a.governor.id == phrase.id && owner.id < a.supplement.node.start &&
    a.host.node.start ≤ owner.id && owner.id ≤ a.host.id && marker.spelling == "，" &&
    allHead.identity == some (id6 "ownershipByAllPeople") && workersHead.identity == some (id6 "collectiveOwnershipByWorkers") &&
    (← first.nominalOwner.toOption) == some (id6 "allPeopleOwner") && (← second.nominalOwner.toOption) == some (id6 "collectiveOwner") &&
    allHead.apposition.toOption.isNone && workersHead.apposition.toOption.isNone)
  for mode in List.range 3 do
    let rows := s.record.tree.rows.zipIdx.map fun (r,i) =>
      if mode == 0 && i == appositive.id then {r with grammar.dependency := some .nmod}
      else if mode == 1 && i == reading.id then {r with value := none}
      else if mode == 2 && i == reading.id then {r with grammar.dependency := some .obj}
      else r
    let tree ← certify rows
    guard (tree.index.text == s.record.tree.index.text && !validate s s.record.site rows)
    let alternate (id : ProvisionId) (edition : Edition) : Except Failure (CnLaw.Syntax.Static.Record Label Bindings) :=
      if id == key && edition == e then .ok ⟨s.record.site,tree⟩ else db.record id edition
    let modified : Registry Edition := {db with record := alternate}
    let chosen ← (modified.atEdition key e).toOption
    let changed ← (query chosen `publicOwnershipFoundation.publicOwnership).toOption
    guard (changed.cursor.apposition.toOption.isNone)
  return true).getD false
#guard History.supportedEditions.all apposition6

private def attributionMutations6 (e : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs6).toOption
  let key := article6.key `publicOwnershipFoundation
  let s ← (db.atEdition key e).toOption
  let field (name : Lean.Name) := (query s (`publicOwnershipFoundation ++ name)).toOption.map (·.cursor)
  let domain ← field `economicDomainCharacter
  let modifier ← field `economicDomain
  let subject ← field `economicSystem
  let outer ← field `basisOf
  let [qualifier,_] ← outer.children | none
  for mode in List.range 4 do
    let rows := s.record.tree.rows.zipIdx.map fun (r,i) =>
      if mode == 0 && i == modifier.id then {r with grammar.dependency := none}
      else if mode == 1 && i == subject.id then {r with grammar.dependency := some .obj}
      else if mode == 2 && i == modifier.id then {r with value := none}
      else if mode == 3 && i == qualifier.id then {r with grammar.dependency := some .obj}
      else r
    let tree ← certify rows
    guard (tree.index.text == s.record.tree.index.text && !validate s s.record.site rows)
    let alternate (id : ProvisionId) (edition : Edition) : Except Failure (CnLaw.Syntax.Static.Record Label Bindings) :=
      if id == key && edition == e then .ok ⟨s.record.site,tree⟩ else db.record id edition
    let modified : Registry Edition := {db with record := alternate}
    let chosen ← (modified.atEdition key e).toOption
    let changed ← (query chosen (if mode == 3 then `publicOwnershipFoundation.basisOf else `publicOwnershipFoundation.economicDomainCharacter)).toOption
    guard (changed.cursor.attribution.toOption.isNone)
  return domain.attribution.toOption.isSome).getD false
#guard History.supportedEditions.all attributionMutations6

end CnLaw.ConstitutionArticle6Checks
CNLAW-END-TESTS -/
