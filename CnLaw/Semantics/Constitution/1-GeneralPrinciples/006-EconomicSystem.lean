import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»

/-!
# 宪法总纲：社会主义经济制度、所有制与分配

把经济制度的基础、公有制列举、原则以及初级阶段的两项制度分开。
1999 年合并旧第二款、调整一处标点并新增第二款；法源版次、款号和
适用的社会主义初级阶段不是同一条件。本文不据所有制类型认定具体财产权。
-/

namespace CnLaw.Semantics.Constitution.EconomicSystem

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.EthnicRelations

formalized_article article6
  retained_from .enacted1982
  where
  | S publicOwnershipFoundation source 6 "1"
    -- AI 层级原文：句子｜中华人民共和国的社会主义经济制度的基础是生产资料的社会主义公有制，即全民所有制和劳动群众集体所有制。
    | NOUN model basisOf := PropertyAttribution.mk  -- AI 层级原文：名词短语｜中华人民共和国的社会主义经济制度的基础
      | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜中华人民共和国的社会主义经济制度的
        | NOUN model nationalSystem := PropertyAttribution.mk  -- AI 层级原文：名词短语｜中华人民共和国的社会主义经济制度
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜中华人民共和国的
            | PROPN "中华人民共和国" => use_term stateNature.prcTerm as state =>
                { explanation := "复用第一条国家主体；这里限定经济制度的归属。" }
            | PART "的", { explanation := "国家限定整个经济制度。" }
          | NOUN export_term economicSystemTerm model economicSystemCharacter := PropertyAttribution.mk
            -- AI 层级原文：名词短语｜社会主义经济制度
            , { description := "被说明其基础的是整个社会主义经济制度，不等同于某一个所有制形式。" }
            | NOUN "社会主义" .nmod =>
                use_term stateNature.socialismTerm as systemDescription =>
                  { explanation := "这里限定经济制度，不把它代替本句具体的经济制度概念。" }
            | NOUN model economicDomainCharacter := PropertyAttribution.mk  -- AI 层级原文：名词短语｜经济制度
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
      , { description := "生产资料限定公有制的宾域；公有制构成经济制度的基础，不等同于全部制度。"
          formalization := fun node =>
            model foundation :
              (ObjectRelation Bool (ObjectId ⊕ ObjectId) (ObjectId × ObjectId)) :=
              ⟨fun isSystem => if isSystem then .inl publicOwnershipFoundation.economicSystem
                else .inr publicOwnershipFoundation.publicOwnership,
                (publicOwnershipFoundation.basisRelation, publicOwnershipFoundation.productionMeans)⟩ => node }
    | PUNCT "。"

  | S publicOwnershipPrinciples source 6 "2" retained_from .enacted1982 through .amended1993
    -- AI 层级原文：句子｜社会主义公有制消灭人剥削人的制度，实行各尽所能，按劳分配的原则。
      source 6 "1" retained_from .amended1999
      ({ conclusion := "同一公有制说明消灭人剥削人的制度，并实行各尽所能、按劳分配的原则。",
         scopeNote := "不把制度层面的表述作为个案事实；本句没有具体分配率。",
         value := some ((retainedIdeology, owner), (abolish, exploitation, exploitationRoles),
           (implement, principle, contributionRule, distributionRule)) })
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
    | VERB model stagePolicies := primaryStageSystems.policies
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
                        model diverseOwnership : (List ObjectId → Bool) := (fun kinds => kinds.eraseDups.length > 1) =>
                          { explanation := "输入须已按所有制类别归组。本处仅对该类标识去重计数，不判定类别归属。" }
                    | NOUN "所有制" .nmod =>
                        model ownershipDiversity : ObjectId := ⟨"cn.constitution.art6.ownershipDiversity"⟩ =>
                          { explanation := "多种所有制限定经济类别；与多种分配方式是两个问题。" }
                    | NOUN "经济" =>
                        model multipleOwnership : ObjectId := ⟨"cn.constitution.art6.multipleOwnershipEconomies"⟩ =>
                          { explanation := "不同所有制经济共同发展；原文不列尽类别或固定市场份额。" }
                  | ADV "共同" .advmod =>
                      model together : AdjunctDistribution := .collective =>
                        { explanation := "共同发展联系不同所有制经济，不要求同速。" }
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
                  | S .csubj use_term publicOwnershipPrinciples.workBasedDistributionTerm model workBasedDistribution : ObjectId := primaryStageSystems.primaryWorkDistribution  -- AI 层级原文：动词短语｜按劳分配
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
                        model diverseMethods := primaryStageSystems.diverseOwnership =>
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
import CnLaw.Kernel.Syntax.Query.SourceQueries.Cases
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«006-EconomicSystem»
import CnLaw.Kernel.Syntax.Tree.SharedAdjunct

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Semantics.Constitution CnLaw.Objects
open CnLaw.Semantics.Constitution.EconomicSystem

private def editions : List Edition :=
  [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018]

-- Independent role and order oracle for the public readers across all six printings.
#guard editions.all fun edition =>
  ((publicOwnershipPrinciples.retainedSyntax edition).join).any fun tree =>
    let expected : List (PhraseKind × List Lean.Name) :=
      [(.nominal, [`retainedIdeology, `owner]),
       (.predicate, [`abolish]),
       (.sentence, [`exploiterKind, `exploitationAct, `exploitedKind]),
       (.nominal, [`exploitation]),
       (.predicate, [`implement, `eachContributor, `contribution]),
       (.nominal, [`ability]),
       (.modifier, [`distributionLabour]),
       (.predicate, [`distribution]),
       (.nominal, [`principle])]
    tree.layout.requiredAnchors == expected.flatMap fun (role, keys) =>
      keys.map fun key => ⟨key, role⟩

private def rows := article6.reviewProjection.get.sentences

#guard rows.length == 15
#guard (publicOwnershipPrinciples.modelAt .enacted1982).any fun model =>
  model.reading.source.provision.paragraph == "2" &&
  (model.reading.source.quotation.splitOn "各尽所能，").length == 2
#guard (publicOwnershipPrinciples.modelAt .amended1999).any fun model =>
  model.reading.source.provision.paragraph == "1" &&
  (model.reading.source.quotation.splitOn "各尽所能、").length == 2
#guard editions.all (fun edition => (publicOwnershipPrinciples.modelAt edition).any fun m =>
  let old := edition == .enacted1982 || edition == .amended1988 || edition == .amended1993
  m.reading.source.provision.paragraph == (if old then "2" else "1") &&
    (m.reading.source.quotation.splitOn (if old then "各尽所能，" else "各尽所能、")).length == 2)

-- Retain the identity of the sentence without accepting the other printing.
#guard (rows.filter (·.legacyDeclarationKey == `publicOwnershipPrinciples)).length == 6
#guard editions.all fun requested => editions.all fun supplied =>
  ((publicOwnershipPrinciples.retainedSyntax supplied).join).any fun tree =>
    let before := fun e => [Edition.enacted1982, .amended1988, .amended1993].contains e
    (publicOwnershipPrinciples.retainedSource.evaluate requested tree).isSome ==
      (before requested == before supplied)

private def sentenceIndex : CnLaw.LawSource.PrintedSentenceIndex :=
  ⟨"cn_01_001", [(.ordinary 6, rows.filterMap fun row =>
    if row.legacyDeclarationKey == `publicOwnershipPrinciples then
      some (row.source.quotation, [([row.source.provision.edition], row.source.provision.paragraph)])
    else none)]⟩

private def archiveSupport (archive : CnLaw.LawSource.PrintedSentenceIndex) :=
  RetainedSource.fromPrintedTree CnLaw.Semantics.Constitution.articlePreparedWindows archive (.ordinary 6)
    publicOwnershipPrinciples.retainedSyntax "核验同句移位" "" (fun _ _ => some ())
#guard ((archiveSupport sentenceIndex).readingAt .amended1999).isSome
#guard ((archiveSupport { sentenceIndex with rows := [] }).readingAt .amended1999).isNone
#guard ((archiveSupport { sentenceIndex with rows := sentenceIndex.rows ++ sentenceIndex.rows }
  ).readingAt .amended1999).isNone

-- 单一条目内同版有两个款位时，不能按出现顺序挑选一个。
#guard (publicOwnershipPrinciples.readingAt .amended1999).any fun reading =>
  let located := fun (ps : List String) =>
    archiveSupport ⟨"cn_01_001", [(6, [(reading.source.quotation,
      ps.map fun p => (["1999-03-15"], p))])]⟩
  ((located ["1"]).readingAt .amended1999).isSome &&
    ((located ["1", "2"]).readingAt .amended1999).isNone &&
    ((located ["2", "1"]).readingAt .amended1999).isNone &&
    ((located [""]).readingAt .amended1999).isNone

#guard (publicOwnershipPrinciples.modelAt .enacted1982).map (·.expected) ==
  (publicOwnershipPrinciples.modelAt .amended2018).map (·.expected)

#guard editions.all fun edition =>
  (publicOwnershipPrinciples.modelAt edition).any fun model =>
    let ((ideology, owner), (abolish, system, exploitationFrame),
         (implement, principle, contributionFrame, distributionFrame)) := model.expected
    ideology == GeneralPrinciple.stateNature.ideology &&
    owner == publicOwnershipFoundation.publicOwnership &&
    abolish == publicOwnershipPrinciples.abolish && system == publicOwnershipPrinciples.exploitation &&
    (exploitationFrame.subjectBinding?).any (fun subject =>
      subject.value.isNone && subject.referent == some publicOwnershipPrinciples.exploiterKind &&
      subject.referent == some (.category CnLaw.Objects.RelationClaims.identitySystem CnLaw.Objects.RelationClaims.Category.person)) &&
    (exploitationFrame.singleBindingAt? .obj).any (fun object =>
      object.value.isNone && object.referent == some publicOwnershipPrinciples.exploitedKind &&
      object.referent == some (.category CnLaw.Objects.RelationClaims.identitySystem CnLaw.Objects.RelationClaims.Category.person)) &&
    exploitationFrame.predicate == some publicOwnershipPrinciples.exploitationAct &&
    implement == publicOwnershipPrinciples.implement && principle == publicOwnershipPrinciples.principle &&
    contributionFrame.quantifierAt? .advmod == some .universal &&
    (contributionFrame.singleBindingAt? .advmod).any (fun scope => scope.value.isNone && scope.referent.isNone) &&
    contributionFrame.predicate == some publicOwnershipPrinciples.contribution &&
    contributionFrame.membersAt? .obj == some [publicOwnershipPrinciples.ability] &&
    distributionFrame.membersAt? .advmod == some [publicOwnershipPrinciples.distributionLabour] &&
    publicOwnershipPrinciples.ability != publicOwnershipPrinciples.distributionLabour &&
    distributionFrame.predicate == some publicOwnershipPrinciples.distribution

#guard (rows.filter (·.source.quotation.startsWith "社会主义公有制消灭")).all fun row =>
  row.tree.subtrees.any fun node =>
    (PhraseStructure.Tree.terminals node).map (·.2) == ["人","剥削","人"] &&
    node.children.length == 3 &&
    node.children.map (·.value.cat.dependency) == [some .nsubj, none, some .obj]

-- Both relative clauses attach to their actual nominal heads in every
-- edition. Neither role is encoded as an author-supplied model value.
#guard editions.all fun edition =>
  ((publicOwnershipPrinciples.retainedSyntax edition).join).any fun tree =>
    let modifiers := tree.positionedSubtrees.filterMap fun (path, node) =>
      if node.value.cat.dependency == some .acl then
        (tree.relativeHeadAt? path).bind fun head =>
          (tree.subtreeAt head).map fun part => String.join ((PhraseStructure.Tree.terminals part).map (·.2.text))
      else none
    modifiers == ["制度", "原则"]

private def stageRows := rows.filter (fun row =>
  row.source.quotation.startsWith "国家在社会主义初级阶段")
#guard stageRows.map (·.source.provision.edition) == ["1999-03-15","2004-03-14","2018-03-11"]
#guard stageRows.all fun row =>
  row.sharedAdjunctAttachments.length == 2 &&
  row.sharedAdjunctAttachments.all (·.distribution == .distributive)
#guard primaryStageSystems.basicEconomicSystem !=
  primaryStageSystems.distributionSystem
#guard publicOwnershipFoundation.ownershipByAll !=
  publicOwnershipFoundation.collectiveOwnership

#guard publicOwnershipFoundation.modality == .definition
#guard publicOwnershipFoundation.nationalSystem.subject.subject.subject ==
    publicOwnershipFoundation.economicSystem &&
  publicOwnershipFoundation.nationalSystem.property == GeneralPrinciple.stateNature.subject &&
  publicOwnershipFoundation.basisOf.subject == publicOwnershipFoundation.basisRelation &&
  publicOwnershipFoundation.basisOf.property == publicOwnershipFoundation.nationalSystem &&
  publicOwnershipFoundation.ownershipForms.head == publicOwnershipFoundation.publicOwnership &&
  (publicOwnershipFoundation.ownershipForms.modifierAt? .nmod).isNone &&
  publicOwnershipFoundation.ownershipForms.qualifiers.contains publicOwnershipFoundation.productionMeans
#guard primaryStageSystems.together == .collective
#guard stageRows.all fun row => row.tree.subtrees.any fun node =>
  node.value.cat.dependency == some .advmod &&
  (PhraseStructure.Tree.terminals node).map (·.2) == ["按", "劳"]
-- The two "为主体" clauses select their own subject and nominal predicate
-- by the actual roles, not a function model on the copula.
#guard stageRows.all fun row =>
  let frames := row.tree.subtrees.filter fun node =>
    node.value.cat.linguistic == some .S &&
    node.children.any (fun child => child.value.cat.dependency == some .cop)
  frames.map (fun node => node.children.map (·.value.cat.dependency)) ==
    [[some .nsubj, some .cop, none], [some .csubj, some .cop, none]]
#guard [primaryStageSystems.diverseOwnership, primaryStageSystems.diverseMethods].all fun diverse =>
  !diverse [] && !diverse [⟨"a"⟩, ⟨"a"⟩] && diverse [⟨"a"⟩, ⟨"b"⟩]
private def queryPolicies (scope : FactStatus) (facts : ObjectId → FactStatus) :=
  primaryStageSystems.syntax.queryRule primaryStageSystems.model
    (clause_field primaryStageSystems.model.Shape.stagePolicies) scope facts

#guard (queryPolicies .undetermined (fun (_ : ObjectId) => .established)).toOption.any
  (·.status == .undetermined)
#guard publicOwnershipFoundation.foundation.participants true == .inl publicOwnershipFoundation.economicSystem
#guard publicOwnershipFoundation.foundation.participants false == .inr publicOwnershipFoundation.publicOwnership
#guard publicOwnershipFoundation.foundation.property ==
  (publicOwnershipFoundation.basisRelation, publicOwnershipFoundation.productionMeans)
private def ownershipRows :=
  rows.filter (·.legacyDeclarationKey == `publicOwnershipFoundation)
#guard ownershipRows.length == 6 && ownershipRows.all fun row =>
    row.tree.children.any fun node =>
      (String.join (Tree.tokens node)).startsWith "生产资料的社会主义公有制" &&
        node.children.any (fun child => child.value.cat.dependency == some .appos &&
          String.join (Tree.tokens child) == "即全民所有制和劳动群众集体所有制")
#guard editions.all fun edition =>
  (publicOwnershipFoundation.ownershipForms.queryAt edition).any fun query =>
    (query.evaluate AppositionCase.selected).toOption.any fun results =>
      results.map (fun result => (result.reading, result.apposition.governor.value, result.apposition.supplement.head)) ==
        [(some .specifies, publicOwnershipFoundation.publicOwnership, publicOwnershipFoundation.ownershipByAll),
         (some .specifies, publicOwnershipFoundation.publicOwnership, publicOwnershipFoundation.collectiveOwnership)]
#guard !(publicOwnershipFoundation.ownershipForms.qualifiers.contains publicOwnershipFoundation.allPeopleOwner)
#guard !(publicOwnershipFoundation.ownershipForms.qualifiers.contains publicOwnershipFoundation.collectiveOwner)
#guard
  let query := publicOwnershipFoundation.ownershipForms.query
  let changed : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := query.tree.fold fun label children =>
    let node : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := RoseTree.node label children
    if label.cat.dependency == some .appos then node.withDependency .nmod else node
  changed.components.map (·.text) == query.tree.components.map (·.text) &&
    ({query with originCertificate := none, tree := changed}.evaluate AppositionCase.selected).toOption.isNone &&
    (match changed.nominalFramesFor? ``publicOwnershipFoundation.ownershipForms with
     | some [fresh] => ({query with originCertificate := none, tree := changed, value := fresh}.evaluate AppositionCase.selected).toOption.all
        (fun (results : List InterpretedApposition) => results.isEmpty)
     | _ => true)
#guard ["生产资料", "社会主义公有制", "全民所有制", "劳动群众集体所有制", "社会主义经济制度"].all
  (fun term => (publicOwnershipFoundation.termEntries.get.filter (·.declaresTerm)).any (·.spelling == term))
#guard primaryStageSystems.termEntries.get.any fun e =>
  e.declaresTerm && e.spelling == "社会主义初级阶段" &&
    e.source.provision.edition == "1999-03-15" &&
    e.recordedWindows.map (·.1) == ["1999-03-15","2004-03-14","2018-03-11"]
#guard (publicOwnershipPrinciples.termOccurrencesAt .enacted1982).any
  (fun e => e.declaresTerm && e.spelling == "按劳分配" && e.source.provision.paragraph == "2")
#guard (publicOwnershipPrinciples.termOccurrencesAt .amended2018).any
  (fun e => e.declaresTerm && e.spelling == "按劳分配" && e.source.provision.paragraph == "1")
#guard primaryStageSystems.workBasedDistribution == publicOwnershipPrinciples.distribution
#guard (queryPolicies .established (fun stage =>
  if stage == primaryStageSystems.primaryStage then .established else .undetermined)).toOption.any fun answer =>
    answer.status == .established &&
    (answer.candidate.expected.mapM fun (frame : SourcePredicateFrame) => do
      let subject ← frame.subjectBinding?.bind (·.value)
      let action ← frame.predicate
      let arg ← frame.argumentAt? .obj
      let [member] := arg.nominalStructure | none
      let target ← member.headBinding
      let object ← target.value
      let [edge] := member.attachments.filter (·.role == .acl) | none
      let group ← primaryStageSystems.syntax.nominalPredicateGroup? target edge.role edge.attachment
      return (subject, object, action, group.predicates.map fun inner =>
        (inner.subjectBinding?.bind (·.value), inner.predicate))) ==
    some [(primaryStageSystems.state, primaryStageSystems.basicEconomicSystem,
      primaryStageSystems.retainEconomicSystem,
       [(some primaryStageSystems.publicComponent, some primaryStageSystems.publicOwnershipPriority),
        (some primaryStageSystems.multipleOwnership, some primaryStageSystems.jointDevelopment)]),
     (primaryStageSystems.state, primaryStageSystems.distributionSystem,
      primaryStageSystems.retainDistributionSystem,
       [(some primaryStageSystems.workBasedDistribution, some primaryStageSystems.workDistributionPriority),
        (some primaryStageSystems.multipleMethods, some primaryStageSystems.coexistence)])]
#guard (queryPolicies .established (fun (_ : ObjectId) => .undetermined)).toOption.any (·.status == .undetermined)
#guard (queryPolicies .established (fun (_ : ObjectId) => .negated)).toOption.any (·.status == .negated)
#guard (queryPolicies .negated (fun (_ : ObjectId) => .established)).toOption.any (·.status == .negated)

-- With the same source, rule, and case evidence, losing the operand on the
-- modifier must fail the query instead of making both policies unconditional.
#guard
  let stripped : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := primaryStageSystems.syntax.fold fun label children =>
    let remove := fun (cat : ClauseCategory CnLaw.LegalModel.ReviewTypeBinding) =>
      { cat with payloads := cat.payloads.map fun binding =>
        if (Option.any (fun declaration => cat.ownsConditionDeclaration declaration) binding.declaration) then { binding with identity := none } else binding }
    match label with
    | .terminal cat token => RoseTree.node (.terminal (remove cat) token) children
    | .phrase cat kind => RoseTree.node (.phrase (remove cat) kind) children
    | .trace name cat => RoseTree.node (.trace name (remove cat)) children
    | .bind name cat => RoseTree.node (.bind name (remove cat)) children
  match stripped.queryRule primaryStageSystems.model
      (clause_field primaryStageSystems.model.Shape.stagePolicies)
      .established (fun (_ : ObjectId) => FactStatus.established) with
  | .error (.unresolvedInput _) => true
  | _ => false

#guard publicOwnershipFoundation.economicSystemCharacter.subject.subject ==
    publicOwnershipFoundation.economicSystem &&
  publicOwnershipFoundation.economicSystemCharacter.subject.property == publicOwnershipFoundation.economicDomain &&
  publicOwnershipFoundation.economicSystemCharacter.property == publicOwnershipFoundation.systemDescription
#guard publicOwnershipFoundation.productionPurpose.head == publicOwnershipFoundation.productionMeans
#guard (publicOwnershipFoundation.productionPurpose.modifierAt? .compound).map (·.value) == some publicOwnershipFoundation.productiveUse

private def ownershipBeneficiaryCase (form : ObjectId) : Option (ObjectId × Option (ObjectId × ObjectId)) := do
  let some results := (publicOwnershipFoundation.ownershipForms.query.evaluate AppositionCase.selected).toOption | none
  let [entry] := results.filter (fun entry => entry.reading == some .specifies && entry.apposition.supplement.head == form) | none
  let frame := entry.apposition.supplement
  let owner ← frame.modifierAt? .nmod
  let group := frame.qualifications.filter (fun edge => edge.governed.source == owner.source && edge.role == .nmod)
  match group with
  | [] => some (owner.value, none)
  | [edge] => do
    let [qualification] := frame.qualifications.filter (fun qualifier => qualifier.governed.source == edge.modifier.source && qualifier.role == .amod) | none
    return (owner.value, some (edge.modifier.value, qualification.modifier.value))
  | _ => none
#guard ownershipBeneficiaryCase publicOwnershipFoundation.ownershipByAll ==
  some (publicOwnershipFoundation.allPeopleOwner, none)
#guard ownershipBeneficiaryCase publicOwnershipFoundation.collectiveOwnership ==
  some (publicOwnershipFoundation.collectiveOwner,
    some (publicOwnershipFoundation.workersAsGroup, publicOwnershipFoundation.workerQualifier))
#guard ownershipBeneficiaryCase ⟨"unlisted-ownership"⟩ == none

#guard editions.all fun edition =>
  ((publicOwnershipPrinciples.retainedSyntax edition).join).any fun tree =>
    (publicOwnershipPrinciples.distributionLabourAtNode tree).join ==
      some publicOwnershipPrinciples.distributionLabour &&
    (publicOwnershipPrinciples.retainedIdeologyAtNode tree).join ==
      some publicOwnershipPrinciples.retainedIdeology
#guard primaryStageSystems.stagePolicies.effect.all fun frame =>
  (frame.argumentAt? .obj).any (fun arg => !arg.nominalStructure.isEmpty)

-- The selected stage remains the same shared actual condition; its own
-- nominal qualifications are not the policy object or its relative content.
#guard (primaryStageSystems.syntax.conditionObjectAt? `primaryStage).any fun (path, object) =>
  object == primaryStageSystems.primaryStage &&
  (primaryStageSystems.syntax.fieldOccurrence? ``primaryStageSystems.primaryStage).any
    (fun (fieldPath, _) => fieldPath == path) &&
  primaryStageSystems.syntax.qualifiedNominalAt `primaryStage ==
    some (primaryStageSystems.primaryStage,
      [primaryStageSystems.stageQualifier,primaryStageSystems.primaryStageQualifier])

private def stageSystemCharacter6 (system : ObjectId) : Option (ObjectId × List ObjectId) := do
  let [selected] := primaryStageSystems.stagePolicies.effect.filter (fun (frame : SourcePredicateFrame) =>
    frame.membersAt? .obj == some [system]) | none
  let arg ← selected.argumentAt? .obj
  let [member] := arg.nominalStructure | none
  let target ← member.headBinding
  let nominal ← member.lexicalFrame?
  let [domain] := nominal.directQualifications.filter (·.role == .nmod) | none
  let [edge] := member.attachments.filter (·.role == .acl) | none
  let content ← primaryStageSystems.syntax.nominalPredicateGroup? target edge.role edge.attachment
  let localQualifiers := (nominal.directQualifications.filter (·.role == .amod)).map (·.modifier.value)
  let inner := content.predicates.flatMap fun pred =>
    pred.arguments.flatMap fun arg =>
      arg.nominalFrames.flatMap fun qualifier =>
        (qualifier.directQualifications.filter (fun detail => detail.role == .nmod &&
          detail.modifier.value != domain.modifier.value)).map (·.modifier.value)
  -- For a clausal subject, the actual predication provides the labour basis,
  -- not the nominal scope of the neighboring distribution methods.
  let clausal := content.predicates.flatMap fun pred =>
    pred.arguments.flatMap fun arg =>
      if arg.role == .csubj then
        ((primaryStageSystems.syntax.predicateExtentFrames? arg.source false).getD []).flatMap fun frame =>
          (frame.membersAt? .advmod).getD []
      else []
  return (domain.modifier.value,localQualifiers ++ inner ++ clausal)

#guard stageSystemCharacter6 primaryStageSystems.basicEconomicSystem ==
  some (publicOwnershipFoundation.economicDomain,
    [primaryStageSystems.basicCharacter, primaryStageSystems.ownershipDiversity])
#guard stageSystemCharacter6 primaryStageSystems.distributionSystem ==
  some (primaryStageSystems.distributionDomain, [publicOwnershipPrinciples.distributionLabour])
#guard stageSystemCharacter6 ⟨"unknown-system"⟩ == none

private abbrev PrinciplesTree := ClauseTree CnLaw.LegalModel.ReviewTypeBinding

private def changeRelation (attachment : Bool) (tree : PrinciplesTree) : PrinciplesTree :=
  tree.fold fun label (children : List PrinciplesTree) =>
    let unchanged : PrinciplesTree := RoseTree.node label children
    if attachment then
      if label.cat.dependency == some .acl &&
          unchanged.subtrees.any (fun n => n.value.cat.anchor.any (·.slot == `contribution)) then
        unchanged.withDependency .ccomp
      else unchanged
    else if label.cat.linguistic == some (.lex .ADP) && !children.isEmpty then
      unchanged.withDependency .obj
    else unchanged

private def reuse (change : PrinciplesTree → PrinciplesTree) (which : Edition) :=
  ArticleSentence.retainedCoverage `publicOwnershipPrinciples (CnLaw.Edition.QueryScope.from CnLaw.Semantics.Constitution.articlePreparedWindows editions)
    { publicOwnershipPrinciples.retainedSource with
      selectionAt := fun edition => (publicOwnershipPrinciples.retainedSource.selectionAt edition).map
        fun (tree, reading) => (if edition == which then tree.map change else tree, reading) }

#guard editions.all (reuse id)
#guard editions.all fun edition => !(reuse (changeRelation false) edition)
#guard editions.all fun edition => !(reuse (changeRelation true) edition)

-- Review prose is not part of the grammar or of any selected role.
private def extraExplanation (tree : PrinciplesTree) : PrinciplesTree :=
  tree.fold fun label (children : List PrinciplesTree) =>
    match label with
    | .terminal category token =>
      RoseTree.node (.terminal category { token with explanation := token.explanation ++ "（复核）" }) children
    | _ => RoseTree.node label children

#guard editions.all fun edition =>
  reuse extraExplanation edition &&
  ((publicOwnershipPrinciples.retainedSyntax edition).join.any fun tree =>
    let changed := extraExplanation tree
    tree.components.map (·.explanation) != changed.components.map (·.explanation) &&
      tree.grammar == changed.grammar &&
      publicOwnershipPrinciples.retainedSource.evaluate edition changed ==
        publicOwnershipPrinciples.retainedSource.evaluate edition tree)
-- A reused sentence cannot acquire a source in a gap or from two active addresses.
#guard (RetainedSource.addressInWindows
  [([Edition.amended1993], "2"), ([.amended2004], "1")] .amended1999).isNone
#guard (RetainedSource.addressInWindows
  [([Edition.amended1999], "2"), ([.amended1999], "1")] .amended1999).isNone
CNLAW-END-TESTS -/
