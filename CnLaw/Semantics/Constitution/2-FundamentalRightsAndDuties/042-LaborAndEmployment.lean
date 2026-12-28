import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«016-StateEnterprise»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»

/-!
# 宪法第二章：劳动、就业和劳动保障

劳动的权利与义务分别记载。「在发展生产的基础上」限定提高劳动报酬
和福利待遇，不限定前列就业条件、劳动保护和工作条件。第三款的企业
字样在 1993 年更新；提倡义务劳动不等于本句设处罚规则。第四款训练
针对就业前的公民，并受必要性限定。
-/
namespace CnLaw.Semantics.Constitution.LaborAndEmployment

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.PrivateProperty (protectListedOwnership)
open CnLaw.Semantics.Constitution.StateEnterprise
open CnLaw.Semantics.Constitution.EthnicRelations

formalized_article article42
  retained_from .enacted1982
  where
  | S laborRights source 42 "1" model rightAndDuty  -- AI 层级原文：句子｜中华人民共和国公民有劳动的权利和义务。
    | NOUN .nsubj condition workerCitizen  -- AI 层级原文：名词短语｜中华人民共和国公民
      | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as country =>
          { explanation := "本句所指国籍。" }
      | NOUN "公民" =>
          use_term protectListedOwnership.citizenTerm =>
            model workerCitizen := protectListedOwnership.citizen =>
              { explanation := "复用公民身份；不把劳动资格等同于国籍。" }
    | VERB  -- AI 层级原文：动词短语｜有劳动的权利和义务
      | VERB "有" =>
          model ascription : NormativeAscription := .ascribes =>
            { explanation := "同一劳动概念分别承载权利和义务。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜劳动的权利和义务
        | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜劳动的
          | VERB "劳动" export_term laborTerm =>
              model labor : ObjectId := ⟨"cn.constitution.art42.labor"⟩ =>
                { explanation := "本条针对公民劳动，与劳动者身份、就业阶段分别核对。" }
          | PART "的", { explanation := "劳动同时限定权利与义务。", value := .term laborRights.labor }
          , { description := "", adjunctDistribution := .distributive }
        | NOUN  -- AI 层级原文：名词短语｜权利和义务
          | NOUN "权利" => model laborRight : NKind := .right => { explanation := "确认公民有劳动的权利。" }
          | CCONJ "和", { explanation := "两项并存。", value := .term laborRights.ascription }
          | NOUN "义务" .conj =>
              model laborDuty : NKind := .duty =>
                { explanation := "确认原则性义务，不得从本句推出强制方法或处罚。" }
    | PUNCT "。"
  | S employmentMeasures source 42 "2"
    -- AI 层级原文：句子｜国家通过各种途径，创造劳动就业条件，加强劳动保护，改善劳动条件，并在发展生产的基础上，提高劳动报酬和福利待遇。
    | NOUN .nsubj condition  -- AI 层级原文：名词短语｜国家
      | NOUN "国家" => use_term protectionAndRelations.stateActorTerm as stateActor =>
          { explanation := "国家是本句的规范主体，不由此指定具体实施机关。" }
    | VERB  -- 两组并列谓语共享本句显式主语。
      | VERB model unconditionalMeasures := NKind.duty  -- AI 层级原文：动词短语｜通过各种途径，创造劳动就业条件，加强劳动保护，改善劳动条件
        | ADP .adjunction .obl
          -- AI 层级原文：介词短语·修饰｜通过各种途径
          , { description := "通过各种途径直接统领以下三项措施；不指定唯一途径，也不预断措施已实施。"
              adjunctDistribution := .distributive }
          | ADP "通过", { explanation := "引出采用的途径。", value := .term employmentMeasures.channels }
          | NOUN .obl  -- AI 层级原文：名词短语｜各种途径
            | DET "各种" .det =>
                model openChannelScope : CnLaw.LegalModel.ScopeQuantifier := .universal =>
                  { explanation := "途径为开放范围，不列举或限定单一方式。" }
            | NOUN "途径" =>
                model channels : ObjectId := ⟨"cn.constitution.art42.channels"⟩ =>
                  { explanation := "核对具体措施采用的途径，不能用来判定义务是否存在。" }
        | PUNCT "，" .punct
        | VERB  -- AI 层级原文：动词短语｜创造劳动就业条件，加强劳动保护，改善劳动条件
          | VERB  -- AI 层级原文：动词短语｜创造劳动就业条件
            | VERB "创造" =>
                model create : ObjectId := ⟨"cn.constitution.art42.create"⟩ =>
                  { explanation := "国家创造就业条件，不预先判定某人已获工作。" }
            | NOUN .obj  -- AI 层级原文：名词短语｜劳动就业条件
              | NOUN "劳动" .nmod => use_term laborRights.laborTerm => { explanation := "复用本条劳动概念。" }
              | NOUN "就业" .nmod export_term employmentTerm =>
                  model employment : ObjectId := ⟨"cn.constitution.art42.employment"⟩ =>
                    { explanation := "与就业相关的制度环境，不同于单笔雇佣。" }
              | NOUN "条件" =>
                  model employmentConditions : ObjectId := ⟨"cn.constitution.art42.employmentConditions"⟩ =>
                    { explanation := "就业条件作为国家措施的对象。" }
          | PUNCT "，"
          | VERB .conj  -- AI 层级原文：动词短语｜加强劳动保护
            | VERB "加强" =>
                model strengthen : ObjectId := ⟨"cn.constitution.art42.strengthen"⟩ =>
                  { explanation := "加强劳动保护是单独提出的措施。" }
            | NOUN .obj  -- AI 层级原文：名词短语｜劳动保护
              | NOUN "劳动" .nmod =>
                  use_term laborRights.laborTerm as protectedLabor =>
                    { explanation := "与本条第一款劳动相连。" }
              | NOUN "保护" =>
                  model laborProtection : ObjectId := ⟨"cn.constitution.art42.laborProtection"⟩ =>
                    { explanation := "劳动保护，不等同于改善所有工作条件。" }
          | PUNCT "，"
          | VERB .conj  -- AI 层级原文：动词短语｜改善劳动条件
            | VERB "改善" =>
                model improve : ObjectId := ⟨"cn.constitution.art42.improve"⟩ =>
                  { explanation := "劳动条件改善独立于前两项。" }
            | NOUN .obj  -- AI 层级原文：名词短语｜劳动条件
              | NOUN "劳动" .nmod =>
                  use_term laborRights.laborTerm as conditionsLabor =>
                    { explanation := "与第一款劳动同义。" }
              | NOUN "条件" =>
                  model workingConditions : ObjectId := ⟨"cn.constitution.art42.workingConditions"⟩ =>
                    { explanation := "这里是从事劳动的工作条件。" }
        , { description := "三项措施共享同一职责主体和开放途径，但分别观察履行。" }
      | PUNCT "，"
      | VERB .conj model qualifiedImprovement := NKind.duty  -- AI 层级原文：动词短语｜并在发展生产的基础上，提高劳动报酬和福利待遇
        | CCONJ "并" .cc, { explanation := "另列有前提的提高待遇措施。" }
        | ADP .adjunction .advmod condition productionBasis  -- AI 层级原文：介词短语·修饰｜在发展生产的基础上
          | ADP "在", { explanation := "提高待遇的前提。", value := .term employmentMeasures.productionBasis }
          | NOUN .obl  -- AI 层级原文：名词短语｜发展生产的基础
            | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜发展生产的
              | VERB "发展" =>
                  model developProduction : ObjectId := ⟨"cn.constitution.art42.developProduction"⟩ =>
                    { explanation := "生产发展属于提高待遇的基础。" }
              | NOUN "生产" .obj =>
                  model production : ObjectId := ⟨"cn.constitution.art42.production"⟩ =>
                    { explanation := "社会生产；不能把另一阶段或无关产业的记录直接作为本项证据。" }
              | PART "的", { explanation := "以发展生产为基础。", value := .term employmentMeasures.developProduction }
            | NOUN "基础" =>
                model productionBasis : ObjectId := ⟨"cn.constitution.art42.productionBasis"⟩ =>
                  { explanation := "限定提高劳动报酬和福利待遇，不及前列三个动词。" }
          | ADP "上" .case, { explanation := "前提到此为止。", value := .term employmentMeasures.productionBasis }
        | PUNCT "，"
        | VERB  -- AI 层级原文：动词短语｜提高劳动报酬和福利待遇
          | VERB "提高" =>
              model raise : ObjectId := ⟨"cn.constitution.art42.raise"⟩ =>
                { explanation := "两个待遇对象共享提高这一措施。" }
          | NOUN .obj  -- AI 层级原文：名词短语｜劳动报酬和福利待遇
            | NOUN  -- AI 层级原文：名词短语｜劳动报酬
              | NOUN "劳动" .nmod => use_term laborRights.laborTerm as rewardedLabor => { explanation := "复用第一款劳动。" }
              | NOUN "报酬" =>
                  model remuneration : ObjectId := ⟨"cn.constitution.art42.remuneration"⟩ =>
                    { explanation := "劳动报酬，独立于福利待遇。" }
            | CCONJ "和"
            | NOUN .conj  -- AI 层级原文：名词短语｜福利待遇
              | NOUN "福利" .nmod =>
                  model welfare : ObjectId := ⟨"cn.constitution.art42.welfare"⟩ =>
                    { explanation := "福利是这里待遇的类别。" }
              | NOUN "待遇" =>
                  model benefits : ObjectId := ⟨"cn.constitution.art42.benefits"⟩ =>
                    { explanation := "福利待遇与劳动报酬并列。" }
        , { description := "两项待遇共有发展生产的前提，分别观察履行。" }
    | PUNCT "。"
  | S capableLabor source 42 "3"  -- AI 层级原文：句子｜劳动是一切有劳动能力的公民的光荣职责。
    | NOUN "劳动" => use_term laborRights.laborTerm as coveredLabor => { explanation := "复用第一款的劳动。" }
    | VERB "是" =>
        model links := FactStatus.and =>
          { explanation := "把劳动归为适格公民的职责。" }
    | NOUN  -- AI 层级原文：名词短语｜一切有劳动能力的公民的光荣职责
      | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜一切有劳动能力的公民的
        | NOUN  -- AI 层级原文：名词短语｜一切有劳动能力的公民
          | DET "一切" =>
              model everyone : CnLaw.LegalModel.ScopeQuantifier := .universal =>
                { explanation := "统摄本短语所列范围。" }
          | VERB .adjunction  -- AI 层级原文：动词短语·修饰｜有劳动能力的
            | VERB "有" =>
                model capacityPossession : ObjectId := ⟨"cn.constitution.art42.capacityPossession"⟩ =>
                  { explanation := "核实同一个公民的劳动能力。" }
            | NOUN  -- AI 层级原文：名词短语｜劳动能力
              | NOUN "劳动" =>
                  use_term laborRights.laborTerm as capacityLabor =>
                    { explanation := "劳动是能力的具体领域。" }
              | NOUN "能力" =>
                  model capacity : ObjectId := ⟨"cn.constitution.art42.capacity"⟩ =>
                    { explanation := "劳动能力须依证据判断，不因国籍或年龄自动推出。" }
            | PART "的", { explanation := "限定具备劳动能力者。", value := .term capableLabor.capacity }
          | NOUN "公民" =>
              use_term protectListedOwnership.citizenTerm =>
                model citizen := protectListedOwnership.citizen =>
                  { explanation := "复用公民身份；不把劳动资格等同于国籍。" }
        | PART "的", { explanation := "职责属于这里限定的公民。", value := .term capableLabor.citizen }
      | ADJ "光荣" =>
          model honorable : ObjectId := ⟨"cn.constitution.art42.honorable"⟩ =>
            { explanation := "职责的价值表达，不推出处罚。" }
      | NOUN "职责" => model capacityModality : NKind := .duty => { explanation := "有劳动能力的公民的职责。" }
      , { formalization := fun node =>
          model capacityDuty :=
            (ruleFor (capableLabor.capacityModality, capableLabor.coveredLabor)
              (((fun (a, b, observe) => Observation.onUniversal capableLabor.everyone
                (capableLabor.links a (FactStatus.and b (observe capableLabor.capacity)))) : FactStatus × FactStatus × (ObjectId → FactStatus) → FactStatus))) =>
          model capacityFor :=
            (fun (person : ObjectId) (scope : FactStatus) (classify : ObjectId → ObjectId → FactStatus)
                (ability : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) =>
              capacityDuty.activeStatus (scope, classify person citizen,
                ability person capacityPossession capacityLabor)) => node }
    | PUNCT "。"
  | S conductAtWork source 42 "3"
    -- AI 层级原文：句子｜国营企业和城乡集体经济组织的劳动者都应当以国家主人翁的态度对待自己的劳动。
      ({ conclusion := "核当版两类组织劳动者对待本人劳动的态度。",
         scopeNote := "1993 年国营改国有。组织性质和劳动关系分别取证，不从职责推定履行。",
         value := conductAssessment earlier later worker employmentOf eitherEmployer collectiveOrganization urbanRural })
    | NOUN  -- AI 层级原文：名词短语｜国营企业和城乡集体经济组织的劳动者
      | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜国营企业和城乡集体经济组织的
        | NOUN  -- AI 层级原文：名词短语｜国营企业和城乡集体经济组织
          | NOUN through .amended1988 as earlier use_term operateAutonomously.stateRunTerm  -- AI 层级原文：名词短语｜国营企业
            | ADJ "国营" .amod =>
                model stateRun := operateAutonomously.stateRun =>
                  { explanation := "旧版按国营性质核对。" }
            | NOUN "企业" =>
                model runEnterprise := operateAutonomously.runEnterprise =>
                  { explanation := "沿用第十六条的企业类别。" }
          | NOUN retained_from .amended1993 as later use_term operateAutonomously.stateOwnedTerm
            -- AI 层级原文：名词短语｜国有企业
            | ADJ "国有" .amod =>
                model stateOwned := operateAutonomously.stateOwned =>
                  { explanation := "新版按国有性质核对。" }
            | NOUN "企业" =>
                model ownedEnterprise := operateAutonomously.ownedEnterprise =>
                  { explanation := "企业同类不代表性质相同。" }
          | CCONJ "和" =>
              model eitherEmployer := FactStatus.or =>
                { explanation := "两类均列入，个别劳动者所属组织符合其中一类即可。" }
          | NOUN .conj  -- AI 层级原文：名词短语｜城乡集体经济组织
            | NOUN "城乡" =>
                model urbanRural : ObjectId := ⟨"cn.constitution.art42.urbanRural"⟩ =>
                  { explanation := "同时指城镇和乡村，不限农村。" }
            | NOUN "集体经济组织" =>
                model collectiveOrganization : ObjectId := ⟨"cn.constitution.art42.collectiveOrganization"⟩ =>
                  { explanation := "另一并列机构类别；须核劳动者与该组织的关系。" }
        | PART "的" =>
            model employmentOf : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) :=
              PropertyAttribution.mk =>
                { explanation := "确定劳动关系归属。" }
      | NOUN "劳动者" =>
          model worker : ObjectId := ⟨"cn.constitution.art42.worker"⟩ =>
            { explanation := "限定为在上述两类组织劳动的人。" }
    | VERB model conductAssessment :=  -- AI 层级原文：动词短语｜都应当以国家主人翁的态度对待自己的劳动
        (fun (earlier later : Option CnLaw.Syntax.SourceNominalFrame) (worker : ObjectId)
            (employmentOf : ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId)
            (eitherEmployer : FactStatus → FactStatus → FactStatus) (collectiveOrganization urbanRural : ObjectId) =>
          (RetainedModelContext.exclusive earlier later).map fun enterprise =>
            Observation.ruleWithReport
              (ruleFor (workDuty, attitude)
                (fun (scope, worker, (employer : ObjectId → ObjectId → FactStatus),
                    (organization : ObjectId → FactStatus)) =>
                  Observation.onUniversal allWorkers
                    (FactStatus.and scope (FactStatus.and worker (eitherEmployer
                      (Observation.read enterprise employer) (organization collectiveOrganization))))))
              (fun duty (person employer : ObjectId) (scope : FactStatus)
                  (works : ObjectId → PropertyAttribution ObjectId ObjectId → FactStatus)
                  (classify : ObjectId → ObjectId → ObjectId → FactStatus)
                  (observed : ObjectId → PropertyAttribution ObjectId (ObjectId × ObjectId) →
                      PropertyAttribution ObjectId (PropertyAttribution ObjectId (ObjectId × ObjectId)) → FactStatus) =>
                (duty.activeStatus (scope, Observation.read (person, employmentOf worker employer) works,
                  classify employer, fun kind => Observation.read (employer, kind, urbanRural) classify),
                 Observation.read (person, laborOf ownLabor (person, self),
                  mannerOf treat (roleOf attitude (country, master))) observed)))
      | ADV "都" =>
          model allWorkers : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "职责及于两类组织的劳动者。" }
      | AUX "应当" => model workDuty : NKind := .duty => { explanation := "保留该职责的规范表达，不另设处罚。" }
      | ADP .adjunction .advmod  -- AI 层级原文：介词短语·修饰｜以国家主人翁的态度
        | ADP "以" =>
            model mannerOf : (ObjectId → (PropertyAttribution ObjectId (ObjectId × ObjectId)) → PropertyAttribution ObjectId (PropertyAttribution ObjectId (ObjectId × ObjectId))) :=
              PropertyAttribution.mk =>
                { explanation := "对待劳动所持的态度。" }
        | NOUN  -- AI 层级原文：名词短语｜国家主人翁的态度
          | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜国家主人翁的
            | NOUN "国家" => model country := stateNature.subject => { explanation := "主人翁所指的国家。" }
            | NOUN "主人翁" =>
                model master : ObjectId := ⟨"cn.constitution.art42.master"⟩ =>
                  { explanation := "态度措辞不同于生产资产所有权。" }
            | PART "的" =>
                model roleOf : (ObjectId → (ObjectId × ObjectId) → PropertyAttribution ObjectId (ObjectId × ObjectId)) :=
                  PropertyAttribution.mk =>
                    { explanation := "主人翁修饰态度，不认定所有权。" }
          | NOUN "态度" =>
              model attitude : ObjectId := ⟨"cn.constitution.art42.attitude"⟩ =>
                { explanation := "本句描述对待劳动的态度。" }
      | VERB "对待" =>
          model treat : ObjectId := ⟨"cn.constitution.art42.treat"⟩ =>
            { explanation := "对待自己的劳动。" }
      | NOUN  -- AI 层级原文：名词短语｜自己的劳动
        | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜自己的
          | PRON "自己" =>
              model self : ObjectId := ⟨"cn.constitution.art42.self"⟩ =>
                { explanation := "指当前劳动者本人。" }
          | PART "的" =>
              model laborOf : (ObjectId → (ObjectId × ObjectId) → PropertyAttribution ObjectId (ObjectId × ObjectId)) :=
                PropertyAttribution.mk =>
                  { explanation := "劳动属于同一劳动者。" }
        | NOUN "劳动" => use_term laborRights.laborTerm as ownLabor => { explanation := "同一劳动概念。" }
    | PUNCT "。"
  | S promoteAndReward source 42 "3"  -- AI 层级原文：句子｜国家提倡社会主义劳动竞赛，奖励劳动模范和先进工作者。
    | NOUN .nsubj condition  -- AI 层级原文：名词短语｜国家
      | NOUN "国家" => use_term protectionAndRelations.stateActorTerm as stateActor =>
          { explanation := "国家是本句的规范主体，不由此指定具体实施机关。" }
    | VERB
      | VERB as competitionFrame  -- AI 层级原文：动词短语｜提倡社会主义劳动竞赛
        | VERB "提倡" => model encourage : NKind := .other => { explanation := "提倡不是设置强制参加义务。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜社会主义劳动竞赛
          | NOUN "社会主义" .nmod => model socialism := stateNature.ideology => { explanation := "限定劳动竞赛的性质。" }
          | NOUN "劳动" .nmod => use_term laborRights.laborTerm as competitionLabor => { explanation := "指劳动领域。" }
          | NOUN "竞赛" =>
              model competition : ObjectId := ⟨"cn.constitution.art42.competition"⟩ =>
                { explanation := "所提倡的活动。" }
      | PUNCT "，"
      | VERB .conj model awards := promoteAndReward.reward  -- AI 层级原文：动词短语｜奖励劳动模范和先进工作者
        | VERB "奖励" =>
            model reward : NKind := .other =>
              { explanation := "国家奖励的另一规范，不是参加竞赛即当然得奖。" }
        | NOUN .obj .any as recipients condition  -- AI 层级原文：名词短语｜劳动模范和先进工作者
          | NOUN "劳动模范" =>
              model modelWorker : ObjectId := ⟨"cn.constitution.art42.modelWorker"⟩ =>
                { explanation := "奖励所列主体之一。" }
          | CCONJ "和"
          | NOUN "先进工作者" .conj =>
              model advancedWorker : ObjectId := ⟨"cn.constitution.art42.advancedWorker"⟩ =>
                { explanation := "独立并列，不要求兼为劳动模范。" }
    | PUNCT "。"
  | S promoteVolunteering source 42 "3"  -- AI 层级原文：句子｜国家提倡公民从事义务劳动。
    | NOUN .nsubj condition  -- AI 层级原文：名词短语｜国家
      | NOUN "国家" => use_term protectionAndRelations.stateActorTerm as stateActor =>
          { explanation := "国家是本句的规范主体，不由此指定具体实施机关。" }
    | VERB model encouragementRule := (promoteVolunteering.encouragement, promoteVolunteering.voluntaryCharacter)  -- AI 层级原文：动词短语｜提倡公民从事义务劳动
      | VERB "提倡" =>
          model encouragement : NKind := .other =>
            { explanation := "政策倡导，而不是可强制的义务或处分依据。" }
      | NOUN "公民" =>
          use_term protectListedOwnership.citizenTerm =>
            model citizen := protectListedOwnership.citizen =>
              { explanation := "复用公民身份；不把劳动资格等同于国籍。" }
      | VERB "从事" =>
          model participate : ObjectId := ⟨"cn.constitution.art42.participate"⟩ =>
            { explanation := "参加的行为对象为义务劳动。" }
      | NOUN condition voluntaryCharacter  -- AI 层级原文：名词短语｜义务劳动
        | NOUN "义务" =>
            model voluntaryCharacter : ObjectId := ⟨"cn.constitution.art42.volunteerLabor"⟩ =>
              { explanation := "义务劳动是所倡导的活动名称，非本句的规范类型。" }
        | NOUN "劳动" =>
            use_term laborRights.laborTerm as volunteerLabor =>
              { explanation := "此处为倡导从事的义务劳动。" }
    | PUNCT "。"
  | S preEmploymentTraining source 42 "4"  -- AI 层级原文：句子｜国家对就业前的公民进行必要的劳动就业训练。
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as stateActor =>
        { explanation := "国家是本句的规范主体，不由此指定具体实施机关。" }
    | VERB as trainingFrame  -- AI 层级原文：动词短语｜对就业前的公民进行必要的劳动就业训练
      | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜对就业前的公民
        | ADP "对", { explanation := "训练对象。" }
        | NOUN .obl  -- AI 层级原文：名词短语｜就业前的公民
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜就业前的
            | NOUN "就业" .nmod =>
                use_term employmentMeasures.employmentTerm as employment =>
                  { explanation := "就业阶段的参照。" }
            | NOUN "前" =>
                model beforeEmployment : ObjectId := ⟨"cn.constitution.art42.beforeEmployment"⟩ =>
                  { explanation := "核定该公民在所问时点尚处于就业前。" }
            | PART "的",
              { explanation := "限定该公民的就业阶段。" }
          | NOUN "公民" =>
              use_term protectListedOwnership.citizenTerm =>
                model trainee := protectListedOwnership.citizen =>
                  { explanation := "复用公民身份；不把劳动资格等同于国籍。" }
      | VERB "进行" => model trainingDuty : NKind := .duty => { explanation := "实施必要的就业训练。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜必要的劳动就业训练
        | NOUN .adjunction .amod  -- AI 层级原文：名词短语·修饰｜必要的
          | ADJ "必要" =>
              model necessary : ObjectId := ⟨"cn.constitution.art42.necessary"⟩ =>
                { explanation := "训练须对该对象为必要。" }
          | PART "的", { explanation := "训练须有必要性。" }
        | NOUN  -- AI 层级原文：名词短语｜劳动就业训练
          | NOUN "劳动" .compound => use_term laborRights.laborTerm as trainingLabor => { explanation := "第一款的劳动概念。" }
          | NOUN "就业" .compound =>
              use_term employmentMeasures.employmentTerm as trainingEmployment =>
                { explanation := "就业为训练目的。" }
          | NOUN "训练" =>
              model training : ObjectId := ⟨"cn.constitution.art42.training"⟩ =>
                { explanation := "劳动就业训练的行为。" }
      , { description := "对象就业前、训练必要性分别核证。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.LaborAndEmployment

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Query.SourceQueries.Cases
import CnLaw.Kernel.Syntax.Query.SourceQueries.EffectCases
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«042-LaborAndEmployment»
import CnLawNational.N.Constitution.S001.Part001
import CnLaw.Kernel.Syntax.Tree.SharedAdjunct

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.LaborAndEmployment
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.StateEnterprise

private def sentences := article42.reviewProjection.get.sentences
#guard sentences.length == 42
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "3")).length == 24


private def firstRule := laborRights.model.expected.rightAndDuty
#guard firstRule.effect.positions.map (·.modality.value) == [.right, .duty]
#guard firstRule.effect.positions.all fun position =>
  position.contents.map (·.predicate) == [some laborRights.labor]
#guard (firstRule.effect.positions.map (·.contents)).eraseDups.length == 1
#guard firstRule.activeStatus (.established, .established) == .established
#guard firstRule.activeStatus (.established, .undetermined) == .undetermined

-- A citizenship lookup is the common condition for both effects.
#guard [FactStatus.established, .negated, .undetermined].all fun scope =>
  [FactStatus.established, .negated, .undetermined].all fun citizen =>
    let facts := fun key => if key == laborRights.workerCitizen then citizen else citizen.not
    (laborRights.syntax.queryRule laborRights.model
      (clause_field laborRights.model.Shape.rightAndDuty) scope facts).toOption.any fun answer =>
        answer.status == scope.and citizen &&
        answer.observations == [(`workerCitizen, citizen)] &&
        answer.candidate.expected.positions.map (·.modality.value) == [.right,.duty] &&
        answer.candidate.expected.positions.all (fun p => p.contents.map (·.predicate) == [some laborRights.labor])

private def base := employmentMeasures.unconditionalMeasures
private def qualified := employmentMeasures.model.expected.qualifiedImprovement
private def baseFrames42 := employmentMeasures.syntax.predicateFramesFor? ``employmentMeasures.unconditionalMeasures
private def improvedFrames42 : Option (List SourcePredicateFrame) := do
  let some (path, _) := employmentMeasures.syntax.fieldOccurrence? ``employmentMeasures.qualifiedImprovement | none
  employmentMeasures.syntax.predicateExtentFrames? path false
private def actualTargets42 (frames : Option (List SourcePredicateFrame)) : List ObjectId :=
  (frames.getD []).flatMap (fun frame => (frame.membersAt? .obj).getD [])
private def baseTargets42 := actualTargets42 baseFrames42
private def improvementTargets42 := actualTargets42 improvedFrames42

private def state (id : ObjectId) : FactStatus :=
  if id == GeneralPrinciple.stateNature.subject then .established else .negated
-- Identifying a particular implementing institution is not evidence
-- that this norm names that institution as its subject.
#guard base.activeStatus (.established, fun who =>
  if who == (⟨"fixture.implementingBody"⟩ : ObjectId) then .established else .undetermined) == .undetermined
#guard base.activeStatus (.established, fun who =>
  .ofBool (who == GeneralPrinciple.stateNature.subject)) == .established
#guard baseTargets42.length == 3
#guard improvementTargets42.length == 2
#guard improvementTargets42.all (fun o => !(baseTargets42.contains o))
#guard base.activeStatus (.established, state) == .established
#guard qualified.activeStatus (.established, state, fun _ => .negated) == .negated
#guard qualified.activeStatus (.established, state, fun _ => .undetermined) == .undetermined
#guard qualified.activeStatus (.established, state, fun id =>
  if id == employmentMeasures.productionBasis then .established else .negated) == .established

private def methodStatus (target : ObjectId) (observe : ObjectId → ObjectId → FactStatus) : FactStatus :=
  ((do
    let frames ← baseFrames42
    let [frame] := frames.filter (fun frame => (frame.membersAt? .obj).any (·.contains target)) | none
    let [method] ← frame.membersAt? .obl | none
    return observe target method) : Option FactStatus).getD .undetermined

private def measuresAt42 (event : ObjectId) (scope : FactStatus) (actor : ObjectId → FactStatus)
    (observe : ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) :
    List (ObjectId × FactStatus × FactStatus) :=
  ((do
    let frames ← baseFrames42
    frames.flatMapM fun frame => do
      let who ← frame.subjectBinding?.bind (·.value)
      let action ← frame.predicate
      let [channel] ← frame.membersAt? .obl | none
      let objects ← frame.membersAt? .obj
      return objects.map fun target =>
        (target, base.activeStatus (scope, actor), observe event who action target channel)) :
        Option (List (ObjectId × FactStatus × FactStatus))).getD []

private def improvementAt42 (event : ObjectId) (scope : FactStatus) (actor : ObjectId → FactStatus)
    (foundation : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
    (performance : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) :
    List (ObjectId × FactStatus × FactStatus) :=
  ((do
    let [frame] ← improvedFrames42 | none
    let who ← frame.subjectBinding?.bind (·.value)
    let action ← frame.predicate
    let targets ← frame.membersAt? .obj
    let argument ← frame.argumentAt? .advmod
    let [member] := argument.nominalStructure | none
    let head ← member.headBinding
    let basis ← head.value
    let [edge] := member.attachments.filter (·.role == .acl) | none
    let group ← employmentMeasures.syntax.nominalPredicateGroup? head edge.role edge.attachment
    let [premise] := group.predicates | none
    let develop ← premise.predicate
    let [production] ← premise.membersAt? .obj | none
    let due := qualified.activeStatus (scope, actor,
      fun key => foundation event develop production key)
    guard (basis == employmentMeasures.productionBasis)
    return targets.map fun target => (target,due,performance event who action target)) :
        Option (List (ObjectId × FactStatus × FactStatus))).getD []
private def evidenceStates : List FactStatus := [.established, .negated, .undetermined]
#guard baseTargets42.all (fun target => evidenceStates.all (fun status =>
  methodStatus target (fun object channel =>
    if object == target && channel == employmentMeasures.channels then status else .negated) == status))
#guard (employmentMeasures.syntax.fieldOccurrence? ``employmentMeasures.qualifiedImprovement).any fun (_, part) =>
  (part.compileTuple `productionBasis []).toOption.any fun plan =>
    evidenceStates.all fun actor => evidenceStates.all fun basis =>
      qualified.activeStatus (.established, (fun who =>
        if who == employmentMeasures.stateActor then actor else .negated), fun key =>
          if key == employmentMeasures.productionBasis then basis else .negated) ==
        actor.and (plan.evaluate basis)
#guard (employmentMeasures.syntax.fieldOccurrence? ``employmentMeasures.unconditionalMeasures).any fun (_, part) =>
  (part.compileTuple `productionBasis []).toOption.isNone

#guard baseTargets42.all (fun target => methodStatus target
  (fun _ channel => if channel == employmentMeasures.channels then .negated else .established) == .negated)
#guard improvementTargets42.all fun target =>
  methodStatus target (fun _ _ => .established) == .undetermined
#guard (sentences.filter (·.source.provision.paragraph == "2")).all fun row =>
  row.sharedAdjunctAttachments.map (fun edge =>
    ((row.tree.atPath? edge.source).map (String.join ∘ Tree.tokens),
      (row.tree.atPath? edge.target).map (String.join ∘ Tree.tokens), edge.distribution)) ==
    ["创造劳动就业条件", "加强劳动保护", "改善劳动条件"].map fun phrase =>
      (some "通过各种途径", some phrase, .distributive)
#guard baseFrames42.any (fun frames => frames.all (fun frame =>
  frame.membersAt? .obl == some [employmentMeasures.channels] &&
    (frame.scopedModalities.map (·.value)).eraseDups == [.duty] &&
    (frame.argumentAt? .obl).any (fun arg => arg.nominalFrames.any fun nominal =>
      nominal.head == employmentMeasures.channels &&
      nominal.quantifierAt? nominal.headBinding.source == some .universal)))

#guard capableLabor.capacityDuty.activeStatus (.established, .established, fun _ => .negated) == .negated
#guard capableLabor.capacityDuty.activeStatus (.established, .established, fun _ => .undetermined) == .undetermined
#guard capableLabor.capacityDuty.activeStatus (.established, .established, fun _ => .established)
  == .established

private def statuses : List FactStatus := [.established, .negated, .undetermined]

private def employerAt (edition : Edition) (run owned collective : FactStatus) : Bool :=
  let expected := if edition == .enacted1982 || edition == .amended1988 then run else owned
  (conductAtWork.modelAt edition).any fun m =>
    m.expected.1.activeStatus (.established, .established,
      fun enterprise nature =>
        if enterprise != operateAutonomously.runEnterprise then .negated
        else if nature == operateAutonomously.stateRun then run
        else if nature == operateAutonomously.stateOwned then owned
        else .negated,
      fun id => if id == conductAtWork.collectiveOrganization then collective else .negated)
      == expected.or collective

#guard ([.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018] : List Edition).all
  (fun e => statuses.all fun run => statuses.all fun owned =>
    statuses.all fun collective => employerAt e run owned collective)

#guard promoteVolunteering.encouragementRule.effect.1 == .other
#guard firstRule.effect.positions.all (fun p => p.contents.all (fun content =>
  content.predicate != some promoteVolunteering.encouragementRule.effect.2))
#guard promoteAndReward.competitionFrame.subjectBinding?.bind (·.value) == some promoteAndReward.stateActor
#guard promoteAndReward.competitionFrame.modality? == some .other &&
  (promoteAndReward.competitionFrame.argumentAt? .obj).any fun arg =>
    arg.nominalFrames.any (fun frame => frame.head == promoteAndReward.competition &&
      frame.directQualifications.map (·.modifier.value) ==
        [promoteAndReward.socialism,promoteAndReward.competitionLabor])
-- The previous competition-policy applicability assertion is retained
-- through the actual shared subject and local structural predicate,
-- independently of the second branch's recipient-qualification rule.
#guard article42.retainedEditions.all fun edition =>
  (article42.nativeSourcesAt edition).any fun source =>
    (source.nativeFrameFor? ``promoteAndReward.competitionFrame).any fun proposal =>
      [FactStatus.established,.negated,.undetermined].all fun status =>
        (source.predicateObservations {
          party := .observed (fun frame =>
            if frame.subjectBinding?.bind (·.value) == some promoteAndReward.stateActor then status else .undetermined)
          scope := .established
          context := fun _ _ _ => .established
          performed := fun _ _ => .established
          qualification := fun _ _ _ => .established }).toOption.any fun reports =>
            (reports.filter (fun report => report.frame.headSource == proposal.headSource)).any fun report =>
              report.applicability == status &&
              report.targets.map (·.target.head) == [promoteAndReward.competition]
#guard promoteAndReward.awards.activeStatus (.established, state, fun k =>
  if k == promoteAndReward.advancedWorker then .established else .negated) == .established
#guard promoteAndReward.awards.activeStatus (.established, state, fun k =>
  if k == promoteAndReward.modelWorker then .established else .negated) == .established
#guard promoteAndReward.awards.activeStatus (.established, state, fun _ => .undetermined) == .undetermined

#guard (promoteAndReward.syntax.fieldOccurrence? ``promoteAndReward.awards).any fun (_, part) =>
  (part.compileTuple `modelWorker [`advancedWorker]).toOption.any fun plan =>
    evidenceStates.all fun a => evidenceStates.all fun b =>
      let qualifies := fun key => if key == promoteAndReward.modelWorker then a
        else if key == promoteAndReward.advancedWorker then b else .undetermined
      let actual := promoteAndReward.awards.activeStatus (.established, state, qualifies)
      actual == plan.evaluate (a, b) && actual == a.or b
#guard evidenceStates.all fun scope => evidenceStates.all fun activity =>
  promoteVolunteering.encouragementRule.activeStatus (scope, state, activity) == scope.and activity

#guard promoteAndReward.awards.activeStatus (.negated, state, fun _ => .established) == .negated
#guard qualified.activeStatus (.established, (fun _ => .negated), fun _ => .established) == .negated
private def nativeTraining42 (scope : FactStatus) (actor : ObjectId → FactStatus)
    (classify : ObjectId → FactStatus) (observe : ObjectId → ObjectId → FactStatus) : FactStatus :=
  ((do
    let frame := preEmploymentTraining.trainingFrame
    guard (frame.modality? == some .duty)
    let subject ← frame.subjectBinding?.bind (·.value)
    let object ← frame.argumentAt? .obj
    let [target] := object.nominalFrames | none
    let recipient ← frame.argumentAt? .obl
    let [person] := recipient.nominalFrames | none
    let [phase] := person.directQualifications.filter (·.role == .nmod) | none
    let [necessity] := target.directQualifications.filter (·.role == .amod) | none
    return scope.and ((actor subject).and ((classify person.head).and
      ((observe target.head phase.modifier.value).and (observe target.head necessity.modifier.value))))) :
        Option FactStatus).getD .undetermined

#guard nativeTraining42 .established state (fun _ => .undetermined) (fun _ _ => .established) == .undetermined
#guard nativeTraining42 .established state (fun _ => .established) (fun _ _ => .established) == .established
#guard nativeTraining42 .established state (fun _ => .established) (fun _ k =>
  if k == preEmploymentTraining.beforeEmployment then .negated else .established) == .negated
#guard nativeTraining42 .established state (fun _ => .established) (fun _ k =>
  if k == preEmploymentTraining.necessary then .undetermined else .established) == .undetermined

private def national1 := CnLawNational.N.Constitution.S001.i_98.rules
private def national2 := CnLawNational.N.Constitution.S001.i_99.rules
private def national3 := CnLawNational.N.Constitution.S001.i_100.rules
private def national4 := CnLawNational.N.Constitution.S001.i_101.rules
private def current := (sentences.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)
-- The published Norm snapshot omits the first sentence of paragraph 3, and
-- records paragraph 1 as a right; the source independently supplies both gaps.
#guard national3.length == 2
#guard national3[0]!.quote == current[3]!
#guard national3[1]!.quote == current[4]! ++ current[5]!
#guard national3.map (·.kind) == [.duty, .other]
#guard [national1[0]!.quote,national2[0]!.quote,national4[0]!.quote] ==
  [current[0]!,current[1]!,current[6]!]

private def spanText (row : SentenceProjection) (span : Nat × Nat) : String :=
  ((row.source.quotation.drop span.1).take (span.2 - span.1)).toString
#guard (sentences.filter (·.source.provision.paragraph == "1")).all fun row =>
  row.source.quotation.endsWith "。" &&
  row.tree.constituentSpans.any (fun modifier =>
    spanText row modifier.span == "劳动的" && modifier.parent.isSome &&
    row.tree.constituentSpans.any (fun group =>
      spanText row group.span == "权利和义务" && group.parent == modifier.parent &&
      ["权利", "义务"].all (fun term => row.tree.constituentSpans.any fun member =>
        spanText row member.span == term && member.parent == some group.id)))

#guard (sentences.filter (·.source.provision.paragraph == "2")).all fun row =>
  row.tree.constituentSpans.any fun foundation =>
    spanText row foundation.span == "在发展生产的基础上" &&
    row.tree.constituentSpans.any (fun increase =>
      spanText row increase.span == "提高劳动报酬和福利待遇" &&
      increase.parent == foundation.parent)

#print axioms conductAtWork.modelAt

#guard ([.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018] : List Edition).all
  (fun e => (editionFamily.reference? e).any fun ref =>
    let workforce := sentences.filter (fun row => row.source.provision.edition == ref.key &&
      row.source.quotation.endsWith "态度对待自己的劳动。")
    let expected := if e == .enacted1982 || e == .amended1988 then "国营企业" else "国有企业"
    workforce.length == 1 && workforce.all (fun row => row.source.quotation.startsWith expected))
#guard laborRights.termEntries.get.any (fun r => r.spelling == "劳动" && r.declaresTerm)
#guard employmentMeasures.termEntries.get.any (fun r => r.spelling == "劳动" && !r.declaresTerm)
example : laborRights.laborTerm.exportedModel.value = laborRights.labor := rfl
#guard employmentMeasures.syntax.components.any fun component =>
  component.text == "劳动" && component.explanation == "复用本条劳动概念。" &&
    match component.value with
    | .term _ => true
    | _ => false
#guard preEmploymentTraining.termEntries.get.any (fun r => r.spelling == "就业" && !r.declaresTerm)

-- 独立列出各措施的取证键，避免用被测清单本身生成预期。
private def targets42 : List ObjectId :=
  [⟨"cn.constitution.art42.employmentConditions"⟩, ⟨"cn.constitution.art42.laborProtection"⟩,
   ⟨"cn.constitution.art42.workingConditions"⟩]
private def benefits42 : List ObjectId :=
  [⟨"cn.constitution.art42.remuneration"⟩, ⟨"cn.constitution.art42.benefits"⟩]
#guard baseTargets42 == targets42 && improvementTargets42 == benefits42
#guard benefits42.all fun o => methodStatus o (fun _ _ => .established) == .undetermined
#guard national1[0]!.kind == .right

private def worker42 : ObjectId := ⟨"worker"⟩
private def firm42 : ObjectId := ⟨"employer"⟩
private def event42 : ObjectId := ⟨"event"⟩
private def fact42 (b : Bool) : FactStatus := if b then .established else .undetermined
#guard
  let identity : QualifiedNominalEvidence :=
    ⟨worker42, fun _ _ => .undetermined, fun p k c =>
      fact42 (p == worker42 && c == GeneralPrinciple.stateNature.subject && k == laborRights.workerCitizen)⟩
  (laborRights.rightAndDuty.query.evaluate (NormativeAscriptionCase.mk .established identity
    (fun modality content => fact42 (modality.value == .right && content.predicate == some laborRights.labor)))).toOption ==
    some (.established, [(.right, [.established]), (.duty, [.undetermined])])

-- A different person cannot inherit the worker's citizenship or the
-- separately observed exercise of the actual labor right.
#guard
  let identity : QualifiedNominalEvidence :=
    ⟨firm42, fun _ _ => .undetermined, fun p k c =>
      fact42 (p == worker42 && c == GeneralPrinciple.stateNature.subject && k == laborRights.workerCitizen)⟩
  (laborRights.rightAndDuty.query.evaluate (NormativeAscriptionCase.mk .established identity
    (fun _ _ => .undetermined))).toOption ==
    some (.undetermined, [(.right,[.undetermined]),(.duty,[.undetermined])])

-- The actual shared relative modifier must remain attached to both
-- rights and duties. Identical text cannot salvage an incorrect scope.
#guard
  let original := laborRights.rightAndDuty.query
  let modified : ClauseTree LegalModel.ReviewTypeBinding := original.tree.fold fun label children =>
    let update (cat : ClauseCategory LegalModel.ReviewTypeBinding) :=
      if cat.dependency == some .acl then { cat with dependency := some .nmod } else cat
    let changed := match label with
      | .terminal c t => .terminal (update c) t
      | .phrase c k => .phrase (update c) k
      | .trace n c => .trace n (update c)
      | .bind n c => .bind n (update c)
    RoseTree.node changed children
  modified.normativeFrameFor? original.name != some original.value.effect
#guard capableLabor.capacityFor worker42 .established (fun _ _ => .established)
  (fun p a l k => fact42 (p == worker42 && a == capableLabor.capacityPossession &&
    l == laborRights.labor && k == capableLabor.capacity)) == .established
#guard capableLabor.capacityFor firm42 .established (fun _ _ => .established)
  (fun p _ _ _ => fact42 (p == worker42)) == .undetermined
#guard measuresAt42 event42 .established state
  (fun _ _ _ _ _ => .undetermined) ==
  targets42.map (fun o => (o, FactStatus.established, FactStatus.undetermined))
#guard measuresAt42 event42 .established state
  (fun e g a o c => fact42 (e == event42 && g == GeneralPrinciple.stateNature.subject &&
    c == employmentMeasures.channels && [(employmentMeasures.create, targets42[0]),
      (employmentMeasures.strengthen, targets42[1]), (employmentMeasures.improve, targets42[2])].contains (a,o))) ==
  targets42.map (fun o => (o, FactStatus.established, FactStatus.established))
#guard statuses.all fun basis =>
  improvementAt42 event42 .established state
    (fun e a o k => if e == event42 && a == employmentMeasures.developProduction &&
      o == employmentMeasures.production && k == employmentMeasures.productionBasis then basis else .negated)
    (fun e g a o => fact42 (e == event42 && g == GeneralPrinciple.stateNature.subject &&
      a == employmentMeasures.raise && o == benefits42[0])) ==
    [(benefits42[0], basis, .established), (benefits42[1], basis, .undetermined)]

private def employment42 (e : Edition) : Bool :=
  let old := e == .enacted1982 || e == .amended1988
  let nature := if old then operateAutonomously.stateRun else operateAutonomously.stateOwned
  let term := if old then operateAutonomously.stateRunTerm else operateAutonomously.stateOwnedTerm
  let refs := (conductAtWork.termOccurrencesAt e).filter fun r =>
    r.term == operateAutonomously.stateRunTerm || r.term == operateAutonomously.stateOwnedTerm
  refs.length == 1 && refs.all (fun r => !r.declaresTerm && r.term == term) &&
    (conductAtWork.modelAt e).any fun m =>
      let check := fun employer =>
        m.expected.2 worker42 employer .established
          (fun p job => fact42 (p == worker42 && job.property == firm42 && job.subject == conductAtWork.worker))
          (fun f k n => fact42 (f == firm42 && k == operateAutonomously.runEnterprise && n == nature))
          (fun p work act =>
            fact42 (p == worker42 && work.subject == laborRights.labor &&
              work.property == (worker42, conductAtWork.self) && act.subject == conductAtWork.treat &&
              act.property.subject == conductAtWork.attitude &&
              act.property.property == (GeneralPrinciple.stateNature.subject, conductAtWork.master)))
      check firm42 == (.established, .established) && (check event42).1 == .undetermined

#guard ([.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018] : List Edition).all
  employment42

#guard [Edition.enacted1982, .amended1988].all fun edition =>
  (conductAtWork.later.queryAt edition).isNone &&
  (conductAtWork.earlier.queryAt edition).any fun query =>
    (query.evaluate SourceNodeCase.selected).toOption.any fun selected =>
      selected.model.expected.head == operateAutonomously.runEnterprise &&
      (selected.model.expected.modifierAt? .amod).map (·.value) == some operateAutonomously.stateRun
#guard [Edition.amended1993, .amended1999, .amended2004, .amended2018].all fun edition =>
  (conductAtWork.earlier.queryAt edition).isNone &&
  (conductAtWork.later.queryAt edition).any fun query =>
    (query.evaluate SourceNodeCase.selected).toOption.any fun selected =>
      selected.model.expected.head == operateAutonomously.ownedEnterprise &&
      (selected.model.expected.modifierAt? .amod).map (·.value) == some operateAutonomously.stateOwned

#guard
  let q := promoteAndReward.awards.query
  (q.tree.predicateFrameFor? ``promoteAndReward.awards).any fun frame =>
    frame.subjectBinding?.bind (·.value) == some promoteAndReward.stateActor &&
    frame.membersAt? .obj == some [promoteAndReward.modelWorker,promoteAndReward.advancedWorker] &&
    frame.modality? == some .other

#guard statuses.all fun received =>
  let check := fun e p => do
    let q := promoteAndReward.awards.query
    let classify := fun kind : ObjectId =>
      fact42 (e == event42 && p == worker42 && kind == promoteAndReward.modelWorker)
    let facts : SubjectRuleCase (ObjectId → FactStatus) := {
      scope := .established
      subject := state
      localFacts := classify }
    let due ← (q.evaluate facts).toOption
    let frame ← q.tree.predicateFrameFor? ``promoteAndReward.awards
    let actual ← frame.subjectBinding?.bind (·.value)
    guard (frame.membersAt? .obj == some [promoteAndReward.modelWorker,promoteAndReward.advancedWorker])
    let doneSo := if e == event42 && actual == GeneralPrinciple.stateNature.subject && p == worker42
      then received else .undetermined
    return (due.status, doneSo)
  check event42 worker42 == some (.established, received) &&
    check firm42 worker42 == some (.undetermined, .undetermined) &&
    check event42 firm42 == some (.undetermined, .undetermined)
#guard
  let check := fun p e => nativeTraining42 .established state
    (fun k => fact42 (p == worker42 && k == preEmploymentTraining.trainee))
    (fun what k => fact42 (e == event42 && p == worker42 &&
      what == preEmploymentTraining.training &&
      [preEmploymentTraining.beforeEmployment, preEmploymentTraining.necessary].contains k))
  check worker42 event42 == .established && check worker42 firm42 == .undetermined &&
    check firm42 event42 == .undetermined

#guard sentences.all fun row =>
  let groups := row.tree.subtrees.map fun n => n.children.map (String.join ∘ Tree.tokens)
  let text := row.source.quotation
  if text.startsWith "国家通过" then
    groups.contains ["通过各种途径", "，", "创造劳动就业条件，加强劳动保护，改善劳动条件"] &&
    groups.contains ["并", "在发展生产的基础上", "，", "提高劳动报酬和福利待遇"]
  else if text.startsWith "劳动是" then groups.contains ["一切有劳动能力的公民的", "光荣", "职责"]
  else if text.endsWith "自己的劳动。" then
    let old := ["1982-12-04", "1988-04-12"].contains row.source.provision.edition
    groups.contains [if old then "国营企业" else "国有企业", "和", "城乡集体经济组织"] &&
    groups.contains ["自己的", "劳动"]
  else if text.contains "奖励" then groups.contains ["劳动模范", "和", "先进工作者"]
  else true

#guard article42.retainedEditions.all fun edition =>
  (preEmploymentTraining.trainingFrame.queryAt edition).any fun q =>
    q.value.modality? == some .duty &&
    q.value.subjectBinding?.bind (·.value) == some preEmploymentTraining.stateActor &&
    (q.value.argumentAt? .obl).any (fun arg => arg.nominalFrames.any (fun person =>
      person.head == preEmploymentTraining.trainee &&
      person.directQualifications.any (fun edge => edge.modifier.value == preEmploymentTraining.beforeEmployment))) &&
    (q.value.argumentAt? .obj).any (fun arg => arg.nominalFrames.any (fun target =>
      target.head == preEmploymentTraining.training &&
      target.directQualifications.any (fun edge => edge.modifier.value == preEmploymentTraining.necessary)))
CNLAW-END-TESTS -/
