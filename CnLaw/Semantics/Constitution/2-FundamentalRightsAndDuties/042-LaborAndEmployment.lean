import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

/-!
# 宪法第二章：劳动、就业和劳动保障

劳动的权利与义务分别记载。「在发展生产的基础上」限定提高劳动报酬
和福利待遇，不限定前列就业条件、劳动保护和工作条件。第三款的企业
字样在 1993 年更新；提倡义务劳动不等于本句设处罚规则。第四款训练
针对就业前的公民，并受必要性限定。
-/
namespace CnLaw.Semantics.Constitution.LaborAndEmployment

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects

formalized_article article42
  retained_from .enacted1982
  where
  | S laborRights source 42 "1" model rightAndDuty
    | NOUN .nsubj condition workerCitizen
      | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as country
      | NOUN "公民" =>
          use_term protectListedOwnership.citizenTerm =>
            model workerCitizen := protectListedOwnership.citizen =>
              { explanation := "复用公民身份；不把劳动资格等同于国籍。" }
    | VERB
      | VERB "有" =>
          model ascription : NormativeAscription := .ascribes =>
            { explanation := "同一劳动概念分别承载权利和义务。" }
      | NOUN .obj
        | VERB .adjunction .acl
          | VERB "劳动" export_term laborTerm =>
              model labor : ObjectId := ⟨"cn.constitution.art42.labor"⟩ =>
                { explanation := "本条针对公民劳动，与劳动者身份、就业阶段分别核对。" }
          | PART "的", { explanation := "劳动同时限定权利与义务。", value := .term laborRights.labor }
          , {  adjunctDistribution := .distributive }
        | NOUN
          | NOUN "权利" => model laborRight : NKind := .right => { explanation := "确认公民有劳动的权利。" }
          | CCONJ "和", { explanation := "两项并存。", value := .term laborRights.ascription }
          | NOUN "义务" .conj =>
              model laborDuty : NKind := .duty =>
                { explanation := "确认原则性义务，不得从本句推出强制方法或处罚。" }
    | PUNCT "。"
  | S employmentMeasures source 42 "2"
    | NOUN .nsubj condition
      | NOUN "国家" => use_term protectionAndRelations.stateActorTerm as stateActor =>
          { explanation := "国家是本句的规范主体，不由此指定具体实施机关。" }
    | VERB  -- 两组并列谓语共享本句显式主语。
      | VERB model unconditionalMeasures := NKind.duty
        | ADP .adjunction .obl
          , { description := "通过各种途径直接统领以下三项措施；不指定唯一途径，也不预断措施已实施。"
              adjunctDistribution := .distributive }
          | ADP "通过", { explanation := "引出采用的途径。", value := .term employmentMeasures.channels }
          | NOUN .obl
            | DET "各种" .det =>
                model openChannelScope : CnLaw.LegalModel.ScopeQuantifier := .universal =>
                  { explanation := "途径为开放范围，不列举或限定单一方式。" }
            | NOUN "途径" =>
                model channels : ObjectId := ⟨"cn.constitution.art42.channels"⟩ =>
                  { explanation := "核对具体措施采用的途径，不能用来判定义务是否存在。" }
        | PUNCT "，" .punct
        | VERB
          | VERB
            | VERB "创造" =>
                model create : ObjectId := ⟨"cn.constitution.art42.create"⟩ =>
                  { explanation := "国家创造就业条件，不预先判定某人已获工作。" }
            | NOUN .obj
              | NOUN "劳动" .nmod => use_term laborRights.laborTerm
              | NOUN "就业" .nmod export_term employmentTerm =>
                  model employment : ObjectId := ⟨"cn.constitution.art42.employment"⟩ =>
                    { explanation := "与就业相关的制度环境，不同于单笔雇佣。" }
              | NOUN "条件" =>
                  model employmentConditions : ObjectId := ⟨"cn.constitution.art42.employmentConditions"⟩ =>
                    { explanation := "就业条件作为国家措施的对象。" }
          | PUNCT "，"
          | VERB .conj
            | VERB "加强" =>
                model strengthen : ObjectId := ⟨"cn.constitution.art42.strengthen"⟩ =>
                  { explanation := "加强劳动保护是单独提出的措施。" }
            | NOUN .obj
              | NOUN "劳动" .nmod =>
                  use_term laborRights.laborTerm as protectedLabor
              | NOUN "保护" =>
                  model laborProtection : ObjectId := ⟨"cn.constitution.art42.laborProtection"⟩ =>
                    { explanation := "劳动保护，不等同于改善所有工作条件。" }
          | PUNCT "，"
          | VERB .conj
            | VERB "改善" =>
                model improve : ObjectId := ⟨"cn.constitution.art42.improve"⟩ =>
                  { explanation := "劳动条件改善独立于前两项。" }
            | NOUN .obj
              | NOUN "劳动" .nmod =>
                  use_term laborRights.laborTerm as conditionsLabor
              | NOUN "条件" =>
                  model workingConditions : ObjectId := ⟨"cn.constitution.art42.workingConditions"⟩ =>
                    { explanation := "这里是从事劳动的工作条件。" }
        , { description := "三项措施共享同一职责主体和开放途径，但分别观察履行。" }
      | PUNCT "，"
      | VERB .conj model qualifiedImprovement := NKind.duty
        | CCONJ "并" .cc, { explanation := "另列有前提的提高待遇措施。" }
        | ADP .adjunction .advmod condition productionBasis
          | ADP "在", { explanation := "提高待遇的前提。", value := .term employmentMeasures.productionBasis }
          | NOUN .obl
            | VERB .adjunction .acl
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
        | VERB
          | VERB "提高" =>
              model raise : ObjectId := ⟨"cn.constitution.art42.raise"⟩ =>
                { explanation := "两个待遇对象共享提高这一措施。" }
          | NOUN .obj
            | NOUN
              | NOUN "劳动" .nmod => use_term laborRights.laborTerm as rewardedLabor
              | NOUN "报酬" =>
                  model remuneration : ObjectId := ⟨"cn.constitution.art42.remuneration"⟩ =>
                    { explanation := "劳动报酬，独立于福利待遇。" }
            | CCONJ "和"
            | NOUN .conj
              | NOUN "福利" .nmod =>
                  model welfare : ObjectId := ⟨"cn.constitution.art42.welfare"⟩ =>
                    { explanation := "福利是这里待遇的类别。" }
              | NOUN "待遇" =>
                  model benefits : ObjectId := ⟨"cn.constitution.art42.benefits"⟩ =>
                    { explanation := "福利待遇与劳动报酬并列。" }
        , { description := "两项待遇共有发展生产的前提，分别观察履行。" }
    | PUNCT "。"
  | S capableLabor source 42 "3"
    | NOUN "劳动" .nsubj => use_term laborRights.laborTerm as coveredLabor
    | VERB "是" => model capacityAscription : NormativeAscription := .ascribes => { explanation := "把劳动归为适格公民的职责。" }
    | NOUN .obj
      | NOUN .adjunction .nmod
        | NOUN
          | DET "一切" =>
              model everyone : CnLaw.LegalModel.ScopeQuantifier := .universal
          | VERB .adjunction .acl
            | VERB "有" =>
                model capacityPossession : ObjectId := ⟨"cn.constitution.art42.capacityPossession"⟩ =>
                  { explanation := "核实同一个公民的劳动能力。" }
            | NOUN .obj
              | NOUN "劳动" .nmod =>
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
    | PUNCT "。"
  | S conductAtWork source 42 "3"
      ({ conclusion := "核当版两类组织劳动者对待本人劳动的态度。",
         scopeNote := "1993 年国营改国有。组织性质和劳动关系分别取证，不从职责推定履行。" })
    | NOUN .nsubj
      | NOUN .adjunction .nmod
        | NOUN
          | NOUN through .amended1988 as earlier use_term operateAutonomously.stateRunTerm
            | ADJ "国营" .amod =>
                model stateRun := operateAutonomously.stateRun =>
                  { explanation := "旧版按国营性质核对。" }
            | NOUN "企业" =>
                model runEnterprise := operateAutonomously.runEnterprise
          | NOUN retained_from .amended1993 as later use_term operateAutonomously.stateOwnedTerm
            | ADJ "国有" .amod =>
                model stateOwned := operateAutonomously.stateOwned =>
                  { explanation := "新版按国有性质核对。" }
            | NOUN "企业" =>
                model ownedEnterprise := operateAutonomously.ownedEnterprise =>
                  { explanation := "企业同类不代表性质相同。" }
          | CCONJ "和" .any, { explanation := "两类均列入，个别劳动者所属组织符合其中一类即可。" }
          | NOUN .conj
            | NOUN "城乡" =>
                model urbanRural : ObjectId := ⟨"cn.constitution.art42.urbanRural"⟩ =>
                  { explanation := "同时指城镇和乡村，不限农村。" }
            | NOUN "集体经济组织" =>
                model collectiveOrganization : ObjectId := ⟨"cn.constitution.art42.collectiveOrganization"⟩ =>
                  { explanation := "另一并列机构类别；须核劳动者与该组织的关系。" }
        | PART "的", { explanation := "确定劳动关系归属。" }
      | NOUN "劳动者" =>
          model worker : ObjectId := ⟨"cn.constitution.art42.worker"⟩ =>
            { explanation := "限定为在上述两类组织劳动的人。" }
    | VERB
      | ADV "都" .advmod =>
          model allWorkers : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "职责及于两类组织的劳动者。" }
      | AUX "应当" .aux => model workDuty : NKind := .duty => { explanation := "保留该职责的规范表达，不另设处罚。" }
      | ADP .adjunction .advmod
        | ADP "以", { explanation := "对待劳动所持的态度。" }
        | NOUN .obl
          | NOUN .adjunction .nmod
            | NOUN "国家" => model country := stateNature.subject => { explanation := "主人翁所指的国家。" }
            | NOUN "主人翁" =>
                model master : ObjectId := ⟨"cn.constitution.art42.master"⟩ =>
                  { explanation := "态度措辞不同于生产资产所有权。" }
            | PART "的", { explanation := "主人翁修饰态度，不认定所有权。" }
          | NOUN "态度" =>
              model attitude : ObjectId := ⟨"cn.constitution.art42.attitude"⟩ =>
                { explanation := "本句描述对待劳动的态度。" }
      | VERB "对待" =>
          model treat : ObjectId := ⟨"cn.constitution.art42.treat"⟩ =>
            { explanation := "对待自己的劳动。" }
      | NOUN .obj
        | NOUN .adjunction .nmod
          | PRON "自己" .nmod =>
              model self : ReferentConstraint := (.sameFromDependency .nsubj) =>
                { explanation := "指当前劳动者本人。" }
          | PART "的", { explanation := "劳动属于同一劳动者。" }
        | NOUN "劳动" => use_term laborRights.laborTerm as ownLabor => { explanation := "同一劳动概念。" }
    | PUNCT "。"
  | S promoteAndReward source 42 "3"
    | NOUN .nsubj condition
      | NOUN "国家" => use_term protectionAndRelations.stateActorTerm as stateActor =>
          { explanation := "国家是本句的规范主体，不由此指定具体实施机关。" }
    | VERB
      | VERB as competitionFrame
        | VERB "提倡" => model encourage : NKind := .other => { explanation := "提倡不是设置强制参加义务。" }
        | NOUN .obj
          | NOUN "社会主义" .nmod => model socialism := stateNature.ideology => { explanation := "限定劳动竞赛的性质。" }
          | NOUN "劳动" .nmod => use_term laborRights.laborTerm as competitionLabor => { explanation := "指劳动领域。" }
          | NOUN "竞赛" =>
              model competition : ObjectId := ⟨"cn.constitution.art42.competition"⟩ =>
                { explanation := "所提倡的活动。" }
      | PUNCT "，"
      | VERB .conj as rewardClause
        | VERB "奖励" =>
            model reward : NKind := .other =>
              { explanation := "国家奖励的另一规范，不是参加竞赛即当然得奖。" }
        | NOUN .obj .any as recipients condition
          | NOUN "劳动模范" =>
              model modelWorker : ObjectId := ⟨"cn.constitution.art42.modelWorker"⟩ =>
                { explanation := "奖励所列主体之一。" }
          | CCONJ "和"
          | NOUN "先进工作者" .conj =>
              model advancedWorker : ObjectId := ⟨"cn.constitution.art42.advancedWorker"⟩ =>
                { explanation := "独立并列，不要求兼为劳动模范。" }
    | PUNCT "。"
  | S promoteVolunteering source 42 "3"
    | NOUN .nsubj condition
      | NOUN "国家" => use_term protectionAndRelations.stateActorTerm as stateActor =>
          { explanation := "国家是本句的规范主体，不由此指定具体实施机关。" }
    | VERB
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
      | NOUN condition voluntaryCharacter
        | NOUN "义务" =>
            model voluntaryCharacter : ObjectId := ⟨"cn.constitution.art42.volunteerLabor"⟩ =>
              { explanation := "义务劳动是所倡导的活动名称，非本句的规范类型。" }
        | NOUN "劳动" =>
            use_term laborRights.laborTerm as volunteerLabor =>
              { explanation := "此处为倡导从事的义务劳动。" }
    | PUNCT "。"
  | S preEmploymentTraining source 42 "4"
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as stateActor =>
        { explanation := "国家是本句的规范主体，不由此指定具体实施机关。" }
    | VERB as trainingFrame
      | ADP .adjunction .obl
        | ADP "对", { explanation := "训练对象。" }
        | NOUN .obl
          | NOUN .adjunction .nmod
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
      | NOUN .obj
        | NOUN .adjunction .amod
          | ADJ "必要" =>
              model necessary : ObjectId := ⟨"cn.constitution.art42.necessary"⟩ =>
                { explanation := "训练须对该对象为必要。" }
          | PART "的", { explanation := "训练须有必要性。" }
        | NOUN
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
import CnLaw.Semantics.Constitution.Tests.Semantics.ScopeEvidence
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Semantics.Constitution.«0-Preamble».«006-SocialistTransformation»
import CnLawNormVerify.ReviewSyntaxFacts
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Kernel.Syntax.Tree.Predication
import CnLaw.Kernel.Syntax.Tree.Locations
import CnLaw.Semantics.Constitution.Tests.Sources.Geometry
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«042-LaborAndEmployment»
import CnLawNational.N.Constitution.S001.Part001
import CnLaw.Kernel.Syntax.Tree.SharedAdjunct
import CnLaw.Semantics.Constitution.Tests.Semantics.InstitutionEvidence
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«016-StateEnterprise»

open CnLaw.Semantics.Constitution.Tests.Sources

namespace VerifiedRight42
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.Semantics.Constitution
open Tests.InstitutionEvidence Tests LaborAndEmployment
private def exactCountrySourceMissing (e : CnLaw.Semantics.Constitution.Edition) : Option Bool := do
  let db ← (HistoricalCorpus.registryFor [GeneralPrinciple.article1,EthnicRelations.article4,PrivateProperty.article13,StateEnterprise.article16,LaborAndEmployment.article42]).toOption
  let selected ← (db.atEdition (LaborAndEmployment.article42.key `laborRights) e).toOption
  let country := (← (query selected `laborRights.country).toOption).cursor
  let relay ← (country.resolve `stateNature.prcTerm).toOption
  let .error .missingEvidence := relay.origin.resolve `preamble.paragraph5.sentence1.prcTerm | none
  return country.objectId.toOption.isNone

#guard HistoricalCorpus.supportedEditions.all fun e => exactCountrySourceMissing e == some true

private def inputs42WithoutSocialism := [CnLaw.Semantics.Constitution.Preamble.Paragraph05.preamble,
  GeneralPrinciple.article1,EthnicRelations.article4,PrivateProperty.article13,
  StateEnterprise.article16,LaborAndEmployment.article42]
private def registry42 := (HistoricalCorpus.registryFor
  (CnLaw.Semantics.Constitution.Preamble.Paragraph06.preamble :: inputs42WithoutSocialism)).toOption

private def exactSocialismSource42 (e : Edition) : Option Bool := do
  let missing ← (HistoricalCorpus.registryFor inputs42WithoutSocialism).toOption
  let nature ← (missing.atEdition (GeneralPrinciple.article1.key `stateNature) e).toOption
  let ideology := (← (query nature `stateNature.ideology).toOption).cursor
  let .error .missingEvidence := ideology.resolve `preamble.paragraph6.sentence1.socialismTerm | none
  guard (ideology.objectId.toOption.isNone)
  let selected ← (missing.atEdition (article42.key `promoteAndReward) e).toOption
  let actual := (← (query selected `promoteAndReward.socialism).toOption).cursor
  guard (actual.objectId.toOption.isNone)
  let db ← registry42
  let nature ← (db.atEdition (GeneralPrinciple.article1.key `stateNature) e).toOption
  let ideology := (← (query nature `stateNature.ideology).toOption).cursor
  let original ← (ideology.resolve `preamble.paragraph6.sentence1.socialismTerm).toOption
  let first ← (db.atEdition (Preamble.Paragraph06.preamble.key `paragraph6.sentence1) e).toOption
  let term ← (first.term `paragraph6.sentence1.socialismTerm).toOption
  let selected ← (db.atEdition (article42.key `promoteAndReward) e).toOption
  let actual := (← (query selected `promoteAndReward.socialism).toOption).cursor
  return original.targetKey == first.record.site.identity && original.target.record.site == first.record.site &&
    original.origin.id == term.origin.id && original.target.ref == nature.ref &&
    term.spelling == "社会主义" && actual.objectId.toOption == some ⟨"cn.constitution.socialism"⟩

#guard HistoricalCorpus.supportedEditions.all fun e => exactSocialismSource42 e == some true
namespace SelectedScope42
open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Semantics.Constitution
open LaborAndEmployment

private def states : List FactStatus := [.established,.negated,.undetermined]

private def check42 (epoch : Edition) : Option Bool := do
  let db ← (HistoricalCorpus.registryFor [article42]).toOption
  let s ← (db.atEdition (article42.key `promoteAndReward) epoch).toOption
  let region ← (query s `promoteAndReward.rewardClause).toOption
  let endpoint ← (query s `promoteAndReward.reward).toOption
  guard (endpoint.cursor.modality == some .other)
  let plan ← (interpret region).toOption
  guard (plan.inputs == [`promoteAndReward.modelWorker, `promoteAndReward.advancedWorker])
  guard (states.all fun a => states.all fun b =>
    plan.evaluate (fun key =>
      if key == `promoteAndReward.modelWorker then a else
      if key == `promoteAndReward.advancedWorker then b else
      .undetermined) == a.or b)

  let target ← region.cursor.role .obj
  guard (target.id == (← (query s `promoteAndReward.recipients).toOption).id)
  let subject := (← (query s `promoteAndReward.stateActor).toOption).cursor
  guard (subject.id < region.node.start && (query s `promoteAndReward.encourage).toOption.any
    (fun sibling => sibling.id < region.node.start))
  return true
#guard HistoricalCorpus.supportedEditions.all fun e => check42 e == some true
end SelectedScope42

open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.Tests

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.LaborAndEmployment
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.StateEnterprise

private def sentences := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article42] article42).getD []
#guard sentences.length == 42
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "3")).length == 24

private def worker42 : ObjectId := ⟨"worker"⟩
private def firm42 : ObjectId := ⟨"employer"⟩
private def event42 : ObjectId := ⟨"event"⟩
private def fact42 (b : Bool) : FactStatus := if b then .established else .undetermined
private def evidenceStates : List FactStatus := [.established, .negated, .undetermined]
private def statuses : List FactStatus := [.established, .negated, .undetermined]

private def laborPositions {db : Registry Edition} {k : ProvisionId} (s : Selected db k) :
    Option (List (Position s)) := do
  let root ← loc s `laborRights
  let positions ← root.ascriptions
  let [r,d] := positions | none
  let [content] := r.modifiers | none
  let [labor,_] ← content.children | none
  guard (r.holder.id == d.holder.id && d.modifiers.map (·.id) == [content.id] &&
    content.node.row.grammar.dependency == some .acl &&
    labor.id == (← loc s `laborRights.labor).id && idAt labor == some ⟨"cn.constitution.art42.labor"⟩)
  return positions

private def laborResults (e : Edition) (who : ObjectId) (scope citizen : FactStatus) :
    Option (FactStatus × List (NKind × List FactStatus)) := do
  let db ← registry42
  let s ← (db.atEdition (article42.key `laborRights) e).toOption
  let root ← (query s `laborRights).toOption
  let positions ← laborPositions s
  let holder := (← positions.head?).holder
  let country ← idAt (← holder.role .nmod)
  let role ← idAt holder
  let observed : FactKey ObjectId := ⟨s.record.site,holder.id,event42,
    .membership worker42 ⟨"cn-prc"⟩ ⟨"cn.constitution.citizen"⟩⟩
  let wanted : FactKey ObjectId := ⟨s.record.site,holder.id,event42,.membership who country role⟩
  let plan ← (interpret root).toOption
  let due ← ScopeEvidence.observe plan scope [(`laborRights.workerCitizen,wanted.read [(observed,citizen)])]
  let demand := fun (pos : Position s) (person : ObjectId) =>
    (⟨s.record.site,pos.nominal.id,event42,
      .performance person ⟨"cn.constitution.art42.labor"⟩ (.object person)⟩ : FactKey ObjectId)
  let [right] := positions.filter (·.kind == .right) | none
  return (due,positions.map fun pos =>
    (pos.kind,[(demand pos who).read [(demand right worker42,.established)]]))

private def laborScope (scope citizen : FactStatus) :=
  (laborResults .amended2018 worker42 scope citizen).map (·.1)
#guard HistoricalCorpus.supportedEditions.all fun e => (laborResults e worker42 .established .established).any
  (fun (_,rows) => rows.map (·.1) == [.right,.duty])
#guard HistoricalCorpus.supportedEditions.all fun e => (do
  let db ← registry42
  let s ← (db.atEdition (article42.key `laborRights) e).toOption
  let term ← (s.term `laborRights.laborTerm).toOption
  return (← laborPositions s).all fun r => r.modifiers.any fun c =>
    c.node.start ≤ term.origin.id && term.origin.id ≤ c.id : Option Bool) == some true
#guard HistoricalCorpus.supportedEditions.all fun e => (do
  let db ← registry42
  let s ← (db.atEdition (article42.key `laborRights) e).toOption
  return ((← laborPositions s).flatMap (fun p => p.modifiers.map (·.id))).eraseDups.length == 1
  : Option Bool) == some true
#guard laborScope .established .established == some .established
#guard laborScope .established .undetermined == some .undetermined
#guard statuses.all fun scope => statuses.all fun citizen =>
  laborResults .amended2018 worker42 scope citizen ==
    some (scope.and citizen,[(.right,[.established]),(.duty,[.undetermined])])

private structure Measures where
  state : ObjectId
  actions : List (ObjectId × ObjectId × ObjectId)
  raise : ObjectId
  targets : List ObjectId
  develop : ObjectId
  production : ObjectId
  basis : ObjectId
  condition : CompiledCondition Facts

private def measures (e : Edition) : Option Measures := do
  let db ← registry42
  let s ← (db.atEdition (article42.key `employmentMeasures) e).toOption
  let raised ← (← loc s `employmentMeasures.raise).predication.toOption
  let branches ← [`employmentMeasures.create,`employmentMeasures.strengthen,`employmentMeasures.improve].mapM fun n => do
    let p ← (← loc s n).predication.toOption
    let [scope] := p.distributed | none
    let (_,channel) ← scope.adposition .obl
    let [det,method] ← channel.children | none
    guard (p.modality == some .duty && p.subject.id == raised.subject.id &&
      (← det.binding).meaning == some (.quantifier .universal))
    return (← idAt p.predicate,← idAt p.object,← idAt method)
  let qualified ← (query s `employmentMeasures.qualifiedImprovement).toOption
  let adverb ← qualified.cursor.role .advmod
  let noun ← adverb.role .obl
  let [verb,object,_] ← (← noun.role .acl).children | none
  let plan ← (interpret qualified).toOption
  guard (plan.inputs == [`employmentMeasures.productionBasis] && raised.modality == some .duty &&
    object.node.row.grammar.dependency == some .obj)
  return ⟨← idAt raised.subject,branches,← idAt raised.predicate,← (pieces raised.object).mapM idAt,
    ← idAt verb,← idAt object,← idAt noun,plan⟩

private def baseTargets42 := ((measures .amended2018).map fun m => m.actions.map (·.2.1)).getD []
private def improvementTargets42 := ((measures .amended2018).map (·.targets)).getD []
private def activation (args : FactStatus × (ObjectId → FactStatus)) :=
  ((measures .amended2018).map fun m => args.1.and (args.2 m.state)).getD FactStatus.undetermined
private def raisedDue (args : FactStatus × (ObjectId → FactStatus) × (ObjectId → FactStatus)) :=
  ((measures .amended2018).map fun m =>
    FactStatus.all [args.1,args.2.1 m.state,m.condition.evaluate (fun _ => args.2.2 m.basis)]).getD .undetermined
private def state (id : ObjectId) : FactStatus :=
  if id == (⟨"cn-prc"⟩ : ObjectId) then .established else .negated
-- Identifying a particular implementing institution is not evidence
-- that this norm names that institution as its subject.
#guard activation (.established, fun who =>
  if who == (⟨"fixture.implementingBody"⟩ : ObjectId) then .established else .undetermined) == .undetermined
#guard activation (.established, fun who =>
  .ofBool (who == (⟨"cn-prc"⟩ : ObjectId))) == .established
#guard baseTargets42.length == 3
#guard improvementTargets42.length == 2
#guard improvementTargets42.all (fun o => !(baseTargets42.contains o))
#guard activation (.established, state) == .established
#guard raisedDue (.established, state, fun _ => .negated) == .negated
#guard raisedDue (.established, state, fun _ => .undetermined) == .undetermined
#guard raisedDue (.established, state, fun id =>
  if id == (⟨"cn.constitution.art42.productionBasis"⟩ : ObjectId) then .established else .negated) == .established

private def methodStatus (target : ObjectId) (observe : ObjectId → ObjectId → FactStatus) : FactStatus :=

  match ((measures .amended2018).map fun m => m.actions.filter (·.2.1 == target)) with
  | some [(_,_,channel)] => observe target channel
  | _ => .undetermined
private def measuresAt42 (event : ObjectId) (scope : FactStatus) (actor : ObjectId → FactStatus)
    (observe : ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) :
    List (ObjectId × FactStatus × FactStatus) :=

  ((measures .amended2018).map fun m => m.actions.map fun (action,obj,method) =>
    (obj,scope.and (actor m.state),observe event m.state action obj method)).getD []
private def improvementAt42 (event : ObjectId) (scope : FactStatus) (actor : ObjectId → FactStatus)
    (foundation : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
    (performance : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) :
    List (ObjectId × FactStatus × FactStatus) :=

  ((measures .amended2018).map fun m =>
    let due := raisedDue (scope,actor,foundation event m.develop m.production)
    m.targets.map fun obj => (obj,due,performance event m.state m.raise obj)).getD []
#guard baseTargets42.all (fun target => evidenceStates.all (fun status =>
  methodStatus target (fun object channel =>
    if object == target && channel == (⟨"cn.constitution.art42.channels"⟩ : ObjectId) then status else .negated) == status))

#guard evidenceStates.all fun actor => evidenceStates.all fun basis =>
  raisedDue (.established,(fun who => if who == (⟨"cn-prc"⟩ : ObjectId) then actor else .negated),
    fun key => if key == (⟨"cn.constitution.art42.productionBasis"⟩ : ObjectId) then basis else .negated) == actor.and basis
#guard HistoricalCorpus.supportedEditions.all fun e => (do
  let db ← registry42
  let s ← (db.atEdition (article42.key `employmentMeasures) e).toOption
  let base ← loc s `employmentMeasures.unconditionalMeasures
  let basis ← loc s `employmentMeasures.productionBasis
  return base.id < basis.node.start && !(← base.children).any (fun c =>
    c.node.row.input == some `employmentMeasures.productionBasis) : Option Bool) == some true
#guard baseTargets42.all (fun target => methodStatus target
  (fun _ channel => if channel == (⟨"cn.constitution.art42.channels"⟩ : ObjectId) then .negated else .established) == .negated)
#guard improvementTargets42.all fun target =>
  methodStatus target (fun _ _ => .established) == .undetermined
open CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution

private def employmentDistribution42 (e : Edition) : Bool := (show Option Bool from do
  let db ← (HistoricalCorpus.registryFor [article42]).toOption
  let s ← (db.atEdition (article42.key `employmentMeasures) e).toOption
  let acts ← ([`employmentMeasures.create,`employmentMeasures.strengthen,`employmentMeasures.improve] : List Lean.Name).mapM
    (fun name => (query s name).toOption.map Hit.cursor)
  let frames ← acts.mapM fun c => c.predication.toOption
  let targetLabels ← frames.mapM fun form => form.predicate.parent?.map Cursor.spelling
  let scope ← (← frames.head?).distributed.head?
  let raiseAction := (← (query s `employmentMeasures.raise).toOption).cursor
  let raised ← raiseAction.predication.toOption
  return targetLabels == ["创造劳动就业条件","加强劳动保护","改善劳动条件"] &&
    scope.spelling == "通过各种途径" &&
    frames.all (fun frame => frame.modality == some .duty &&
      frame.distributed.map (·.id) == [scope.id] && frame.subject.id == raised.subject.id) &&
    !raised.distributed.any (·.id == scope.id)
  ).getD false

#guard HistoricalCorpus.supportedEditions.all employmentDistribution42

#guard HistoricalCorpus.supportedEditions.all fun e => (measures e).any fun r =>
  r.actions.length == 3 && r.actions.all (fun (_,_,m) => m == (⟨"cn.constitution.art42.channels"⟩ : ObjectId))

private def capacityFor (person : ObjectId) (scope : FactStatus)
    (member : ObjectId → ObjectId → FactStatus)
    (observed : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) : FactStatus :=
  (show Option FactStatus from do
    let db ← registry42
    let s ← (db.atEdition (article42.key `capableLabor) .amended2018).toOption
    let root ← loc s `capableLabor
    let obj ← root.role .obj
    let [citizens,_] ← (← obj.role .nmod).children | none
    let [det,clause,holder] ← citizens.children | none
    let [verb,ability,_] ← clause.children | none
    let labor ← idAt (← ability.role .nmod)
    guard (labor == (← idAt (← root.role .nsubj)) &&
      (← det.binding).meaning == some (.quantifier .universal) &&
      (← loc s `capableLabor.capacityModality).modality == some .duty &&
      clause.node.row.grammar.dependency == some .acl && ability.node.row.grammar.dependency == some .obj)
    return FactStatus.all [scope,member person (← idAt holder),
      observed person (← idAt verb) labor (← idAt ability)]).getD .undetermined
private def capable (f : FactStatus) :=
  capacityFor worker42 .established (fun _ _ => .established) (fun _ _ _ _ => f)
#guard capable .negated == .negated
#guard capable .undetermined == .undetermined
#guard capable .established == .established

private structure Job where
  site : Site
  occurrence : Nat
  nature : ObjectId
  enterprise : ObjectId
  collective : ObjectId
  worker : ObjectId
  action : ObjectId
  labor : ObjectId
  attitude : ObjectId
  state : ObjectId
  master : ObjectId

private def jobAt (e : Edition) : Option Job := do
  let db ← registry42
  let s ← (db.atEdition (article42.key `conductAtWork) e).toOption
  let p ← (← loc s `conductAtWork.treat).predication.toOption
  let [classes,_] ← (← p.subject.role .nmod).children | none
  let [enterprise,collective] := pieces classes | none
  let [nature,category] ← enterprise.children | none
  let [_,organization] ← collective.children | none
  let old := e == .enacted1982 || e == .amended1988
  let selected := if old then `conductAtWork.earlier else `conductAtWork.later
  let rejected := if old then `conductAtWork.later else `conductAtWork.earlier
  let [.exported name] := enterprise.node.row.grammar.references | none
  let citation ← (enterprise.resolve name).toOption
  guard (citation.target.edition == e && citation.term ==
    (if old then `operateAutonomously.stateRunTerm else `operateAutonomously.stateOwnedTerm) &&
    enterprise.id == (← loc s selected).id && (loc s rejected).isNone &&
    nature.node.row.grammar.dependency == some .amod && classes.node.row.group == some .any)
  let [each,_,prep,_,_] ← (← p.predicate.parent?).children | none
  let (_,attitude) ← prep.adposition .obl
  let [country,master,_] ← (← attitude.role .nmod).children | none
  let [self,_] ← (← p.object.role .nmod).children | none
  guard (p.modality == some .duty && (← each.binding).meaning == some (.quantifier .universal) &&
    (← self.binding).meaning == some (.referentConstraint (.sameFromDependency .nsubj)))
  return ⟨s.record.site,p.subject.id,← idAt nature,← idAt category,← idAt organization,← idAt p.subject,← idAt p.predicate,
    ← idAt p.object,← idAt attitude,← idAt country,← idAt master⟩

private def employerAt (edition : Edition) (run owned collective : FactStatus) : Bool :=
  let expected := if edition == .enacted1982 || edition == .amended1988 then run else owned

  (jobAt edition).any fun job =>
    let category := if job.enterprise != (⟨"cn.constitution.art16.enterpriseCategory"⟩ : ObjectId) then .negated
      else if job.nature == (⟨"cn.constitution.art16.stateRunEnterprise"⟩ : ObjectId) then run
      else if job.nature == (⟨"cn.constitution.art16.stateOwnedEnterprise"⟩ : ObjectId) then owned else .negated
    category.or (if job.collective == (⟨"cn.constitution.art42.collectiveOrganization"⟩ : ObjectId) then collective else .negated) ==
      expected.or collective
#guard ([.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018] : List Edition).all
  (fun e => statuses.all fun run => statuses.all fun owned =>
    statuses.all fun collective => employerAt e run owned collective)

private def volunteer (e : Edition) (scope activity : FactStatus) : Option FactStatus := do
  let db ← registry42
  let s ← (db.atEdition (article42.key `promoteVolunteering) e).toOption
  let root ← (query s `promoteVolunteering).toOption
  guard ((← loc s `promoteVolunteering.encouragement).modality == some .other &&
    idAt (← loc s `promoteVolunteering.participate) != some (⟨"cn.constitution.art42.labor"⟩ : ObjectId) &&
    idAt (← loc s `promoteVolunteering.volunteerLabor) == some (⟨"cn.constitution.art42.labor"⟩ : ObjectId))
  let plan ← (interpret root).toOption
  ScopeEvidence.observe plan scope [(`promoteVolunteering.stateActor,state (← idAt (← root.cursor.role .nsubj))),
    (`promoteVolunteering.voluntaryCharacter,activity)]

#guard HistoricalCorpus.supportedEditions.all fun e => (volunteer e .established .established).isSome
#guard HistoricalCorpus.supportedEditions.all fun e =>
  (laborResults e worker42 .established .established).isSome &&
  volunteer e .established .negated == some .negated

private def competitionAt (e : Edition) (actor : ObjectId → FactStatus) : Option (FactStatus × ObjectId) := do
  let db ← registry42
  let s ← (db.atEdition (article42.key `promoteAndReward) e).toOption
  let p ← (← loc s `promoteAndReward.encourage).predication.toOption
  let [ideology,labor,contest] ← p.object.children | none
  guard (p.modality == some .other && (← [ideology,labor].mapM idAt) ==
    [(⟨"cn.constitution.socialism"⟩ : ObjectId),(⟨"cn.constitution.art42.labor"⟩ : ObjectId)] &&
    [ideology,labor].all (·.node.row.grammar.dependency == some .nmod))
  return (actor (← idAt p.subject),← idAt contest)
#guard (competitionAt .amended2018 state).any (·.1 == .established)
#guard (competitionAt .amended2018 state).any (·.2 == (⟨"cn.constitution.art42.competition"⟩ : ObjectId))
#guard HistoricalCorpus.supportedEditions.all fun e => evidenceStates.all fun status =>
  competitionAt e (fun id => if id == (⟨"cn-prc"⟩ : ObjectId) then status else .undetermined) ==
    some (status,(⟨"cn.constitution.art42.competition"⟩ : ObjectId))
#guard evidenceStates.all fun scope => evidenceStates.all fun activity =>
  volunteer .amended2018 scope activity == some (scope.and activity)

#guard (ScopeEvidence.conditions article42 `promoteAndReward `promoteAndReward.rewardClause).any
  fun plan => FactStatus.negated.and (plan.evaluate (fun _ => .established)) == .negated
#guard raisedDue (.established, (fun _ => .negated), fun _ => .established) == .negated
private def nativeTraining42 (scope : FactStatus) (actor : ObjectId → FactStatus)
    (classify : ObjectId → FactStatus) (observe : ObjectId → ObjectId → FactStatus) : FactStatus :=

  (show Option FactStatus from do
    let db ← registry42
    let s ← (db.atEdition (article42.key `preEmploymentTraining) .amended2018).toOption
    let p ← (← loc s `preEmploymentTraining.trainingDuty).predication.toOption
    guard (p.modality == some .duty)
    let (_,person) ← (← (← p.predicate.parent?).role .obl).adposition .obl
    let phase ← idAt (← person.role .nmod)
    let need ← idAt (← p.object.role .amod)
    let training ← idAt p.object
    return FactStatus.all [scope,actor (← idAt p.subject),classify (← idAt person),
      observe training phase,observe training need]).getD .undetermined
#guard nativeTraining42 .established state (fun _ => .undetermined) (fun _ _ => .established) == .undetermined
#guard nativeTraining42 .established state (fun _ => .established) (fun _ _ => .established) == .established
#guard nativeTraining42 .established state (fun _ => .established) (fun _ k =>
  if k == (⟨"cn.constitution.art42.beforeEmployment"⟩ : ObjectId) then .negated else .established) == .negated
#guard nativeTraining42 .established state (fun _ => .established) (fun _ k =>
  if k == (⟨"cn.constitution.art42.necessary"⟩ : ObjectId) then .undetermined else .established) == .undetermined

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

#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article42] article42 (fun site index =>
  if site.source.provision.paragraph == "1" then (CnLaw.Semantics.Constitution.Tests.Sources.Geometry.ofIndex index).any fun geo =>
    site.source.quotation.endsWith "。" &&
    geo.positions.any (fun modifier =>
      geo.text modifier == "劳动的" && modifier.parent.isSome &&
      geo.positions.any (fun group =>
        geo.text group == "权利和义务" && group.parent == modifier.parent &&
        ["权利", "义务"].all (fun term => geo.positions.any fun member =>
          geo.text member == term && member.parent == some group.id)))
  else true)).isSome

#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article42] article42 (fun site index =>
  if site.source.provision.paragraph == "2" then (CnLaw.Semantics.Constitution.Tests.Sources.Geometry.ofIndex index).any fun geo =>
    geo.positions.any fun foundation =>
      geo.text foundation == "在发展生产的基础上" &&
      geo.positions.any (fun increase =>
        geo.text increase == "提高劳动报酬和福利待遇" &&
        increase.parent == foundation.parent)
  else true)).isSome

#print axioms jobAt

#guard ([.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018] : List Edition).all
  (fun e => (editionFamily.reference? e).any fun ref =>
    let workforce := sentences.filter (fun row => row.source.provision.edition == ref.key &&
      row.source.quotation.endsWith "态度对待自己的劳动。")
    let expected := if e == .enacted1982 || e == .amended1988 then "国营企业" else "国有企业"
    workforce.length == 1 && workforce.all (fun row => row.source.quotation.startsWith expected))

private def laborExport : Option (Nat × Nat × Bool) := do
  let db ← (HistoricalCorpus.registryFor [article42]).toOption
  let s ← (db.atEdition (article42.key `laborRights) .amended2018).toOption
  let term ← (s.term `laborRights.laborTerm).toOption
  let leaf ← loc s `laborRights.labor
  return (term.origin.id,leaf.id,(← term.origin.identity) == (← leaf.identity))

private def equalExport : Bool :=
  laborExport.any fun (origin,leaf,same) => origin == leaf && same

example : equalExport = true := by decide +kernel

private def linksAt (e : Edition) : Option (List String) := do
  let db ← registry42
  let s ← (db.atEdition (article42.key `laborRights) e).toOption
  let term ← (s.term `laborRights.laborTerm).toOption
  let employment ← (db.atEdition (article42.key `employmentMeasures) e).toOption
  let training ← (db.atEdition (article42.key `preEmploymentTraining) e).toOption
  let create ← (← loc employment `employmentMeasures.create).predication.toOption
  let [labor,_,_] ← create.object.children | none
  let [.exported name] := labor.node.row.grammar.references | none
  let citation ← (labor.resolve name).toOption
  let job ← loc training `preEmploymentTraining.trainingEmployment
  let [.exported work] := job.node.row.grammar.references | none
  let employmentTerm ← (job.resolve work).toOption
  guard (citation.term == `laborRights.laborTerm && citation.target.edition == e &&
    citation.origin.id == term.origin.id && employmentTerm.term == `employmentMeasures.employmentTerm &&
    employmentTerm.target.edition == e && (← idAt labor) == (← idAt term.origin))
  return [term.spelling,labor.spelling,job.spelling]
#guard HistoricalCorpus.supportedEditions.all fun e => (linksAt e).bind List.head? == some "劳动"
#guard HistoricalCorpus.supportedEditions.all fun e => (linksAt e).any fun xs => xs[1]? == some "劳动"
-- The redundant literal explanation was removed from the author source.
-- Check the actual generated review of the same typed labor reference instead.
private def laborReuseFacts42 {db : Registry Edition} {key : ProvisionId}
    (s : Selected db key) (labor : Nat) : Option (List Lean.Json) := do
  let row ← (CnLawNormVerify.ReviewSyntaxFacts.reviewRow s).toOption
  let source ← (row.getObjVal? "source").toOption
  guard ((source.getObjValAs? String "identity").toOption == some s.record.site.identity.key &&
    (source.getObjValAs? String "edition").toOption == some s.ref.key &&
    (source.getObjValAs? String "quotation").toOption == some s.record.site.source.quotation)
  let bundle ← (row.getObjVal? "grammarReview").toOption
  let facts ← (bundle.getObjVal? "facts").toOption
  let rows ← facts.getArr?.toOption
  return rows.toList.filter fun fact =>
    (fact.getObjValAs? String "kind").toOption == some "termReuse" &&
    (fact.getObjValAs? Nat "nodeId").toOption == some labor

private def laborReview42 (e : Edition) : Option Bool := do
  let db ← registry42
  let sourceKey := article42.key `laborRights
  let citingKey := article42.key `employmentMeasures
  let s ← (db.atEdition sourceKey e).toOption
  let term ← (s.term `laborRights.laborTerm).toOption
  let employment ← (db.atEdition citingKey e).toOption
  let create ← (← loc employment `employmentMeasures.create).predication.toOption
  let [labor,_,_] ← create.object.children | none
  let copied ← (labor.resolve `laborRights.laborTerm).toOption
  let [fact] ← laborReuseFacts42 employment labor.id | none
  let reuse ← (fact.getObjVal? "reuse").toOption
  let span ← (reuse.getObjVal? "originSpan").toOption
  let registered ← s.record.site.source.provision.registeredKey?
  guard (labor.spelling == "劳动" && labor.node.row.grammar.dependency == some .nmod &&
    labor.node.start ≥ create.object.node.start && labor.id ≤ create.object.id &&
    (reuse.getObjValAs? String "termId").toOption == some "laborRights.laborTerm" &&
    (reuse.getObjValAs? String "term").toOption == some term.spelling &&
    (reuse.getObjValAs? String "registeredSource").toOption == some registered &&
    (reuse.getObjValAs? String "identity").toOption == some sourceKey.key &&
    (reuse.getObjValAs? String "quotation").toOption == some s.record.site.source.quotation &&
    (reuse.getObjValAs? Nat "originNode").toOption == some term.origin.id &&
    (span.getObjValAs? Nat "first").toOption == some term.origin.node.first &&
    (span.getObjValAs? Nat "stop").toOption == some term.origin.node.stop &&
    copied.origin.id == term.origin.id && copied.target.record.site == s.record.site &&
    copied.target.ref == employment.ref)
  -- Retain the genuine citing tree but remove the registered term target,
  -- or redirect it to a different real sentence without that term.
  let missingTargets (key : ProvisionId) (edition : Edition) (name : Lean.Name) :
      List (ProvisionId × Lean.Name) :=
    if key == citingKey && name == `laborRights.laborTerm then [] else db.targets key edition name
  let wrongTargets (key : ProvisionId) (edition : Edition) (name : Lean.Name) :
      List (ProvisionId × Lean.Name) :=
    if key == citingKey && name == `laborRights.laborTerm then
      [(article42.key `preEmploymentTraining,`laborRights.laborTerm)]
    else db.targets key edition name
  let missing : Registry Edition := {db with targets := missingTargets}
  let wrong : Registry Edition := {db with targets := wrongTargets}
  for altered in [missing,wrong] do
    let selected ← (altered.atEdition citingKey e).toOption
    let leaf ← Cursor.at? selected labor.id
    guard (selected.record.site == employment.record.site && leaf.spelling == labor.spelling &&
      !(leaf.resolve `laborRights.laborTerm).isOk)
    let facts ← laborReuseFacts42 selected leaf.id
    guard facts.isEmpty
  return true
#guard HistoricalCorpus.supportedEditions.all fun e => laborReview42 e == some true
#guard HistoricalCorpus.supportedEditions.all fun e => linksAt e == some ["劳动","劳动","就业"]
#guard HistoricalCorpus.supportedEditions.all fun e => (linksAt e).bind List.getLast? == some "就业"

private def targets42 : List ObjectId :=
  [⟨"cn.constitution.art42.employmentConditions"⟩, ⟨"cn.constitution.art42.laborProtection"⟩,
   ⟨"cn.constitution.art42.workingConditions"⟩]
private def benefits42 : List ObjectId :=
  [⟨"cn.constitution.art42.remuneration"⟩, ⟨"cn.constitution.art42.benefits"⟩]
#guard baseTargets42 == targets42 && improvementTargets42 == benefits42
#guard benefits42.all fun o => methodStatus o (fun _ _ => .established) == .undetermined
#guard national1[0]!.kind == .right

#guard laborResults .amended2018 worker42 .established .established ==
  some (.established,[(.right,[.established]),(.duty,[.undetermined])])
#guard laborResults .amended2018 firm42 .established .established ==
  some (.undetermined,[(.right,[.undetermined]),(.duty,[.undetermined])])
#guard HistoricalCorpus.supportedEditions.all fun e => (do
  let db ← registry42
  let s ← (db.atEdition (article42.key `laborRights) e).toOption
  let acl ← (← loc s `laborRights.labor).parent?
  changedLabel acl (fun g => {g with dependency := some .nmod})
    (fun edited => some (laborPositions edited).isSome) : Option Bool) == some true
#guard capacityFor worker42 .established (fun _ _ => .established)
  (fun p a l k => fact42 (p == worker42 && a == (⟨"cn.constitution.art42.capacityPossession"⟩ : ObjectId) &&
    l == (⟨"cn.constitution.art42.labor"⟩ : ObjectId) &&
      k == (⟨"cn.constitution.art42.capacity"⟩ : ObjectId))) == .established
#guard capacityFor firm42 .established (fun _ _ => .established)
  (fun p _ _ _ => fact42 (p == worker42)) == .undetermined
#guard measuresAt42 event42 .established state
  (fun _ _ _ _ _ => .undetermined) ==
  targets42.map (fun o => (o, FactStatus.established, FactStatus.undetermined))
#guard measuresAt42 event42 .established state
  (fun e g a o c => fact42 (e == event42 && g == (⟨"cn-prc"⟩ : ObjectId) &&
    c == (⟨"cn.constitution.art42.channels"⟩ : ObjectId) && [((⟨"cn.constitution.art42.create"⟩ : ObjectId), targets42[0]),
      ((⟨"cn.constitution.art42.strengthen"⟩ : ObjectId), targets42[1]), ((⟨"cn.constitution.art42.improve"⟩ : ObjectId),
        targets42[2])].contains (a,o))) ==
  targets42.map (fun o => (o, FactStatus.established, FactStatus.established))
#guard statuses.all fun basis =>
  improvementAt42 event42 .established state
    (fun e a o k => if e == event42 && a == (⟨"cn.constitution.art42.developProduction"⟩ : ObjectId) &&
      o == (⟨"cn.constitution.art42.production"⟩ : ObjectId) &&
        k == (⟨"cn.constitution.art42.productionBasis"⟩ : ObjectId) then basis else .negated)
    (fun e g a o => fact42 (e == event42 && g == (⟨"cn-prc"⟩ : ObjectId) &&
      a == (⟨"cn.constitution.art42.raise"⟩ : ObjectId) && o == benefits42[0])) ==
    [(benefits42[0], basis, .established), (benefits42[1], basis, .undetermined)]

private def employment42 (e : Edition) : Bool :=
  let old := e == .enacted1982 || e == .amended1988

  (jobAt e).any fun job =>
    let nature := if old then (⟨"cn.constitution.art16.stateRunEnterprise"⟩ : ObjectId) else (⟨"cn.constitution.art16.stateOwnedEnterprise"⟩ : ObjectId)
    let check := fun (employer : ObjectId) =>
      let employment : FactKey ObjectId := ⟨job.site,job.occurrence,event42,.membership worker42 employer job.worker⟩
      let due := employment.read [({employment with role := .membership worker42 firm42 (⟨"cn.constitution.art42.worker"⟩ : ObjectId)},.established)]
      let enterprise := fact42 (employer == firm42 &&
        job.enterprise == (⟨"cn.constitution.art16.enterpriseCategory"⟩ : ObjectId) &&
        job.nature == nature)
      let performance := fact42 (job.labor == (⟨"cn.constitution.art42.labor"⟩ : ObjectId) &&
        job.action == (⟨"cn.constitution.art42.treat"⟩ : ObjectId) &&
        job.attitude == (⟨"cn.constitution.art42.attitude"⟩ : ObjectId) && job.state == (⟨"cn-prc"⟩ : ObjectId) &&
        job.master == (⟨"cn.constitution.art42.master"⟩ : ObjectId))
      (due.and enterprise,performance)
    check firm42 == (.established,.established) && (check event42).1 == .undetermined
#guard ([.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018] : List Edition).all
  employment42

#guard [Edition.enacted1982,.amended1988].all fun e => (jobAt e).any fun j =>
  j.enterprise == (⟨"cn.constitution.art16.enterpriseCategory"⟩ : ObjectId) &&
    j.nature == (⟨"cn.constitution.art16.stateRunEnterprise"⟩ : ObjectId)
#guard [Edition.amended1993,.amended1999,.amended2004,.amended2018].all fun e => (jobAt e).any fun j =>
  j.enterprise == (⟨"cn.constitution.art16.enterpriseCategory"⟩ : ObjectId) &&
    j.nature == (⟨"cn.constitution.art16.stateOwnedEnterprise"⟩ : ObjectId)
#guard (HistoricalCorpus.registryFor [CnLaw.Semantics.Constitution.Preamble.Paragraph05.preamble,article42, GeneralPrinciple.article1, EthnicRelations.article4]).toOption.any fun db =>
  HistoricalCorpus.supportedEditions.all fun e =>
    (db.atEdition (article42.key `promoteAndReward) e).toOption.any fun s =>
      (do
        let root := (← (Static.query s `promoteAndReward).toOption).cursor
        let actor ← (← (← root.role .nsubj).nominalHead.toOption).objectId.toOption
        let hit ← (Static.query s `promoteAndReward.rewardClause).toOption
        let plan ← (Static.interpret hit).toOption
        let recipients ← hit.cursor.role .obj
        let group ← recipients.coordination
        let people ← group.members.mapM fun c => c.objectId.toOption
        guard (actor.key == "cn-prc" && people.map (·.key) ==
          ["cn.constitution.art42.modelWorker","cn.constitution.art42.advancedWorker"])
        let check := fun (ev who : ObjectId) (received : FactStatus) =>
          let sameCase := ev == event42 && who == worker42
          let basis := plan.evaluate fun k =>
            if !sameCase then .undetermined else .ofBool (k == `promoteAndReward.modelWorker)
          (basis, if sameCase then received else FactStatus.undetermined)
        return statuses.all fun received =>
          check event42 worker42 received == (.established, received) &&
          check firm42 worker42 received == (.undetermined, .undetermined) &&
          check event42 firm42 received == (.undetermined, .undetermined)
      : Option Bool) == some true
#guard
  let check := fun p e => nativeTraining42 .established state
    (fun k => fact42 (p == worker42 && k == (⟨"cn.constitution.citizen"⟩ : ObjectId)))
    (fun what k => fact42 (e == event42 && p == worker42 &&
      what == (⟨"cn.constitution.art42.training"⟩ : ObjectId) &&
      [(⟨"cn.constitution.art42.beforeEmployment"⟩ : ObjectId),
        (⟨"cn.constitution.art42.necessary"⟩ : ObjectId)].contains k))
  check worker42 event42 == .established && check worker42 firm42 == .undetermined &&
    check firm42 event42 == .undetermined

#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article42] article42 (fun site index =>
  (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.childSpellings index).any fun groups =>
    let text := site.source.quotation
    if text.startsWith "国家通过" then
      groups.contains ["通过各种途径", "，", "创造劳动就业条件，加强劳动保护，改善劳动条件"] &&
      groups.contains ["并", "在发展生产的基础上", "，", "提高劳动报酬和福利待遇"]
    else if text.startsWith "劳动是" then groups.contains ["一切有劳动能力的公民的", "光荣", "职责"]
    else if text.endsWith "自己的劳动。" then
      let old := ["1982-12-04", "1988-04-12"].contains site.source.provision.edition
      groups.contains [if old then "国营企业" else "国有企业", "和", "城乡集体经济组织"] &&
      groups.contains ["自己的", "劳动"]
    else if text.contains "奖励" then groups.contains ["劳动模范", "和", "先进工作者"]
    else true
)).isSome

#guard HistoricalCorpus.supportedEditions.all fun e => (do
  let db ← registry42
  let s ← (db.atEdition (article42.key `preEmploymentTraining) e).toOption
  let p ← (← loc s `preEmploymentTraining.trainingDuty).predication.toOption
  let (_,person) ← (← (← p.predicate.parent?).role .obl).adposition .obl
  return p.modality == some .duty && idAt p.subject == some (⟨"cn-prc"⟩ : ObjectId) &&
    idAt person == some (⟨"cn.constitution.citizen"⟩ : ObjectId) &&
    idAt (← person.role .nmod) == some (⟨"cn.constitution.art42.beforeEmployment"⟩ : ObjectId) &&
    idAt p.object == some (⟨"cn.constitution.art42.training"⟩ : ObjectId) &&
    idAt (← p.object.role .amod) == some (⟨"cn.constitution.art42.necessary"⟩ : ObjectId) : Option Bool) == some true
end VerifiedRight42
CNLAW-END-TESTS -/
