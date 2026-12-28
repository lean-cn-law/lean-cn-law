import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«016-StateEnterprise»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«017-CollectiveEnterprise»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«006-EconomicSystem»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»

/-!
# 宪法总纲：教育事业、教育范围与普通话

区分国家发展教育的职责、教育对象及社会力量依法办教育的鼓励。
普及初等义务教育的规范不自动延伸到其他教育阶段；推广普通话不等于禁止其他语言。
-/
namespace CnLaw.Semantics.Constitution.Education

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature popularSovereignty)
open CnLaw.Semantics.Constitution.CollectiveEnterprise
open CnLaw.Semantics.Constitution.EconomicSystem (publicOwnershipFoundation)
open CnLaw.Semantics.Constitution.EthnicRelations

formalized_article article19
  retained_from .enacted1982
  where
  | S developEducation source 19 "1"  -- AI 层级原文：句子｜国家发展社会主义的教育事业，提高全国人民的科学文化水平。
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state =>
        { explanation := "两项职责共用主体，不指派某个具体机关。" }
    | VERB model modality : NKind := .duty  -- AI 层级原文：动词短语｜发展社会主义的教育事业，提高全国人民的科学文化水平
      | VERB  -- AI 层级原文：动词短语｜发展社会主义的教育事业
        | VERB "发展" =>
            model expansion : ObjectId := ⟨"cn.constitution.art19.educationDevelopment"⟩ =>
              { explanation := "以教育事业为对象的第一项国家职责。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜社会主义的教育事业
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜社会主义的
            | NOUN "社会主义" =>
                model socialistEducationCharacter := stateNature.ideology =>
                  { explanation := "说明教育事业的限定方式。" }
            | PART "的",
                { explanation := "将社会主义这一性质限定于教育事业。" }
          | NOUN  -- AI 层级原文：名词短语｜教育事业
            | NOUN "教育" .compound =>
                model educationDomain : ObjectId := ⟨"cn.constitution.art19.educationDomain"⟩ =>
                  { explanation := "中心概念限定为教育。" }
            | NOUN "事业" =>
                model education : ObjectId := ⟨"cn.constitution.art19.socialistEducation"⟩ =>
                  { explanation := "本款规定发展这一教育事业；下款具体教育措施另列。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜提高全国人民的科学文化水平
        | VERB "提高" =>
            model advanceLiteracy : ObjectId := ⟨"cn.constitution.art19.raiseLiteracy"⟩ =>
              { explanation := "以全国人民科学文化水平为对象的第二项职责。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜全国人民的科学文化水平
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜全国人民的
            | NOUN  -- AI 层级原文：名词短语｜全国人民
              | NOUN "全国" .nmod =>
                  model countrywide : ObjectId := ⟨"cn.constitution.art19.countrywide"⟩ =>
                    { explanation := "限定所称人民为全国范围，不限于某个教育阶段。" }
              | NOUN "人民" =>
                  use_term popularSovereignty.peopleTerm as people =>
                    { explanation := "提高科学文化水平面向全国人民，不仅是下文受教育的劳动者。" }
            | PART "的",
                { explanation := "科学文化水平的主体为全国人民。" }
          | NOUN  -- AI 层级原文：名词短语｜科学文化水平
            | NOUN "科学" .compound =>
                model scienceAspect : ObjectId := ⟨"cn.constitution.art19.scientificLiteracyAspect"⟩ =>
                  { explanation := "提高的是科学水平方面。" }
            | NOUN "文化" .compound =>
                model cultureAspect : ObjectId := ⟨"cn.constitution.art19.culturalLiteracyAspect"⟩ =>
                  { explanation := "文化方面不由科学方面的证据代替。" }
            | NOUN "水平" =>
                model literacy : ObjectId := ⟨"cn.constitution.art19.scientificCulturalLiteracy"⟩ =>
                  { explanation := "全民科学文化水平是提高的对象，不是已完成的指标或一个学历条件。" }
    | PUNCT "。"

  | S educationalStages source 19 "2"
    -- AI 层级原文：句子｜国家举办各种学校，普及初等义务教育，发展中等教育、职业教育和高等教育，并且发展学前教育。
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state => { explanation := "各教育阶段措施的共同主体。" }
    | VERB model modality : NKind := .duty  -- AI 层级原文：动词短语｜举办各种学校，普及初等义务教育，发展中等教育、职业教育和高等教育，并且发展学前教育
      | VERB  -- AI 层级原文：动词短语｜举办各种学校
        | VERB "举办" =>
            model runSchools : ObjectId := ⟨"cn.constitution.art19.runSchools"⟩ =>
              { explanation := "举办各种学校，无封闭的学校类型表。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜各种学校
          | DET "各种" .det =>
              model schoolKinds : CnLaw.LegalModel.ScopeQuantifier :=
                .universal =>
                  { explanation := "对适用的学校种类逐项考察，不限于某一类，也不在这里列出封闭名单。" }
          | NOUN "学校" =>
              model schools : ObjectId := ⟨"cn.constitution.art19.schools"⟩ =>
                { explanation := "「各种」不设封闭的学校种类清单。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜普及初等义务教育
        | VERB "普及" =>
            model universalize : ObjectId := ⟨"cn.constitution.art19.universalize"⟩ =>
              { explanation := "所普及者只有初等义务教育。" }
        | NOUN .obj export_term compulsoryPrimaryTerm  -- AI 层级原文：名词短语｜初等义务教育
          | ADJ "初等" .amod =>
              model primaryLevel : ObjectId := ⟨"cn.constitution.art19.primaryEducationalStage"⟩ =>
                { explanation := "限定普及所对应的阶段。" }
          | NOUN "义务" .compound =>
              model compulsoryCharacter : ObjectId := ⟨"cn.constitution.art19.compulsoryCharacter"⟩ =>
                { explanation := "并非所有初等教育名称都当然满足本项。" }
          | NOUN "教育" =>
              model compulsoryPrimary : ObjectId := ⟨"cn.constitution.art19.compulsoryPrimary"⟩ =>
                { explanation := "普及所指为初等义务教育，不能由此把以后各项都当作义务教育。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜发展中等教育、职业教育和高等教育
        | VERB "发展" =>
            model expandFurtherEducation : ObjectId := ⟨"cn.constitution.art19.expandFurtherEducation"⟩ =>
              { explanation := "同时支配中等、职业、高等教育。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜中等教育、职业教育和高等教育
          | NOUN export_term secondaryEducationTerm  -- AI 层级原文：名词短语｜中等教育
            | ADJ "中等" .amod =>
                model secondaryLevel : ObjectId := ⟨"cn.constitution.art19.secondaryEducationalStage"⟩ =>
                  { explanation := "不同于初等或高等。" }
            | NOUN "教育" =>
                model secondary : ObjectId := ⟨"cn.constitution.art19.secondaryEducation"⟩ =>
                  { explanation := "发展共有三类列举对象之一：中等教育。" }
          | PUNCT "、"
          | NOUN .conj export_term vocationalEducationTerm  -- AI 层级原文：名词短语｜职业教育
            | NOUN "职业" .nmod =>
                model vocationalNature : ObjectId := ⟨"cn.constitution.art19.vocationalEducationalKind"⟩ =>
                  { explanation := "这里按性质区分，不把职业教育强划到一个阶段。" }
            | NOUN "教育" =>
                model vocational : ObjectId := ⟨"cn.constitution.art19.vocationalEducation"⟩ =>
                  { explanation := "发展共有三类列举对象之一：职业教育。" }
          | CCONJ "和"
          | NOUN .conj export_term higherEducationTerm  -- AI 层级原文：名词短语｜高等教育
            | ADJ "高等" .amod =>
                model higherLevel : ObjectId := ⟨"cn.constitution.art19.higherEducationalStage"⟩ =>
                  { explanation := "与中等、职业并列列为发展对象。" }
            | NOUN "教育" =>
                model higher : ObjectId := ⟨"cn.constitution.art19.higherEducation"⟩ =>
                  { explanation := "发展共有三类列举对象之一：高等教育。" }
      | PUNCT "，"
      | CCONJ "并且", { explanation := "学前教育另由第二个发展支配，不能并入初等义务教育。" }
      | VERB .conj  -- AI 层级原文：动词短语｜发展学前教育
        | VERB "发展" =>
            model expandPreschool : ObjectId := ⟨"cn.constitution.art19.expandPreschool"⟩ =>
              { explanation := "并且另列发展学前教育。" }
        | NOUN .obj export_term preschoolEducationTerm  -- AI 层级原文：名词短语｜学前教育
          | ADJ "学前" .amod =>
              model preschoolLevel : ObjectId := ⟨"cn.constitution.art19.preschoolEducationalStage"⟩ =>
                { explanation := "单列学前，不能据此当作初等义务。" }
          | NOUN "教育" =>
              model preschool : ObjectId := ⟨"cn.constitution.art19.preschoolEducation"⟩ =>
                { explanation := "学前教育是另外明列的发展职责，并非初等义务教育。" }
    | PUNCT "。"

  | S widerEducation source 19 "3"
    -- AI 层级原文：句子｜国家发展各种教育设施，扫除文盲，对工人、农民、国家工作人员和其他劳动者进行政治、文化、科学、技术、业务的教育，鼓励自学成才。
    | NOUN "国家" => use_term protectionAndRelations.stateActorTerm as state =>
        { explanation := "四项政策的共同主体，不据此指定个案学校。" }
    | VERB
      -- AI 层级原文：动词短语｜发展各种教育设施，扫除文盲，对工人、农民、国家工作人员和其他劳动者进行政治、文化、科学、技术、业务的教育，鼓励自学成才
      | VERB  -- AI 层级原文：动词短语｜发展各种教育设施
        | VERB "发展" =>
            model expandFacilities : ObjectId := ⟨"cn.constitution.art19.expandFacilities"⟩ =>
              { explanation := "制定发展教育设施的职责，不要求受教育者先属于所列劳动类别。" }
        | NOUN  -- AI 层级原文：名词短语｜各种教育设施
          | DET "各种" =>
              model facilityKinds : CnLaw.LegalModel.ScopeQuantifier :=
                .universal =>
                  { explanation := "对适用的教育设施种类逐项考察，不限于某一类，也不在这里列出封闭名单。" }
          | NOUN "教育" =>
              model facilitiesPurpose := developEducation.educationDomain =>
                { explanation := "设施就是教育用途，非任意建筑。" }
          | NOUN "设施" =>
              model facilities : ObjectId := ⟨"cn.constitution.art19.educationFacilities"⟩ =>
                { explanation := "教育设施发展是一项独立职责，不限于后段列举的劳动者。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜扫除文盲
        | VERB "扫除" =>
            model removeIlliteracy : ObjectId := ⟨"cn.constitution.art19.removeIlliteracy"⟩ =>
              { explanation := "扫除文盲是职责，不由条文认定个人或群体识字情况。" }
        | NOUN "文盲" =>
            model illiteracy : ObjectId := ⟨"cn.constitution.art19.illiteracy"⟩ =>
              { explanation := "指要减少的不识字状态，不是扫除具有该状态的人。" }
      | PUNCT "，"
      | VERB .conj
        -- AI 层级原文：动词短语｜对工人、农民、国家工作人员和其他劳动者进行政治、文化、科学、技术、业务的教育
        | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜对工人、农民、国家工作人员和其他劳动者
          , { description := "四类对象仅限定「进行……的教育」；不要求同一人兼具各类身份。" }
          | ADP "对" =>
              model participants : (FactStatus × FactStatus × FactStatus × FactStatus → FactStatus) :=
                (fun (workers, peasants, stateStaff, otherWorkers) =>
                  workers.or (peasants.or (stateStaff.or otherWorkers))) =>
                { explanation := "限定受教对象，四类身份择一。" }
          | NOUN  -- AI 层级原文：名词短语｜工人、农民、国家工作人员和其他劳动者
            | NOUN "工人" =>
                model workers : ObjectId := ⟨"cn.constitution.art19.workers"⟩ =>
                  { explanation := "受教对象之一；不等同所有具体工人都具备同一资格。" }
            | PUNCT "、"
            | NOUN "农民" .conj =>
                model farmers : ObjectId := ⟨"cn.constitution.art19.farmers"⟩ =>
                  { explanation := "与工人并列，不限于工农联盟成员。" }
            | PUNCT "、"
            | NOUN .conj export_term stateWorkerTerm  -- AI 层级原文：名词短语｜国家工作人员
              | NOUN "国家" =>
                  model staffState := stateNature.subject =>
                    { explanation := "说明从属的国家工作，并非任意工作人员。" }
              | NOUN "工作" =>
                  model publicWork : ObjectId := ⟨"cn.constitution.art19.publicWork"⟩ =>
                    { explanation := "限定工作人员所从事的工作。" }
              | NOUN "人员" =>
                  model stateStaff : ObjectId := ⟨"cn.constitution.art19.stateStaff"⟩ =>
                    { explanation := "这个完整短语指国家工作人员。" }
            | CCONJ "和",
                { explanation := "四类受教对象择一，限定后面的教育。", value := .term widerEducation.participants }
            | NOUN .conj  -- AI 层级原文：名词短语｜其他劳动者
              | ADJ "其他" =>
                  model otherEmployment : ObjectId := ⟨"cn.constitution.art19.openWorkerCategory"⟩ =>
                    { explanation := "列举不封闭；仍须证成劳动者身份。" }
              | NOUN "劳动者" =>
                  model otherWorkers : ObjectId := ⟨"cn.constitution.art19.otherWorkers"⟩ =>
                    { explanation := "此外的劳动者；不把四项当作同时成立。" }
        | VERB "进行" =>
            model provideInstruction : ObjectId := ⟨"cn.constitution.art19.provideInstruction"⟩ =>
              { explanation := "支配下层五类教育内容。" }
        | NOUN  -- AI 层级原文：名词短语｜政治、文化、科学、技术、业务的教育
          | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜政治、文化、科学、技术、业务的
            | NOUN as subjects  -- AI 层级原文：名词短语｜政治、文化、科学、技术、业务
              | NOUN "政治" =>
                  model politics : ObjectId := ⟨"cn.constitution.art19.politics"⟩ =>
                    { explanation := "五项教育内容均由进行教育统领。" }
              | PUNCT "、"
              | NOUN "文化" .conj =>
                  model culture : ObjectId := ⟨"cn.constitution.art19.culture"⟩ =>
                    { explanation := "这里只标教育内容，不判定具体课程。" }
              | PUNCT "、"
              | NOUN "科学" .conj =>
                  model science : ObjectId := ⟨"cn.constitution.art19.science"⟩ =>
                    { explanation := "科学教育内容。" }
              | PUNCT "、"
              | NOUN "技术" .conj =>
                  model technology : ObjectId := ⟨"cn.constitution.art19.technology"⟩ =>
                    { explanation := "技术教育内容。" }
              | PUNCT "、"
              | NOUN "业务" .conj =>
                  model professionalSkills : ObjectId := ⟨"cn.constitution.art19.professionalSkills"⟩ =>
                    { explanation := "业务教育内容。" }
            | PART "的", { explanation := "前列五项共同修饰教育。", value := .term widerEducation.subjects }
          | NOUN "教育" =>
              model instruction : ObjectId := ⟨"cn.constitution.art19.instruction"⟩ =>
                { explanation := "此处是给予列明对象的教育，而非主持学校或发展设施。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜鼓励自学成才
        | VERB "鼓励" =>
            model encourageLearning : ObjectId := ⟨"cn.constitution.art19.encourageLearning"⟩ =>
              { explanation := "是鼓励，不规定每个人必须参与自学。" }
        | VERB  -- AI 层级原文：动词短语｜自学成才
          | VERB "自学" =>
              model learningMode : ObjectId := ⟨"cn.constitution.art19.selfDirectedMeans"⟩ =>
                { explanation := "鼓励的方式是自学，不另设法定资格。" }
          | VERB "成才" =>
              model selfStudy : ObjectId := ⟨"cn.constitution.art19.selfDirectedStudy"⟩ =>
                { explanation := "鼓励自学成才另成一项，不被前一项的教育对象倒挂限制。" }
      , { formalization := fun node =>
            model modality : NKind := .duty =>
            model programs :
              (FactStatus → (ObjectId → FactStatus) →
                List (ObjectId × FactStatus) × List (ObjectId × FactStatus)) :=
              (fun scope classify =>
                let participants := widerEducation.participants
                  (classify widerEducation.workers, classify widerEducation.farmers,
                   classify widerEducation.stateStaff, classify widerEducation.otherWorkers)
                ([(widerEducation.facilities, scope), (widerEducation.removeIlliteracy, scope),
                  (widerEducation.selfStudy, scope)],
                 widerEducation.subjects.map fun topic =>
                    (topic, scope.and participants))) =>
            model scopeByObject :
              (FactStatus → ObjectId → (ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → FactStatus) →
                List (ObjectId × FactStatus) × List (ObjectId × FactStatus)) :=
              (fun inScope who classify applies =>
                let scope := if who == widerEducation.state then inScope else .negated
                let (_, topics) := programs scope classify
                ([(widerEducation.facilities, scope.and (applies widerEducation.expandFacilities
                     widerEducation.facilities widerEducation.facilitiesPurpose)),
                  (widerEducation.removeIlliteracy, scope.and (applies widerEducation.removeIlliteracy
                     widerEducation.illiteracy widerEducation.illiteracy)),
                  (widerEducation.selfStudy, scope.and (applies widerEducation.encourageLearning
                     widerEducation.selfStudy widerEducation.learningMode))],
                 topics.map fun (topic, evidence) =>
                   (topic, evidence.and (applies widerEducation.provideInstruction widerEducation.instruction topic)))) =>
              node }
    | PUNCT "。"

  | S encourageSocialEducation source 19 "4"
    -- AI 层级原文：句子｜国家鼓励集体经济组织、国家企业事业组织和其他社会力量依照法律规定举办各种教育事业。
    | NOUN "国家" => use_term protectionAndRelations.stateActorTerm as state => { explanation := "本条的鼓励主体，不指定准入机关。" }
    | VERB  -- AI 层级原文：动词短语｜鼓励集体经济组织、国家企业事业组织和其他社会力量依照法律规定举办各种教育事业
      | VERB "鼓励" =>
          model encourage : ObjectId := ⟨"cn.constitution.art19.encourageLegalEducation"⟩ =>
            { explanation := "鼓励是政策规范效果，不能当作准入许可。" }
      | S model support := NKind.purpose  -- AI 层级原文：从句｜集体经济组织、国家企业事业组织和其他社会力量依照法律规定举办各种教育事业
        | NOUN .any model providerAlternative  -- AI 层级原文：名词短语｜集体经济组织、国家企业事业组织和其他社会力量
          | NOUN condition collectiveOrganization use_term economicAutonomy.collectiveOrganizationTerm  -- AI 层级原文：名词短语｜集体经济组织
            | ADJ "集体" =>
                model collectiveCharacter := economicAutonomy.collectiveCharacter =>
                  { explanation := "与第十七条同一集体性质。" }
            | NOUN "经济" =>
                model economicDomain := publicOwnershipFoundation.economicDomain =>
                  { explanation := "限定该组织属于经济领域。" }
            | NOUN "组织" =>
                model collectiveOrganization := economicAutonomy.organization =>
                  { explanation := "复用前条集体经济组织概念。" }
          | PUNCT "、"
          | NOUN .conj condition stateInstitution export_term stateEnterpriseInstitutionTerm  -- AI 层级原文：名词短语｜国家企业事业组织
            | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜国家
              | NOUN "国家" =>
                  model institutionalState := stateNature.subject =>
                    { explanation := "限定企业事业组织的国家关系，不等同于国家机关。" }
            | NOUN  -- AI 层级原文：名词短语｜企业事业组织
              | NOUN .adjunction as stateBodies  -- AI 层级原文：名词短语·修饰｜企业事业
                | NOUN "企业" =>
                    model enterpriseBranch : ObjectId := ⟨"cn.constitution.art19.educationEnterpriseOrganizer"⟩ =>
                      { explanation := "国家企业和国家事业组织的一个方面，与下项分开。" }
                | NOUN "事业" .conj =>
                    model institutionBranch : ObjectId := ⟨"cn.constitution.art19.educationInstitutionOrganizer"⟩ =>
                      { explanation := "另一类国家事业组织。" }
              | NOUN "组织" =>
                  model stateInstitution : ObjectId := ⟨"cn.constitution.art19.stateInstitution"⟩ =>
                    { explanation := "国家企业事业组织是第二类办学主体。" }
          | CCONJ "和", { explanation := "举办者按类别分别认定，符合其中一类即可。", value := .term encourageSocialEducation.providerAlternative.combinePair }
          | NOUN .conj condition otherSocial  -- AI 层级原文：名词短语｜其他社会力量
            | ADJ "其他" =>
                model otherCategory : ObjectId := ⟨"cn.constitution.art19.otherSocialEducationProviders"⟩ =>
                  { explanation := "前列之外仍可在有法律依据时被鼓励。" }
            | NOUN "社会" =>
                model socialScope : ObjectId := ⟨"cn.constitution.art19.socialScopeOfProviders"⟩ =>
                  { explanation := "限定其他办学力量的社会性。" }
            | NOUN "力量" =>
                model otherSocial : ObjectId := ⟨"cn.constitution.art19.otherSocial"⟩ =>
                  { explanation := "其他社会力量是开放类别，不凭本句认定办学资格。" }
        | VERB condition schoolLegalBasis  -- AI 层级原文：动词短语｜依照法律规定举办各种教育事业
          | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜依照法律规定
            | ADP "依照",
                { explanation := "按法律规定查举办行为。三类主体均在此范围之内。", value := .term encourageSocialEducation.schoolLegalBasis }
            | NOUN  -- AI 层级原文：名词短语｜法律规定
              | NOUN "法律" =>
                  model statute : ObjectId := ⟨"cn.constitution.art19.educationProviderStatute"⟩ =>
                    { explanation := "鼓励指依法举办教育，不替代其他法律对准入的规定。" }
              | NOUN "规定" =>
                  model schoolLegalBasis : ObjectId := ⟨"cn.constitution.art19.schoolLegalBasis"⟩ =>
                    { explanation := "法定依据限定被鼓励的办学活动。" }
          | VERB "举办" =>
              model operate : ObjectId := ⟨"cn.constitution.art19.operateEducationEnterprise"⟩ =>
                { explanation := "国家鼓励的是举办教育事业这一行为。" }
          | NOUN  -- AI 层级原文：名词短语｜各种教育事业
            | DET "各种" =>
                model educationKinds : CnLaw.LegalModel.ScopeQuantifier :=
                  .universal =>
                    { explanation := "对适用的教育事业种类逐项考察，不限于某一类，也不在这里列出封闭名单。" }
            | NOUN "教育" =>
                model educationDomain := developEducation.educationDomain =>
                  { explanation := "举办事项是教育，不限于学校。" }
            | NOUN "事业" =>
                model educationalEnterprise : ObjectId := ⟨"cn.constitution.art19.institutionalEducation"⟩ =>
                  { explanation := "教育事业作为行为客体，不与创办其他事业混同。" }
      , { description := "国家鼓励三类主体依法办教育；这不是某一学校已经依法取得准入的证明。",
          formalization := fun node =>
            model encourageFor :=
              (encourageSocialEducation.syntax.assessConditionsByObject
                ``encourageSocialEducation.support ``encourageSocialEducation.schoolLegalBasis) =>
            model encouragementFor :=
              (fun scope who organizer classify stateLink legal =>
                (encourageFor (Observation.partyScope scope encourageSocialEducation.state who)
                  (Observation.refineClasses classify
                    [(encourageSocialEducation.stateInstitution,
                      Observation.linkedClass encourageSocialEducation.stateBodies
                        encourageSocialEducation.institutionalState stateLink),
                     (encourageSocialEducation.otherSocial,
                      Observation.allClasses [encourageSocialEducation.otherSocial,
                        encourageSocialEducation.otherCategory, encourageSocialEducation.socialScope] classify)]
                    organizer)
                  (fun provision => Observation.read (organizer, encourageSocialEducation.operate,
                    encourageSocialEducation.educationalEnterprise, encourageSocialEducation.statute, provision)
                    legal),
                  encourageSocialEducation.support.effect, encourageSocialEducation.encourage)) => node }
    | PUNCT "。"

  | S promotePutonghua source 19 "5"  -- AI 层级原文：句子｜国家推广全国通用的普通话。
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state => { explanation := "推广普通话的规范主体。" }
    | VERB as promotionFrame model promotion : NKind := .duty  -- AI 层级原文：动词短语｜推广全国通用的普通话
      | VERB "推广" =>
          model promote : ObjectId := ⟨"cn.constitution.art19.promoteStandardMandarin"⟩ =>
            { explanation := "推广只规定积极行动，不能推出禁止语言或方言。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜全国通用的普通话
        | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜全国通用的
          | NOUN "全国" .obl =>
              model countrywide := developEducation.countrywide =>
                { explanation := "限定通用范围为全国，不推出只允许一种语言。" }
          | VERB "通用" =>
              model commonUsage : ObjectId := ⟨"cn.constitution.art19.commonUsage"⟩ =>
                { explanation := "修饰要推广的普通话，不是对其他语言的禁令。" }
          | PART "的",
              { explanation := "全国通用限定普通话，不是对其他语言的禁止。" }
        | NOUN "普通话" export_term putonghuaTerm =>
            model putonghua : ObjectId := ⟨"cn.constitution.art19.putonghua"⟩ =>
              { explanation := "推广的对象；本款并未规定禁止使用其他语言或方言。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.Education

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Query.SourceQueries.EffectCases
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«019-Education»

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.CollectiveEnterprise
open CnLaw.Semantics.Constitution.Education

private def selected19 (edition : Edition) (paragraph : String) : Option NativeSentenceSource :=
  ((article19.nativeSourcesAt edition).filter (fun source =>
    source.reading.source.provision.paragraph == paragraph)).head?

private def kind19 (frame : SourcePredicateFrame) : Option NKind :=
  frame.modality?.orElse (fun _ => match frame.scopedModalities with
    | [kind] => some kind.value
    | _ => none)

-- Every actual subject, predicate, target and nested qualification is
-- selected once from the source; the callbacks provide case observations.
private def educationReports19 (paragraph : String) (scope : FactStatus) (actor : ObjectId)
    (performance : ObjectId → ObjectId → FactStatus)
    (feature : ObjectId → ObjectId → ObjectId → FactStatus) :
    Option (List SourcePredicateObservationReport) := do
  let some source := selected19 .enacted1982 paragraph | none
  let evidence : NativePredicateObservationCase := {
    party := .observed fun frame =>
      match frame.subjectBindings? with
      | some [subject] => FactStatus.ofBool (subject.value == some actor)
      | _ => .undetermined
    scope := scope
    context := fun _ _ _ => .established
    performed := fun frame target =>
      frame.predicate.map (fun action => performance action target.head) |>.getD .undetermined
    qualification := fun frame target edge =>
      frame.predicate.map (fun action => feature action target.head edge.modifier.value) |>.getD .undetermined }
  (source.predicateObservations evidence).toOption

private def educationRows19 (paragraph : String) (scope : FactStatus) (actor : ObjectId)
    (performance : ObjectId → ObjectId → FactStatus)
    (feature : ObjectId → ObjectId → ObjectId → FactStatus) :
    Option (List (ObjectId × ObjectId × FactStatus)) := do
  let reports ← educationReports19 paragraph scope actor performance feature
  let rows ← reports.mapM fun report => do
    let action ← report.frame.predicate
    return report.targets.map fun target =>
      (action, target.target.head, target.observation.and
        (FactStatus.all (target.qualifications.map (·.status))))
  return rows.flatten

private def educationShape19 (edition : Edition) (paragraph : String) :
    Option (List (NKind × ObjectId × ObjectId × List ObjectId)) := do
  let some source := selected19 edition paragraph | none
  let frames ← source.predicateFrames?
  let rows ← frames.mapM fun frame => do
    let modality ← kind19 frame
    let action ← frame.predicate
    let argument ← frame.argumentAt? .obj
    guard (!argument.nominalFrames.isEmpty)
    return argument.nominalFrames.map fun target =>
      (modality, action, target.head, target.qualifications.map (·.modifier.value))
  return rows.flatten

private def promotionEvidence19 (actor : ObjectId)
    (evidence : ObjectId → ObjectId → ObjectId → FactStatus) : Option (NKind × FactStatus) := do
  let facts : PredicateQualificationCase := {
    applicable := fun frame _ =>
      FactStatus.ofBool (frame.subjectBinding?.bind (·.value) == some actor)
    performed := fun _ subject qualification => Id.run do
      if subject.value != some actor then return .undetermined
      let some target := qualification.target.value | return .undetermined
      let some action := qualification.predicate.predicate | return .undetermined
      let some [region] := qualification.predicate.membersAt? .obl | return .undetermined
      return evidence target action region }
  let rows ← (promotePutonghua.promotionFrame.query.evaluate facts).toOption
  let [(frame,[qualification])] := rows | none
  guard (qualification.applicability == .established)
  let modality ← kind19 frame
  let [observed] := qualification.participants | none
  return (modality,observed.status)

private def sentences := article19.reviewProjection.get.sentences
#guard sentences.length == 30
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard [1, 2, 3, 4, 5].all fun p => (sentences.filter (·.source.provision.paragraph == toString p)).length == 6
#guard developEducation.modality == .duty
#guard educationalStages.modality == .duty

open educationalStages in
#guard article19.retainedEditions.all fun edition =>
  (educationShape19 edition "2").any fun rows =>
    (rows.map fun (_,action,target,_) => (action,target)) ==
      [(runSchools,schools),(universalize,compulsoryPrimary),
       (expandFurtherEducation,secondary),(expandFurtherEducation,vocational),
       (expandFurtherEducation,higher),(expandPreschool,preschool)] &&
    (rows.map (fun (kind,_,_,_) => kind)).all (· == .duty) &&
    (rows.map fun (_,_,_,facets) => facets) ==
      [[],[primaryLevel,compulsoryCharacter],[secondaryLevel],[vocationalNature],[higherLevel],[preschoolLevel]]

private def participants := widerEducation.participants
#guard participants (.negated, .negated, .established, .negated) == .established
#guard participants (.negated, .negated, .negated, .undetermined) == .undetermined
#guard participants (.negated, .negated, .negated, .negated) == .negated

private def support := encourageSocialEducation.support
#guard support.effect == .purpose
#guard support.activeStatus (.established, .negated, .established, .negated, .established) == .established
#guard support.activeStatus (.established, .negated, .negated, .established, .undetermined) == .undetermined
#guard support.activeStatus (.established, .established, .negated, .negated, .negated) == .negated
#guard promotePutonghua.promotion == .duty

private def educationFor (eligible : ObjectId) (status : FactStatus) :=
  widerEducation.programs .established
    (fun id => if id == eligible then status else .negated)

#guard [widerEducation.workers, widerEducation.farmers,
  widerEducation.stateStaff, widerEducation.otherWorkers].all fun eligible =>
  let results := educationFor eligible .established
  results.1.all (·.2 == .established) && results.2.length == 5 &&
  results.2.all (·.2 == .established)
#guard (educationFor widerEducation.farmers .undetermined).2.all (·.2 == .undetermined)
#guard (educationFor widerEducation.farmers .negated).1.all (·.2 == .established)
#guard (educationFor widerEducation.farmers .negated).2.all (·.2 == .negated)

#guard encourageSocialEducation.encourageFor .established
   (fun id => if id == economicAutonomy.organization then .established else .negated)
   (fun id => if id == encourageSocialEducation.schoolLegalBasis then .undetermined else .negated)
  == .undetermined
#guard encourageSocialEducation.encourageFor .established
   (fun id => if id == encourageSocialEducation.otherSocial then .established else .negated)
   (fun id => if id == encourageSocialEducation.schoolLegalBasis then .established else .negated)
  == .established
private def statuses := [FactStatus.established, .negated, .undetermined]

#guard statuses.all fun scope => statuses.all fun collective =>
  statuses.all fun stateBody => statuses.all fun other => statuses.all fun basis =>
    encourageSocialEducation.encourageFor scope
      (fun key =>
        if key == encourageSocialEducation.collectiveOrganization then collective
        else if key == encourageSocialEducation.stateInstitution then stateBody
        else if key == encourageSocialEducation.otherSocial then other
        else .negated)
      (fun key => if key == encourageSocialEducation.schoolLegalBasis then basis else .negated)
      == encourageSocialEducation.support.activeStatus (scope, collective, stateBody, other, basis)

private def educationalConditions (change : ClauseCategory LegalModel.ReviewTypeBinding →
    ClauseCategory LegalModel.ReviewTypeBinding) : ClauseTree LegalModel.ReviewTypeBinding :=
  encourageSocialEducation.syntax.fold fun label children =>
    match label with
    | .terminal c token => RoseTree.node (.terminal (change c) token) children
    | .phrase c kind => RoseTree.node (.phrase (change c) kind) children
    | .trace n c => RoseTree.node (.trace n (change c)) children
    | .bind n c => RoseTree.node (.bind n (change c)) children

-- A statutory observation cannot answer the classification, even if the
-- classification operand is changed to refer to the same object.
private def sameObjectConditions := educationalConditions fun c =>
  if c.conditionInput == some `collectiveOrganization then
    { c with payloads := c.payloads.map fun binding =>
        if (Option.any (fun declaration => c.ownsConditionDeclaration declaration) binding.declaration) then { binding with identity := some encourageSocialEducation.schoolLegalBasis } else binding }
  else c

#guard sameObjectConditions.assessConditionsByObject
    ``encourageSocialEducation.support ``encourageSocialEducation.schoolLegalBasis
    .established (fun _ => .negated) (fun _ => .established) == .negated

#guard sameObjectConditions.assessConditionsByObject
    ``encourageSocialEducation.support ``encourageSocialEducation.schoolLegalBasis
    .established
    (fun key => FactStatus.ofBool (key == encourageSocialEducation.schoolLegalBasis))
    (fun _ => .established) == .established

#guard
  (educationalConditions fun c =>
    if c.conditionInput == some `schoolLegalBasis then
      { c with conditionInput := none }
    else c).assessConditionsByObject
      ``encourageSocialEducation.support ``encourageSocialEducation.schoolLegalBasis
      .established (fun _ => .established) (fun _ => .established) == .undetermined

#guard promotePutonghua.termEntries.get.any (fun e => e.declaresTerm && e.spelling == "普通话")

open developEducation in
#guard article19.retainedEditions.all fun edition =>
  (educationShape19 edition "1").any fun rows =>
    (rows.map fun (kind,action,target,_) => (kind,action,target)) ==
      [(.duty,expansion,education),(.duty,advanceLiteracy,literacy)] &&
    (rows[0]?).any (fun (_,_,_,facets) => facets.length == 2 &&
      facets.contains socialistEducationCharacter && facets.contains educationDomain) &&
    (rows[1]?).any (fun (_,_,_,facets) => facets.length == 4 &&
      [countrywide,people,scienceAspect,cultureAspect].all facets.contains)
open promotePutonghua in
#guard article19.retainedEditions.all fun edition =>
  (selected19 edition "5").any fun source =>
    source.predicateFrames?.any fun frames =>
      frames.length == 1 && frames.all (fun frame =>
        kind19 frame == some .duty && frame.subjectBinding?.bind (·.value) == some state &&
        frame.predicate == some promote && frame.membersAt? .obj == some [putonghua] &&
        (source.tree.qualifyingPredications? frame []).any fun qualifications =>
          qualifications.length == 1 && qualifications.all (fun qualification =>
            qualification.role == .acl && qualification.target.value == some putonghua &&
            qualification.predicate.predicate == some commonUsage &&
            qualification.predicate.membersAt? .obl == some [countrywide]))
#guard (promotionEvidence19 ⟨"other"⟩ (fun _ _ _ => .established)).isNone

#guard (educationRows19 "2" .established educationalStages.state (fun _ _ => .established)
    (fun action target facet =>
      if action == educationalStages.universalize && target == educationalStages.compulsoryPrimary &&
         facet == educationalStages.compulsoryCharacter then .undetermined else .established)).map
      (List.filter (fun entry => entry.2.2 == .undetermined)) ==
  some [(educationalStages.universalize, educationalStages.compulsoryPrimary, .undetermined)]
open developEducation in
#guard [(expansion,education,[socialistEducationCharacter,educationDomain]),
    (advanceLiteracy,literacy,[countrywide,people,scienceAspect,cultureAspect])].all fun (action, target, fields) =>
  fields.all fun missing =>
    (educationRows19 "1" .established state (fun _ _ => .established)
      (fun a obj key => if (a,obj,key) == (action,target,missing) then .negated else .established)).map
      (List.filter (·.2.2 != .established)) == some [(action,target,.negated)]
#guard (educationRows19 "1" .established developEducation.state (fun _ _ => .established)
    (fun _ _ aspect => if aspect == developEducation.cultureAspect then .undetermined else .established)).map
      (List.map (·.2.2)) == some [.established, .undetermined]
#guard (widerEducation.scopeByObject .established widerEducation.state (fun _ => .negated)
    (fun _ _ _ => .established)).1.all (·.2 == .established)
#guard (widerEducation.scopeByObject .established widerEducation.state (fun _ => .negated)
    (fun _ _ _ => .established)).2.all (·.2 == .negated)

private def schoolOrganizer : ObjectId := ⟨"facts.education-organizer"⟩

private def systemEncouragement (stateBody : ObjectId) (authorization : FactStatus) :=
  encourageSocialEducation.encouragementFor .established encourageSocialEducation.state schoolOrganizer
    (fun _ _ => .negated)
    (fun who body country =>
      if who == schoolOrganizer && body == stateBody && country == encourageSocialEducation.institutionalState
        then .established else .negated)
    (fun who act subject statute provision =>
      if who == schoolOrganizer && act == encourageSocialEducation.operate &&
        subject == encourageSocialEducation.educationalEnterprise && statute == encourageSocialEducation.statute &&
        provision == encourageSocialEducation.schoolLegalBasis then authorization else .negated)

#guard systemEncouragement encourageSocialEducation.institutionBranch .established
  == (.established, .purpose, encourageSocialEducation.encourage)
#guard systemEncouragement encourageSocialEducation.enterpriseBranch .undetermined
  == (.undetermined, .purpose, encourageSocialEducation.encourage)
#guard systemEncouragement encourageSocialEducation.otherSocial .established
  == (.negated, .purpose, encourageSocialEducation.encourage)

#guard promotionEvidence19 promotePutonghua.state
  (fun obj verb region => if obj == promotePutonghua.putonghua &&
      verb == promotePutonghua.commonUsage && region == promotePutonghua.countrywide
    then .established else .negated) == some (.duty, .established)

open promotePutonghua in
#guard [FactStatus.established,.negated,.undetermined].all fun evidence =>
  promotionEvidence19 state (fun obj verb region =>
    if obj == putonghua && verb == commonUsage && region == countrywide
    then evidence else .negated) == some (.duty,evidence)
#guard (selected19 .amended2018 "5").any fun source =>
  let changed : ClauseTree LegalModel.ReviewTypeBinding := source.tree.fold fun label children =>
    let node : ClauseTree LegalModel.ReviewTypeBinding := RoseTree.node label children
    if label.cat.dependency == some .acl then node.withDependency .obj else node
  let modified : NativeSentenceSource := {source with originCertificate := none, tree := changed}
  source.tree.components.map (·.text) == changed.components.map (·.text) &&
    !(modified.predicateFrames?.any fun frames =>
      frames.any fun frame => (changed.qualifyingPredications? frame []).any fun qualifications =>
        qualifications.any (fun q => q.predicate.predicate == some promotePutonghua.commonUsage))

private def childrenFor (tree : Tree) (text : String) (expected : List String) : Bool :=
  tree.subtrees.any (fun phrase =>
    String.join (Tree.tokens phrase) == text &&
    phrase.children.map (fun child => String.join (Tree.tokens child)) == expected)

#guard (sentences.filter (·.legacyDeclarationKey == `encourageSocialEducation)).all (fun row =>
  childrenFor row.tree "国家企业事业组织" ["国家", "企业事业组织"] &&
  childrenFor row.tree "企业事业组织" ["企业事业", "组织"] &&
  childrenFor row.tree "企业事业" ["企业", "事业"])

#guard sentences.all fun row => String.join (Tree.tokens row.tree) == row.source.quotation
#guard (educationRows19 "1" .established developEducation.state (fun _ _ => .established)
    (fun _ _ aspect => if aspect == GeneralPrinciple.popularSovereignty.holder then .undetermined
                       else .established)).map
      (List.map (·.2.2)) == some [.established, .undetermined]

open educationalStages in
#guard [(secondaryLevel,secondary),(vocationalNature,vocational),(higherLevel,higher)].all fun (missing, stage) =>
  (educationRows19 "2" .established state (fun _ _ => .established)
    (fun act target facet => if act == expandFurtherEducation && target == stage && facet == missing
      then .undetermined else .established)).map (List.filter (·.2.2 != .established)) ==
      some [(expandFurtherEducation,stage,.undetermined)]

-- Wrong actor and same-text wrong argument role cannot establish an
-- independently observed stage duty.
#guard (educationRows19 "2" .established ⟨"wrong.actor"⟩ (fun _ _ => .established)
  (fun _ _ _ => .established)).any (fun rows => rows.length == 6 && rows.all (·.2.2 == .negated))
#guard (selected19 .enacted1982 "2").any fun source =>
  let changed : ClauseTree LegalModel.ReviewTypeBinding := source.tree.fold fun label children =>
    let node : ClauseTree LegalModel.ReviewTypeBinding := RoseTree.node label children
    if label.cat.dependency == some .obj &&
      (node.fieldOccurrence? ``educationalStages.compulsoryPrimary).isSome then node.withDependency .obl else node
  let modified : NativeSentenceSource := {source with originCertificate := none, tree := changed}
  source.tree.components.map (·.text) == changed.components.map (·.text) &&
    !(modified.predicateFrames?.any fun frames =>
      frames.any fun frame => frame.predicate == some educationalStages.universalize &&
        frame.membersAt? .obj == some [educationalStages.compulsoryPrimary])

open widerEducation in
#guard subjects == [politics, culture, science, technology, professionalSkills]
open widerEducation in
#guard subjects.all fun missing =>
  let (_, results) := scopeByObject .established state
    (fun who => if who == farmers then .established else .negated)
    (fun act target topic => if act != provideInstruction || target != instruction then .negated
                             else if topic == missing then .undetermined else .established)
  results.map (·.1) == subjects &&
  results.filter (·.2 != .established) == [(missing, .undetermined)]
#guard (widerEducation.scopeByObject .established ⟨"other"⟩ (fun _ => .established)
    (fun _ _ _ => .established)).2.all (·.2 == .negated)
#guard systemEncouragement encourageSocialEducation.enterpriseBranch .negated
  == (.negated, .purpose, encourageSocialEducation.encourage)

-- Compare the generated rule with the source group, including unknown evidence.
open CnLaw.Syntax in
#guard (encourageSocialEducation.syntax.fieldOccurrence? ``encourageSocialEducation.support).any fun (_, part) =>
  part.value.cat.conditionGrouping == some .all &&
  (ClauseTree.compileTuple part `collectiveOrganization [`stateInstitution, `otherSocial, `schoolLegalBasis]).toOption.any fun plan =>
    let states := [FactStatus.established, .negated, .undetermined]
    states.all fun a => states.all fun b => states.all fun c => states.all fun d =>
      encourageSocialEducation.support.activeStatus (.established, a, b, c, d) ==
        plan.evaluate (a, b, c, d)
CNLAW-END-TESTS -/
