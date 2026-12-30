import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 宪法总纲：教育事业、教育范围与普通话

区分国家发展教育的职责、教育对象及社会力量依法办教育的鼓励。
普及初等义务教育的规范不自动延伸到其他教育阶段；推广普通话不等于禁止其他语言。
-/
namespace CnLaw.Semantics.Constitution.Education
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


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
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state =>
        { explanation := "四项政策的共同主体，不据此指定个案学校。" }
    | VERB model modality : NKind := .duty
      -- AI 层级原文：动词短语｜发展各种教育设施，扫除文盲，对工人、农民、国家工作人员和其他劳动者进行政治、文化、科学、技术、业务的教育，鼓励自学成才
      | VERB  -- AI 层级原文：动词短语｜发展各种教育设施
        | VERB "发展" =>
            model expandFacilities : ObjectId := ⟨"cn.constitution.art19.expandFacilities"⟩ =>
              { explanation := "制定发展教育设施的职责，不要求受教育者先属于所列劳动类别。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜各种教育设施
          | DET "各种" =>
              model facilityKinds : CnLaw.LegalModel.ScopeQuantifier :=
                .universal =>
                  { explanation := "对适用的教育设施种类逐项考察，不限于某一类，也不在这里列出封闭名单。" }
          | NOUN "教育" .compound =>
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
        | NOUN "文盲" .obj =>
            model illiteracy : ObjectId := ⟨"cn.constitution.art19.illiteracy"⟩ =>
              { explanation := "指要减少的不识字状态，不是扫除具有该状态的人。" }
      | PUNCT "，"
      | VERB .conj
        -- AI 层级原文：动词短语｜对工人、农民、国家工作人员和其他劳动者进行政治、文化、科学、技术、业务的教育
        | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜对工人、农民、国家工作人员和其他劳动者
          , { description := "四类对象仅限定「进行……的教育」；不要求同一人兼具各类身份。" }
          | ADP "对" => model recipientRole : ArgumentStructure.ThetaRole := .recipient =>
                { explanation := "限定受教对象，四类身份择一。" }
          | NOUN .obl .any as participants condition  -- AI 层级原文：名词短语｜工人、农民、国家工作人员和其他劳动者
            | NOUN "工人" =>
                model workers : ObjectId := ⟨"cn.constitution.art19.workers"⟩ =>
                  { explanation := "受教对象之一；不等同所有具体工人都具备同一资格。" }
            | PUNCT "、"
            | NOUN "农民" .conj =>
                model farmers : ObjectId := ⟨"cn.constitution.art19.farmers"⟩ =>
                  { explanation := "与工人并列，不限于工农联盟成员。" }
            | PUNCT "、"
            | NOUN .conj export_term stateWorkerTerm  -- AI 层级原文：名词短语｜国家工作人员
              | NOUN "国家" .nmod =>
                  model staffState := stateNature.subject =>
                    { explanation := "说明从属的国家工作，并非任意工作人员。" }
              | NOUN "工作" .compound =>
                  model publicWork : ObjectId := ⟨"cn.constitution.art19.publicWork"⟩ =>
                    { explanation := "限定工作人员所从事的工作。" }
              | NOUN "人员" =>
                  model stateStaff : ObjectId := ⟨"cn.constitution.art19.stateStaff"⟩ =>
                    { explanation := "这个完整短语指国家工作人员。" }
            | CCONJ "和",
                { explanation := "四类受教对象择一，限定后面的教育。" }
            | NOUN .conj  -- AI 层级原文：名词短语｜其他劳动者
              | ADJ "其他" .amod =>
                  model otherEmployment : ObjectId := ⟨"cn.constitution.art19.openWorkerCategory"⟩ =>
                    { explanation := "列举不封闭；仍须证成劳动者身份。" }
              | NOUN "劳动者" =>
                  model otherWorkers : ObjectId := ⟨"cn.constitution.art19.otherWorkers"⟩ =>
                    { explanation := "此外的劳动者；不把四项当作同时成立。" }
        | VERB "进行" =>
            model provideInstruction : ObjectId := ⟨"cn.constitution.art19.provideInstruction"⟩ =>
              { explanation := "支配下层五类教育内容。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜政治、文化、科学、技术、业务的教育
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜政治、文化、科学、技术、业务的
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
            | PART "的" .case, { explanation := "前列五项共同修饰教育。", value := .term widerEducation.subjects }
          | NOUN "教育" =>
              model instruction : ObjectId := ⟨"cn.constitution.art19.instruction"⟩ =>
                { explanation := "此处是给予列明对象的教育，而非主持学校或发展设施。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜鼓励自学成才
        | VERB "鼓励" =>
            model encourageLearning : ObjectId := ⟨"cn.constitution.art19.encourageLearning"⟩ =>
              { explanation := "是鼓励，不规定每个人必须参与自学。" }
        | VERB .ccomp  -- AI 层级原文：动词短语｜自学成才
          | VERB "自学" .advmod =>
              model learningMode : ObjectId := ⟨"cn.constitution.art19.selfDirectedMeans"⟩ =>
                { explanation := "鼓励的方式是自学，不另设法定资格。" }
          | VERB "成才" =>
              model selfStudy : ObjectId := ⟨"cn.constitution.art19.selfDirectedStudy"⟩ =>
                { explanation := "鼓励自学成才另成一项，不被前一项的教育对象倒挂限制。" }
    | PUNCT "。"

  | S encourageSocialEducation source 19 "4"
    -- AI 层级原文：句子｜国家鼓励集体经济组织、国家企业事业组织和其他社会力量依照法律规定举办各种教育事业。
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state => { explanation := "本条的鼓励主体，不指定准入机关。" }
    | VERB  -- AI 层级原文：动词短语｜鼓励集体经济组织、国家企业事业组织和其他社会力量依照法律规定举办各种教育事业
      | VERB "鼓励" =>
          model encourage : ObjectId := ⟨"cn.constitution.art19.encourageLegalEducation"⟩ =>
            { explanation := "鼓励是政策规范效果，不能当作准入许可。" }
      | S .ccomp model support := NKind.purpose  -- AI 层级原文：从句｜集体经济组织、国家企业事业组织和其他社会力量依照法律规定举办各种教育事业
        | NOUN .nsubj .any  -- AI 层级原文：名词短语｜集体经济组织、国家企业事业组织和其他社会力量
          | NOUN condition collectiveOrganization use_term economicAutonomy.collectiveOrganizationTerm  -- AI 层级原文：名词短语｜集体经济组织
            | ADJ "集体" .amod =>
                model collectiveCharacter := economicAutonomy.collectiveCharacter =>
                  { explanation := "与第十七条同一集体性质。" }
            | NOUN "经济" .compound =>
                model economicDomain := publicOwnershipFoundation.economicDomain =>
                  { explanation := "限定该组织属于经济领域。" }
            | NOUN "组织" =>
                model collectiveOrganization := economicAutonomy.organization =>
                  { explanation := "复用前条集体经济组织概念。" }
          | PUNCT "、"
          | NOUN .conj condition stateInstitution export_term stateEnterpriseInstitutionTerm  -- AI 层级原文：名词短语｜国家企业事业组织
            | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜国家
              | NOUN "国家" =>
                  model institutionalState := stateNature.subject =>
                    { explanation := "限定企业事业组织的国家关系，不等同于国家机关。" }
            | NOUN  -- AI 层级原文：名词短语｜企业事业组织
              | NOUN .adjunction .compound as stateBodies model stateKinds : CnLaw.LegalModel.ScopeQuantifier := .existential  -- AI 层级原文：名词短语·修饰｜企业事业
                | NOUN "企业" =>
                    model enterpriseBranch : ObjectId := ⟨"cn.constitution.art19.educationEnterpriseOrganizer"⟩ =>
                      { explanation := "国家企业和国家事业组织的一个方面，与下项分开。" }
                | NOUN "事业" .conj =>
                    model institutionBranch : ObjectId := ⟨"cn.constitution.art19.educationInstitutionOrganizer"⟩ =>
                      { explanation := "另一类国家事业组织。" }
              | NOUN "组织" =>
                  model stateInstitution : ObjectId := ⟨"cn.constitution.art19.stateInstitution"⟩ =>
                    { explanation := "国家企业事业组织是第二类办学主体。" }
          | CCONJ "和", { explanation := "举办者按类别分别认定，符合其中一类即可。" }
          | NOUN .conj condition otherSocial  -- AI 层级原文：名词短语｜其他社会力量
            | ADJ "其他" .amod =>
                model otherCategory : ObjectId := ⟨"cn.constitution.art19.otherSocialEducationProviders"⟩ =>
                  { explanation := "前列之外仍可在有法律依据时被鼓励。" }
            | NOUN "社会" .nmod =>
                model socialScope : ObjectId := ⟨"cn.constitution.art19.socialScopeOfProviders"⟩ =>
                  { explanation := "限定其他办学力量的社会性。" }
            | NOUN "力量" =>
                model otherSocial : ObjectId := ⟨"cn.constitution.art19.otherSocial"⟩ =>
                  { explanation := "其他社会力量是开放类别，不凭本句认定办学资格。" }
        | VERB condition schoolLegalBasis  -- AI 层级原文：动词短语｜依照法律规定举办各种教育事业
          | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜依照法律规定
            | ADP "依照" => model basisMarker : NormativeBasis := .sourceRequired =>
                { explanation := "按法律规定查举办行为。三类主体均在此范围之内。", value := .term encourageSocialEducation.schoolLegalBasis }
            | NOUN .obl  -- AI 层级原文：名词短语｜法律规定
              | NOUN "法律" .nmod =>
                  model statute : ObjectId := ⟨"cn.constitution.art19.educationProviderStatute"⟩ =>
                    { explanation := "鼓励指依法举办教育，不替代其他法律对准入的规定。" }
              | NOUN "规定" =>
                  model schoolLegalBasis : ObjectId := ⟨"cn.constitution.art19.schoolLegalBasis"⟩ =>
                    { explanation := "法定依据限定被鼓励的办学活动。" }
          | VERB "举办" =>
              model operate : ObjectId := ⟨"cn.constitution.art19.operateEducationEnterprise"⟩ =>
                { explanation := "国家鼓励的是举办教育事业这一行为。" }
          | NOUN .obj  -- AI 层级原文：名词短语｜各种教育事业
            | DET "各种" =>
                model educationKinds : CnLaw.LegalModel.ScopeQuantifier :=
                  .universal =>
                    { explanation := "对适用的教育事业种类逐项考察，不限于某一类，也不在这里列出封闭名单。" }
            | NOUN "教育" .compound =>
                model educationDomain := developEducation.educationDomain =>
                  { explanation := "举办事项是教育，不限于学校。" }
            | NOUN "事业" =>
                model educationalEnterprise : ObjectId := ⟨"cn.constitution.art19.institutionalEducation"⟩ =>
                  { explanation := "教育事业作为行为客体，不与创办其他事业混同。" }
      , { description := "国家鼓励三类主体依法办教育；这不是某一学校已经依法取得准入的证明。" }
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
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«006-EconomicSystem»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«008-CollectiveEconomy»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«017-CollectiveEnterprise»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«019-Education»

namespace CnLaw.StaticArticle19Checks
open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLaw.Semantics.Constitution.EthnicRelations CnLaw.Semantics.Constitution.EconomicSystem CnLaw.Semantics.Constitution.CollectiveEconomy
open CnLaw.Semantics.Constitution.CollectiveEnterprise CnLaw.Semantics.Constitution.Education
open CnLaw.Semantics.Constitution.Tests.Sources
private def states := [FactStatus.established,.negated,.undetermined]
private def state : ObjectId := ⟨"cn-prc"⟩
private def id19 (s : String) : ObjectId := ⟨"cn.constitution.art19." ++ s⟩
private def id21 (s : String) : ObjectId := ⟨"cn.constitution.art21." ++ s⟩
private def subjectPeople : ObjectId := ⟨"cn.constitution.people"⟩
private def inputs := [article1,article2,article4,article6,article8,article17,article19]
private def selectedRows (article : Article Edition Label Bindings) (e : Edition) (owner : Lean.Name)
    (actions : List Lean.Name) : Option (List (NKind × ObjectId × ObjectId × List ObjectId)) := do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (article.key owner) e).toOption
  let rows ← actions.mapM fun name => do
    let hit ← (query s name).toOption
    let frame ← hit.cursor.predication.toOption
    let kind ← frame.modality
    let keys ← (frame.participationDemands (0 : Nat)).toOption
    keys.mapM fun k => do
      let .participation p := k.role | none
      guard (p.subject.identity == .object state && p.predicate.occurrence == hit.id && k.site == s.record.site)
      return (kind,← p.predicate.identity,p.target.identity,p.qualifiers.map (·.identity))
  return rows.flatten
private def observedRows (article : Article Edition Label Bindings) (e : Edition) (owner : Lean.Name)
    (actions : List Lean.Name) (scope : FactStatus) (actor : ObjectId) (performed : ObjectId → ObjectId → FactStatus)
    (facet : ObjectId → ObjectId → ObjectId → FactStatus) (onlyActor : Bool := false) :
    Option (List (ObjectId × ObjectId × FactStatus)) := do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (article.key owner) e).toOption
  let groups ← actions.mapM fun name => do
    let frame ← (← (query s name).toOption).cursor.predication.toOption
    let keys ← (frame.participationDemands (0 : Nat)).toOption
    let rows ← keys.mapM fun k => do
      let .participation p := k.role | none
      let verb ← p.predicate.identity
      let qs ← k.participationQualificationDemands
      let details ← qs.mapM fun q => do
        let .participationQualification value := q.role | none
        return (q,facet verb p.target.identity value.edge.member.identity)
      let report ← k.qualifiedParticipationReport scope actor ((k,performed verb p.target.identity) :: details)
      return if onlyActor && .object actor != p.subject.identity then none else some (verb,p.target.identity,report.applicability.and report.observed)
    return rows.filterMap id
  return groups.flatten
private def modeAt (article : Article Edition Label Bindings) (owner field : Lean.Name) (kind : NKind) : Bool :=
  (show Option Bool from do
    let db ← (History.registryFor inputs).toOption
    let s ← (db.atEdition (article.key owner) .enacted1982).toOption
    let hit ← (query s field).toOption
    return hit.cursor.modality == some kind).getD false
private def purposeAt (article : Article Edition Label Bindings) (e : Edition) (owner field : Lean.Name)
    (provider item : ObjectId) : Option (PurposeDemand Nat) := do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (article.key owner) e).toOption
  let p ← (← (query s field).toOption).cursor.purposeFrame.toOption
  (p.demands 0 provider item).toOption
private def sites19 := (HistoricalCorpus.checkedSites inputs article19).getD []
#guard sites19.length == 30
#guard (sites19.map (·.source.provision.edition)).eraseDups.length == 6
#guard [1,2,3,4,5].all fun p => (sites19.filter (·.source.provision.paragraph == toString p)).length == 6
#guard modeAt article19 `developEducation `developEducation.modality .duty
#guard modeAt article19 `educationalStages `educationalStages.modality .duty
private def stageActions := [`educationalStages.runSchools,`educationalStages.universalize,`educationalStages.expandFurtherEducation,`educationalStages.expandPreschool]
private def developActions := [`developEducation.expansion,`developEducation.advanceLiteracy]
private def stagePairs := [(id19 "runSchools",id19 "schools"),(id19 "universalize",id19 "compulsoryPrimary"),(id19 "expandFurtherEducation",id19 "secondaryEducation"),(id19 "expandFurtherEducation",id19 "vocationalEducation"),(id19 "expandFurtherEducation",id19 "higherEducation"),(id19 "expandPreschool",id19 "preschoolEducation")]
private def stages19 e := selectedRows article19 e `educationalStages stageActions
#guard History.supportedEditions.all fun e => (stages19 e).any fun rows =>
  rows.map (fun (_,action,target,_) => (action,target)) == stagePairs && rows.all (fun (kind,_,_,_) => kind == .duty) &&
  rows.map (fun (_,_,_,q) => q) == [[],[id19 "primaryEducationalStage",id19 "compulsoryCharacter"],[id19 "secondaryEducationalStage"],[id19 "vocationalEducationalKind"],[id19 "higherEducationalStage"],[id19 "preschoolEducationalStage"]]
private def organizer : ObjectId := ⟨"facts.education-organizer"⟩
private def supportKeys := [`encourageSocialEducation.collectiveOrganization,`encourageSocialEducation.stateInstitution,`encourageSocialEducation.otherSocial,`encourageSocialEducation.schoolLegalBasis]
private def support19 e := purposeAt article19 e `encourageSocialEducation `encourageSocialEducation.support organizer (id19 "institutionalEducation")
private def supportStatus (scope a b c basis : FactStatus) : Option FactStatus := do
  let d ← support19 .enacted1982
  guard (d.plan.inputs == supportKeys)
  return (d.assessment scope ((d.premises.map (·.direct)).zip [a,b,c,basis])).status
#guard modeAt article19 `encourageSocialEducation `encourageSocialEducation.support .purpose
#guard supportStatus .established .negated .established .negated .established == some .established
#guard supportStatus .established .negated .negated .established .undetermined == some .undetermined
#guard supportStatus .established .established .negated .negated .negated == some .negated
#guard modeAt article19 `promotePutonghua `promotePutonghua.promotion .duty
#guard supportStatus .established .established .negated .negated .undetermined == some .undetermined
#guard supportStatus .established .negated .negated .established .established == some .established
#guard states.all fun scope => states.all fun a => states.all fun b => states.all fun c => states.all fun basis =>
  supportStatus scope a b c basis == some (scope.and ((a.or (b.or c)).and basis))
private def collision19 : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (article19.key `encourageSocialEducation) .enacted1982).toOption
  let h ← (query s `encourageSocialEducation.support).toOption
  let [a,b,c,law] := (← support19 .enacted1982).premises | none
  let d ← support19 .enacted1982
  let .applicability statute (some (.named provision)) op who item := law.direct.role | none
  let wrong := {a.direct with role := .state who provision}
  let wrongLaw := {law.direct with role := .applicability statute (some (.named provision)) op who item, occurrence := a.direct.occurrence}
  let classUnknown := [(wrong,.established),(b.direct,.negated),(c.direct,.negated),(law.direct,.established)]
  let classNo := [(a.direct,.negated),(b.direct,.negated),(c.direct,.negated),(law.direct,.established)]
  let classYes := [(a.direct,.established),(b.direct,.negated),(c.direct,.negated),(law.direct,.established)]
  guard (a.direct.read [(law.direct,.established)] == .undetermined && law.direct.read [(wrongLaw,.established)] == .undetermined &&
    (d.assessment .established classUnknown).status == .undetermined && (d.assessment .established classNo).status == .negated &&
    (d.assessment .established classYes).status == .established)
  let changed := s.record.tree.rows.map fun row => if row.input == some `encourageSocialEducation.schoolLegalBasis then {row with input := none} else row
  let certified ← certify changed
  return certified.index.text == s.record.tree.index.text && !validate s s.record.site changed && h.id != a.direct.occurrence).getD false
#guard collision19
private def stagesEvidence := observedRows article19 .enacted1982 `educationalStages stageActions
private def developEvidence := observedRows article19 .enacted1982 `developEducation developActions
private def yes : ObjectId → ObjectId → FactStatus := fun _ _ => .established
#guard (stagesEvidence .established state yes (fun action target facet => if action == id19 "universalize" && target == id19 "compulsoryPrimary" && facet == id19 "compulsoryCharacter" then .undetermined else .established)).map (List.filter (·.2.2 != .established)) == some [(id19 "universalize",id19 "compulsoryPrimary",.undetermined)]
#guard History.supportedEditions.all fun e => (selectedRows article19 e `developEducation developActions).any fun rows =>
  rows.map (fun (kind,act,obj,_) => (kind,act,obj)) == [(.duty,id19 "educationDevelopment",id19 "socialistEducation"),(.duty,id19 "raiseLiteracy",id19 "scientificCulturalLiteracy")] &&
  (rows[0]?).any (fun (_,_,_,q) => q == [⟨"cn.constitution.socialism"⟩,id19 "educationDomain"]) &&
  (rows[1]?).any (fun (_,_,_,q) => q.length == 4 && [id19 "countrywide",subjectPeople,id19 "scientificLiteracyAspect",id19 "culturalLiteracyAspect"].all q.contains)
#guard [(id19 "educationDevelopment",id19 "socialistEducation",[⟨"cn.constitution.socialism"⟩,id19 "educationDomain"]),(id19 "raiseLiteracy",id19 "scientificCulturalLiteracy",[id19 "countrywide",subjectPeople,id19 "scientificLiteracyAspect",id19 "culturalLiteracyAspect"])].all fun (action,target,fields) => fields.all fun missing =>
  (developEvidence .established state yes (fun a t q => if (a,t,q) == (action,target,missing) then .negated else .established)).map (List.filter (·.2.2 != .established)) == some [(action,target,.negated)]
#guard (developEvidence .established state yes (fun _ _ q => if q == id19 "culturalLiteracyAspect" then .undetermined else .established)).map (List.map (·.2.2)) == some [.established,.undetermined]
#guard (developEvidence .established state yes (fun _ _ q => if q == subjectPeople then .undetermined else .established)).map (List.map (·.2.2)) == some [.established,.undetermined]
#guard [("secondaryEducationalStage","secondaryEducation"),("vocationalEducationalKind","vocationalEducation"),("higherEducationalStage","higherEducation")].all fun (facet,target) =>
  (stagesEvidence .established state yes (fun act obj q => if act == id19 "expandFurtherEducation" && obj == id19 target && q == id19 facet then .undetermined else .established)).map (List.filter (·.2.2 != .established)) == some [(id19 "expandFurtherEducation",id19 target,.undetermined)]
#guard (stagesEvidence .established ⟨"wrong.actor"⟩ yes (fun _ _ _ => .established)).any (fun rows => rows.length == 6 && rows.all (·.2.2 == .negated))
private def promotion19 (e : Edition) (actor : ObjectId) (observe : ObjectId → ObjectId → ObjectId → FactStatus) : Option (NKind × FactStatus) := do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (article19.key `promotePutonghua) e).toOption
  let verb ← (query s `promotePutonghua.promote).toOption
  let frame ← verb.cursor.predication.toOption
  let kind ← frame.modality
  let [demand] ← (frame.participationDemands (0 : Nat)).toOption | none
  let .participation p := demand.role | none
  let [q] := p.relative | none
  let [region] := q.actual.obliques | none
  let [location] := region.members | none
  let inner ← q.actual.predicate.identity
  let actualRegion ← (query s `promotePutonghua.countrywide).toOption
  let actualInner ← (query s `promotePutonghua.commonUsage).toOption
  let actualTarget ← (query s `promotePutonghua.putonghua).toOption
  guard (p.subject.identity == .object actor && p.target.occurrence == actualTarget.id && p.target.identity == id19 "putonghua" &&
    q.actual.predicate.occurrence == actualInner.id && inner == id19 "commonUsage" && location.occurrence == actualRegion.id &&
    location.identity == id19 "countrywide" && region.adposition.isNone && kind == .duty)
  let term ← (s.term `promotePutonghua.putonghuaTerm).toOption
  guard (term.spelling == "普通话")
  let wrong := {demand with role := .participation {p with relative := [{q with actual := {q.actual with obliques := []}}]}}
  guard (demand.read [(wrong,.established)] == .undetermined)
  let report ← demand.participationReport .established [(demand,observe p.target.identity inner location.identity)]
  return (kind,report.observed)
#guard History.supportedEditions.all fun e => promotion19 e state (fun _ _ _ => .established) == some (.duty,.established)
#guard (promotion19 .enacted1982 ⟨"other"⟩ (fun _ _ _ => .established)).isNone
#guard promotion19 .enacted1982 state (fun obj verb region => if (obj,verb,region) == (id19 "putonghua",id19 "commonUsage",id19 "countrywide") then .established else .negated) == some (.duty,.established)
#guard states.all fun evidence => promotion19 .enacted1982 state (fun obj verb region => if (obj,verb,region) == (id19 "putonghua",id19 "commonUsage",id19 "countrywide") then evidence else .negated) == some (.duty,evidence)
private def roleMutation19 (owner field : Lean.Name) (oldRole newRole : UD.DepRel) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (article19.key owner) .enacted1982).toOption
  let hit ← (query s field).toOption
  let parent ← hit.cursor.parent?
  guard (parent.node.row.grammar.dependency == some oldRole)
  let changed := s.record.tree.rows.zipIdx.map fun (row,i) => if i == parent.id then {row with grammar := {row.grammar with dependency := some newRole}} else row
  let cert ← certify changed
  return cert.index.text == s.record.tree.index.text && !validate s s.record.site changed).getD false
#guard roleMutation19 `educationalStages `educationalStages.compulsoryPrimary .obj .obl
#guard roleMutation19 `promotePutonghua `promotePutonghua.commonUsage .acl .obj
#guard (HistoricalCorpus.checkedSites inputs article19).isSome
#guard (sites19.filter (·.identity == article19.key `encourageSocialEducation)).length == 6 &&
  (HistoricalCorpus.checkedSites inputs article19 (fun site index => if site.identity == article19.key `encourageSocialEducation then
    (HistoricalCorpus.childSpellings index).any fun g => g.contains ["国家","企业事业组织"] && g.contains ["企业事业","组织"] && g.contains ["企业","事业"] else true)).isSome
private def systemEncouragement (branch : ObjectId) (authorization : FactStatus) : Option (List (NKind × ObjectId × FactStatus)) := do
  let d ← support19 .enacted1982
  let [collective,national,other,law] := d.premises | none
  let .applicability statute (some (.named provision)) op who item := law.direct.role | none
  guard (who == organizer && item == id19 "institutionalEducation" && op == id19 "operateEducationEnterprise" && statute == id19 "educationProviderStatute" && provision == id19 "schoolLegalBasis")
  let facts ← national.refinements.mapM fun key => do
    let .membership who country kind := key.role | none
    guard (who == organizer && country == state)
    return (key,FactStatus.ofBool (kind == branch))
  guard (national.refinements.length == 2)
  return d.applicability state .established ([(collective.direct,.negated),(other.direct,.negated),(law.direct,authorization)] ++ facts)
#guard systemEncouragement (id19 "educationInstitutionOrganizer") .established == some [(.purpose,id19 "encourageLegalEducation",.established)]
#guard systemEncouragement (id19 "educationEnterpriseOrganizer") .undetermined == some [(.purpose,id19 "encourageLegalEducation",.undetermined)]
#guard systemEncouragement (id19 "otherSocial") .established == some [(.purpose,id19 "encourageLegalEducation",.negated)]
#guard systemEncouragement (id19 "educationEnterpriseOrganizer") .negated == some [(.purpose,id19 "encourageLegalEducation",.negated)]
private def recipients19 := [id19 "workers",id19 "farmers",id19 "stateStaff",id19 "otherWorkers"]
private def topics19 := [id19 "politics",id19 "culture",id19 "science",id19 "technology",id19 "professionalSkills"]
private def wider19 (actor : ObjectId) (scope : FactStatus) (who : ObjectId → FactStatus)
    (facet : ObjectId → ObjectId → ObjectId → FactStatus) : Option (List (ObjectId × FactStatus) × List (ObjectId × FactStatus)) := do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (article19.key `widerEducation) .enacted1982).toOption
  let get := fun name => (query s name).toOption.map Hit.cursor
  let verb ← get `widerEducation.provideInstruction
  let r ← verb.recipientFrame.toOption
  let demand ← (r.demands (0 : Nat) organizer).toOption
  let [event] := demand.performance | none
  let .participation p := event.role | none
  guard (r.frame.modality == some .duty && p.predicate.identity == some (id19 "provideInstruction") && p.target.identity == id19 "instruction" && p.qualifiers.map (·.identity) == topics19)
  let eligibility ← demand.eligibility.demands.mapM fun (_,key) => do
    let .qualifiedMembership provider category _ := key.role | none
    guard (provider == organizer && recipients19.contains category.identity)
    return (key,who category.identity)
  let quals ← event.participationQualificationDemands
  let evidence ← quals.mapM fun q => do
    let .participationQualification actual := q.role | none
    return (q,facet (id19 "provideInstruction") p.target.identity actual.edge.member.identity)
  let ordinary ← [`widerEducation.expandFacilities,`widerEducation.removeIlliteracy].mapM fun name => do
    let v ← get name
    let frame ← v.predication.toOption
    guard (frame.modality == some .duty && frame.subject.id == r.frame.subject.id && frame.distributed.isEmpty)
    return (← v.objectId.toOption,scope.and (.ofBool (.object actor == p.subject.identity)))
  let encourage ← get `widerEducation.encourageLearning
  let content ← (encourage.predicateContentFor none).toOption
  let [embedded] ← encourage.clausalComplement.toOption | none
  let ownVerb ← embedded.predicate.objectId.toOption
  let some embeddedHost := embedded.predicate.parent? | none
  let manner ← embeddedHost.role .advmod
  guard (content.modal.bind Cursor.modality == some .duty && content.subject.any (·.id == r.frame.subject.id) && content.object.isNone &&
    embedded.subject.isNone && embedded.object.isNone && ownVerb == id19 "selfDirectedStudy" && manner.identity == some (id19 "selfDirectedMeans"))
  let all ← demand.qualificationReports scope actor (eligibility ++ evidence)
  return (ordinary ++ [(← encourage.objectId.toOption,scope.and (.ofBool (.object actor == p.subject.identity)))],all)
private def educationFor (eligible : ObjectId) (status : FactStatus) := wider19 state .established (fun id => if id == eligible then status else .negated) (fun _ _ _ => .established)
#guard (educationFor (id19 "stateStaff") .established).any fun (_,r) => r.all (·.2 == .established)
#guard (educationFor (id19 "otherWorkers") .undetermined).any fun (_,r) => r.all (·.2 == .undetermined)
#guard (educationFor (id19 "otherWorkers") .negated).any fun (_,r) => r.all (·.2 == .negated)
#guard recipients19.all fun who => (educationFor who .established).any fun (independent,results) => independent.length == 3 && independent.all (·.2 == .established) && results.length == 5 && results.all (·.2 == .established)
#guard (educationFor (id19 "farmers") .undetermined).any fun (_,r) => r.all (·.2 == .undetermined)
#guard (educationFor (id19 "farmers") .negated).any fun (r,_) => r.all (·.2 == .established)
#guard (educationFor (id19 "farmers") .negated).any fun (_,r) => r.all (·.2 == .negated)
#guard (wider19 state .established (fun _ => .negated) (fun _ _ _ => .established)).any fun (r,_) => r.all (·.2 == .established)
#guard (wider19 state .established (fun _ => .negated) (fun _ _ _ => .established)).any fun (_,r) => r.all (·.2 == .negated)
#guard (educationFor (id19 "farmers") .established).any fun (_,r) => r.map (·.1) == topics19
#guard topics19.all fun missing => (wider19 state .established (fun who => if who == id19 "farmers" then .established else .negated) (fun act target topic => if act != id19 "provideInstruction" || target != id19 "instruction" then .negated else if topic == missing then .undetermined else .established)).any fun (_,r) => r.map (·.1) == topics19 && r.filter (·.2 != .established) == [(missing,.undetermined)]
#guard (wider19 ⟨"other"⟩ .established (fun _ => .established) (fun _ _ _ => .established)).any fun (_,r) => r.all (·.2 == .negated)
#guard states.all fun a => states.all fun b => states.all fun c => states.all fun d => supportStatus .established a b c d == some ((a.or (b.or c)).and d)

#guard (purposeAt article19 .enacted1982 `encourageSocialEducation `encourageSocialEducation.support organizer ⟨"wrong.item"⟩).isNone
#guard History.supportedEditions.all fun e => (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (article19.key `encourageSocialEducation) e).toOption
  let p ← (← (query s `encourageSocialEducation.support).toOption).cursor.purposeFrame.toOption
  let some target := p.content.object | none
  let q ← (query s `encourageSocialEducation.educationKinds).toOption
  let head ← target.nominalHead.toOption
  return target.node.start ≤ q.id && q.id < target.id && head.identity == some (id19 "institutionalEducation") &&
    q.cursor.binding.bind (·.meaning) == some (.quantifier .universal)).getD false

#guard History.supportedEditions.all fun e => (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (article19.key `promotePutonghua) e).toOption
  let term ← (s.term `promotePutonghua.putonghuaTerm).toOption
  return term.spelling == "普通话").getD false

private def refinement19 : Bool := (show Option Bool from do
  let demand ← support19 .enacted1982
  let [_,national,_,_] := demand.premises | none
  let [enterprise,institution] := national.refinements | none
  return national.read [(national.direct,.established),(enterprise,.negated)] == .established &&
    national.read [(national.direct,.established),(enterprise,.negated),(institution,.negated)] == .undetermined &&
    national.read [(national.direct,.negated),(enterprise,.established)] == .undetermined &&
    national.read [(national.direct,.undetermined),(enterprise,.established)] == .established &&
    national.read [(enterprise,.negated)] == .undetermined &&
    national.read [(national.direct,.established),(enterprise,.negated),(enterprise,.negated)] == .undetermined &&
    national.read [(national.direct,.established),(national.direct,.established)] == .undetermined).getD false
#guard refinement19

-- The compound final recipient contributes two independently evidenced
-- conditions. A direct observation of the class head is not a second
-- observation of the actual open-category qualifier (or vice versa).
private def distinctRecipient19 (e : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (article19.key `widerEducation) e).toOption
  let verb ← (query s `widerEducation.provideInstruction).toOption
  let r ← verb.cursor.recipientFrame.toOption
  let demand ← (r.demands (0 : Nat) organizer).toOption
  let [(wk,w),(fk,f),(sk,staff),(qk,q),(hk,h)] := demand.eligibility.demands | none
  let qualifier ← (query s `widerEducation.otherEmployment).toOption
  let head ← (query s `widerEducation.otherWorkers).toOption
  let .qualifiedMembership who category [edge] := q.role | none
  let .qualifiedMembership who2 category2 headEdges := h.role | none
  guard ([wk,fk,sk,qk,hk] == [`widerEducation.workers,`widerEducation.farmers,`widerEducation.stateStaff,`widerEducation.otherEmployment,`widerEducation.otherWorkers] &&
    who == organizer && who2 == who && category2 == category && category.occurrence == head.id &&
    q.occurrence == qualifier.id && h.occurrence == head.id && edge.governor == head.id &&
    edge.member.occurrence == qualifier.id && headEdges.contains edge &&
    q.read [(h,.established)] == .undetermined && h.read [(q,.established)] == .undetermined)
  let plan := bindConditionObservations demand.eligibility.plan demand.eligibility.demands
  for qualifierStatus in states do
    for headStatus in states do
      let facts := [(w,.negated),(f,.negated),(staff,.negated),(q,qualifierStatus),(h,headStatus)]
      guard ((plan.evaluate facts).status == qualifierStatus.and headStatus)
  let [target] ← r.frame.targets.toOption | none
  let [attachment] := target.nominalAttachments | none
  let some group := attachment.projectedGroup | none
  let subjects ← (query s `widerEducation.subjects).toOption
  guard (group.members.length == 5 && group.members.map (·.identity) == topics19.map some)
  let some parts := attachment.children | none
  let [marker] := parts.filter (fun c => c.node.row.grammar.dependency == some .case) | none
  guard (marker.node.row.grammar.references == [.term `widerEducation.subjects] &&
    parts.any (·.id == subjects.id))
  let changed := s.record.tree.rows.zipIdx.map fun (row,i) => if i == marker.id then
    {row with grammar := {row.grammar with references := [.term `widerEducation.workers]}} else row
  let certified ← certify changed
  return certified.index.text == s.record.tree.index.text && !validate s s.record.site changed).getD false
#guard History.supportedEditions.all distinctRecipient19

end CnLaw.StaticArticle19Checks
CNLAW-END-TESTS -/
