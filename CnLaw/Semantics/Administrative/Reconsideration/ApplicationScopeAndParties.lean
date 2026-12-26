import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国行政复议法》第1—19条 · 总则与行政复议申请主体
2023-09-01 第十四届全国人民代表大会常务委员会第五次会议修订通过，2024-01-01 施行，共 7 章 90 条。
版别键取修订通过日 2023-09-01，与 corpus/national/cn_04_036/source.json
（edition 2023-09-01、effective 2024-01-01、kind consolidated_edition、
mirror_commit 8cfb75cf）及 reports/national_300_skeleton_index.json 一致；1999 年通过、2009/2017 年修正的
旧版条号体系已被 2023 修订整体重排，本专题一律用 2023 修订版条号，旧版条号陷阱已排除。
官方法条全文（国家法律法规数据库 flk.npc.gov.cn 现行有效文本、中国人大网公布文本）与仓库固定镜像
CnLawNational.N.Administrative.S036（Part001/Part002，i_0—i_35 对应 s_1—s_19，
43 条目标逐字引文）及 corpus/national/cn_04_036/articles 逐条语料三方双向核对；
source.quotation 均为镜像记录逐字子串。

本模块落入既有唯一权威目录 CnLaw/Semantics/Administrative/Reconsideration，覆盖第1—19条共19条：
适用范围与行政行为定义、复议工作原则、复议机关与复议机构、指导性案例、调解、人员资格与保障、
信息化建设、不服复议决定的诉讼权利与最终裁决例外、复议范围与三类排除、规范性文件附带审查、
申请人及其承继与法定代理、代表人、第三人、委托代理人、法律援助、被申请人四类认定规则。
同法既有登记分片覆盖第20、21、30、39、41、48、54、70、73、74、78条，本专题区间与之零重叠；
在审 #2664 仅主张第30、32条；第20条及以后条文不在本专题范围。

第1条立法目的、第3条第1款党的领导、第6条第1款队伍建设、第9条表彰奖励属纯目的性、倡导性条款，
按规范经济性门槛不立实质语义模型，逐条在此与双语映射、专题记录披露。第11条十五项情形、
第12条排除事项、第13条附带审查文件清单在镜像中只保留引导句与部分列举项，
其余字句在 externalFacts 与双语映射披露，不虚构镜像不存在的引文字句。
第19条第4款「继续行使其职权的行政机关」在原机关被撤销且无职权承继机关时未设明文，
按范围外未定铁律保持 undetermined，不编码为「无被申请人」，也不臆造承继主体或上级机关兜底；
该解释空白在此与双语映射、专题记录披露，不作立法技术瑕疵定性。

所有未核实事实用 CnLaw.Kernel.Organization 的 FactStatus 强克莱尼三值表达：合取由 negated
主导、析取由 established 主导，未核实事实保持 undetermined。「可以」裁量授权与「应当」羁束义务
分列；禁止与排除性定义不以取反倒置含义，排除以失败关闭门控表达；法定例外与但书作独立门控、不否定一般规则；
授权、批准、认定与必要条作失败关闭门控，必要条未获确证（未定或明确否定）时返回未定、不越级；
开放列举与兜底由外部事实核定，不臆断穷尽；多分量输出逐分量锁死，术语相对性按法按条按款限定作用域。
原则内容、相适应、有关部门、现代信息技术、具有普遍约束力、人数众多、利害关系、
一至二名、法律援助条件、职权变更等开放列举、开放概念与转致内容均由外部核定；
本模块不硬编码天数、金额或比例，不以裸 Nat 表达日期；期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核。

信源状态：官方现行全文 + 仓库固定镜像 CnLawNational.N.Administrative.S036 +
corpus/national/cn_04_036/articles 逐条语料三方双向逐字核定；法大大睿契法律检索工具在本轮
运行前探测未检出可用连接，故未使用；gov.cn/npc.gov.cn 旧公报链跳转首页时回退固定镜像与逐条
语料并在此披露；未使用任何案号识别工具认定案号真实性；仅引法定原文，未复制受版权保护的释义或评注。
-/

namespace CnLaw.Semantics.Administrative.Reconsideration.ApplicationScopeAndParties
open CnLaw CnLaw.Organization

/-- 公民、法人或者其他组织认为行政机关的行政行为侵犯其合法权益，向行政复议机关提出行政复议申请，行政复议机关办理行政复议案件，适用本法 -/
@[legal_model] def art2ScopeOfApplication : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 2) "1"
       "公民、法人或者其他组织认为行政机关的行政行为侵犯其合法权益，向行政复议机关提出行政复议申请，行政复议机关办理行政复议案件，适用本法。"
     methods := [.literal, .systematic]
     conclusion := "公民、法人或者其他组织认为行政机关的行政行为侵犯其合法权益，向行政复议机关提出行政复议申请，行政复议机关办理行政复议案件，适用本法"
     scopeNote := "「适用本法」为范围规范，以认为行政行为侵犯合法权益与向行政复议机关提出申请两项合取为失败关闭门控；主体、行政行为与合法权益的认定为开放概念由外部核定，不臆断受案清单，不外推为实体裁判规则，术语相对性限定本条第1款，范围外保持未定。"
     externalFacts := ["认为行政机关的行政行为侵犯其合法权益", "向行政复议机关提出行政复议申请", "行政复议机关办理行政复议案件"] },
   fun administrativeActInfringesLawfulRights applicationToReconsiderationAgency lawAppliesToCaseHandling => if (administrativeActInfringesLawfulRights).and (applicationToReconsiderationAgency) = .established then lawAppliesToCaseHandling else .undetermined⟩

/-- 前款所称行政行为，包括法律、法规、规章授权的组织的行政行为 -/
@[legal_model] def art2AdministrativeActIncludesAuthorisedOrganisation : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 2) "2"
       "前款所称行政行为，包括法律、法规、规章授权的组织的行政行为。"
     methods := [.literal, .systematic]
     conclusion := "前款所称行政行为，包括法律、法规、规章授权的组织的行政行为"
     scopeNote := "「包括」为定义性开放列举，以法律、法规、规章授权的组织这一必要条失败关闭门控，其行政行为归入前款所称行政行为；不建有限枚举、不臆断穷尽，也不以范围外未定编码为排除；授权依据与组织外延由外部核定，术语相对性限定本条第2款，与前款适用范围分列不互推。"
     externalFacts := ["法律、法规、规章授权的组织", "其行政行为"] },
   fun organisationAuthorisedByLawsRegulationsOrRules actOfAuthorisedOrganisationIsAdministrativeAct => if organisationAuthorisedByLawsRegulationsOrRules = .established then actOfAuthorisedOrganisationIsAdministrativeAct else .undetermined⟩

/-- 行政复议机关履行行政复议职责，应当遵循合法、公正、公开、高效、便民、为民的原则，坚持有错必纠，保障法律、法规的正确实施 -/
@[legal_model] def art3PrinciplesOfReconsiderationWork : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 3) "2"
       "行政复议机关履行行政复议职责，应当遵循合法、公正、公开、高效、便民、为民的原则，坚持有错必纠，保障法律、法规的正确实施。"
     methods := [.literal, .systematic]
     conclusion := "行政复议机关履行行政复议职责，应当遵循合法、公正、公开、高效、便民、为民的原则，坚持有错必纠，保障法律、法规的正确实施"
     scopeNote := "「应当」为羁束义务，以履行行政复议职责为必要条失败关闭门控；六项原则与坚持有错必纠、保障法律法规正确实施为并列合取、由 negated 主导；原则内容为开放概念由外部核定，不臆造程序清单或评价标准，不把羁束义务弱化为可以，术语相对性限定本条第2款。"
     externalFacts := ["履行行政复议职责", "合法、公正、公开、高效、便民、为民的原则", "坚持有错必纠", "保障法律、法规的正确实施"] },
   fun reconsiderationAgencyPerformsDuties lawfulFairOpenEfficientConvenientAndPeopleOriented correctsErrorsAndSafeguardsCorrectApplication => if reconsiderationAgencyPerformsDuties = .established then (lawfulFairOpenEfficientConvenientAndPeopleOriented).and (correctsErrorsAndSafeguardsCorrectApplication) else .undetermined⟩

/-- 县级以上各级人民政府以及其他依照本法履行行政复议职责的行政机关是行政复议机关 -/
@[legal_model] def art4DefinitionOfReconsiderationAgency : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 4) "1"
       "县级以上各级人民政府以及其他依照本法履行行政复议职责的行政机关是行政复议机关。"
     methods := [.literal, .systematic]
     conclusion := "县级以上各级人民政府以及其他依照本法履行行政复议职责的行政机关是行政复议机关"
     scopeNote := "「是」为定义性归属，以县级以上各级人民政府或者其他依照本法履行职责的行政机关作 established 主导择一析取的失败关闭门控；「其他」「依照本法」为开放列举与转致由外部核定，不建有限枚举、不臆造机关层级清单，门控未获确证时返回未定不越级，术语相对性限定本条第1款。"
     externalFacts := ["县级以上各级人民政府", "其他依照本法履行行政复议职责的行政机关"] },
   fun peopleGovernmentsAtOrAboveCountyLevel otherAgenciesPerformingReconsiderationDuties isReconsiderationAgency => if (peopleGovernmentsAtOrAboveCountyLevel).or (otherAgenciesPerformingReconsiderationDuties) = .established then isReconsiderationAgency else .undetermined⟩

/-- 行政复议机关办理行政复议事项的机构是行政复议机构 -/
@[legal_model] def art4DefinitionOfReconsiderationOffice : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 4) "2"
       "行政复议机关办理行政复议事项的机构是行政复议机构。"
     methods := [.literal, .systematic]
     conclusion := "行政复议机关办理行政复议事项的机构是行政复议机构"
     scopeNote := "定义性归属以行政复议机关办理行政复议事项的机构为必要条失败关闭门控；不把定义编码为授权、义务或权限扩张，机构设置方式由外部核定，术语相对性限定本条第2款前句，与后句行政应诉事项职责分列不互推。"
     externalFacts := ["行政复议机关办理行政复议事项的机构"] },
   fun agencyOfficeHandlesReconsiderationMatters isReconsiderationOffice => if agencyOfficeHandlesReconsiderationMatters = .established then isReconsiderationOffice else .undetermined⟩

/-- 行政复议机构同时组织办理行政复议机关的行政应诉事项 -/
@[legal_model] def art4OfficeAlsoHandlesAdministrativeLitigation : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 4) "2"
       "行政复议机构同时组织办理行政复议机关的行政应诉事项。"
     methods := [.literal, .systematic]
     conclusion := "行政复议机构同时组织办理行政复议机关的行政应诉事项"
     scopeNote := "「同时组织办理」为职责性羁束规范，以行政复议机构这一主体为必要条失败关闭门控，其组织办理行政复议机关行政应诉事项的职责成立；不外推为应诉代理资格、程序或期限，事项范围为开放概念由外部核定，术语相对性限定本条第2款后句，与前句定义分列不互推。"
     externalFacts := ["同时组织办理行政复议机关的行政应诉事项"] },
   fun isReconsiderationOffice organisesAdministrativeLitigationResponseOfAgency => if isReconsiderationOffice = .established then organisesAdministrativeLitigationResponseOfAgency else .undetermined⟩

/-- 行政复议机关应当加强行政复议工作，支持和保障行政复议机构依法履行职责 -/
@[legal_model] def art4AgencySupportAndSafeguardDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 4) "3"
       "行政复议机关应当加强行政复议工作，支持和保障行政复议机构依法履行职责。"
     methods := [.literal, .systematic]
     conclusion := "行政复议机关应当加强行政复议工作，支持和保障行政复议机构依法履行职责"
     scopeNote := "「应当」为羁束义务，以加强行政复议工作为必要条失败关闭门控；「加强」「支持和保障」「依法履行职责」为开放概念与转致由外部核定，不臆造保障措施或经费标准，不把羁束义务弱化为可以，术语相对性限定本条第3款前句。"
     externalFacts := ["加强行政复议工作", "支持和保障行政复议机构依法履行职责"] },
   fun agencyStrengthensReconsiderationWork supportsAndSafeguardsOfficePerformance => if agencyStrengthensReconsiderationWork = .established then supportsAndSafeguardsOfficePerformance else .undetermined⟩

/-- 上级行政复议机构对下级行政复议机构的行政复议工作进行指导、监督 -/
@[legal_model] def art4SuperiorOfficeGuidanceAndSupervision : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 4) "3"
       "上级行政复议机构对下级行政复议机构的行政复议工作进行指导、监督。"
     methods := [.literal, .systematic]
     conclusion := "上级行政复议机构对下级行政复议机构的行政复议工作进行指导、监督"
     scopeNote := "以主体层级关系为必要条失败关闭门控，「进行指导、监督」为职责性规范作恒等表达；不臆造指导方式、监督程序或纠错效力，开放概念由外部核定，术语相对性限定本条第3款后句，与前句义务分列不互推。"
     externalFacts := ["上级行政复议机构", "对下级行政复议机构的行政复议工作进行指导、监督"] },
   fun superiorReconsiderationOffice guidesAndSupervisesSubordinateWork => if superiorReconsiderationOffice = .established then guidesAndSupervisesSubordinateWork else .undetermined⟩

/-- 国务院行政复议机构可以发布行政复议指导性案例 -/
@[legal_model] def art4GuidingCasesAuthorisation : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 4) "4"
       "国务院行政复议机构可以发布行政复议指导性案例。"
     methods := [.literal, .systematic]
     conclusion := "国务院行政复议机构可以发布行政复议指导性案例"
     scopeNote := "「可以」为裁量授权而非羁束义务，以国务院行政复议机构主体为必要条失败关闭门控；授权不编码为义务、不外推案例效力或拘束力，指导性案例范围由外部核定，门控未获确证时返回未定不越级，术语相对性限定本条第4款。"
     externalFacts := ["国务院行政复议机构", "可以发布行政复议指导性案例"] },
   fun stateCouncilReconsiderationOffice mayPublishGuidingCases => if stateCouncilReconsiderationOffice = .established then mayPublishGuidingCases else .undetermined⟩

/-- 行政复议机关办理行政复议案件，可以进行调解 -/
@[legal_model] def art5MediationAuthorisation : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 5) "1"
       "行政复议机关办理行政复议案件，可以进行调解。"
     methods := [.literal, .systematic]
     conclusion := "行政复议机关办理行政复议案件，可以进行调解"
     scopeNote := "「可以」为裁量授权，以办理行政复议案件为必要条失败关闭门控；授权不编码为义务、不外推调解程序、效力或结案方式，调解适用范围由外部核定，门控未获确证时返回未定不越级，术语相对性限定本条第1款。"
     externalFacts := ["行政复议机关办理行政复议案件", "可以进行调解"] },
   fun agencyHandlesReconsiderationCase mayConductMediation => if agencyHandlesReconsiderationCase = .established then mayConductMediation else .undetermined⟩

/-- 调解应当遵循合法、自愿的原则，不得损害国家利益、社会公共利益和他人合法权益，不得违反法律、法规的强制性规定 -/
@[legal_model] def art5MediationPrinciplesAndProhibitions : LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 5) "2"
       "调解应当遵循合法、自愿的原则，不得损害国家利益、社会公共利益和他人合法权益，不得违反法律、法规的强制性规定。"
     methods := [.literal, .systematic]
     conclusion := "调解应当遵循合法、自愿的原则，不得损害国家利益、社会公共利益和他人合法权益，不得违反法律、法规的强制性规定"
     scopeNote := "按二分量逐分量锁死：第一分量「应当遵循合法、自愿」为羁束义务；第二分量两项「不得」为禁止规范，作以被禁止事实成立为触发的恒等映射，不以 .not 倒置含义、不把禁止外推为调解无效或处罚。国家利益、社会公共利益、他人合法权益与强制性规定为开放概念与转致由外部核定，两个分量不互推，术语相对性限定本条第2款。"
     externalFacts := ["应当遵循合法、自愿的原则", "不得损害国家利益、社会公共利益和他人合法权益", "不得违反法律、法规的强制性规定"] },
   fun lawfulAndVoluntaryMediation harmsStatePublicOrThirdPartyInterestsOrViolatesMandatoryRules => (lawfulAndVoluntaryMediation, harmsStatePublicOrThirdPartyInterestsOrViolatesMandatoryRules)⟩

/-- 行政复议机构中初次从事行政复议工作的人员，应当通过国家统一法律职业资格考试取得法律职业资格，并参加统一职前培训 -/
@[legal_model] def art6QualificationOfNewReconsiderationStaff : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 6) "2"
       "行政复议机构中初次从事行政复议工作的人员，应当通过国家统一法律职业资格考试取得法律职业资格，并参加统一职前培训。"
     methods := [.literal, .systematic]
     conclusion := "行政复议机构中初次从事行政复议工作的人员，应当通过国家统一法律职业资格考试取得法律职业资格，并参加统一职前培训"
     scopeNote := "「应当」为羁束义务，以初次从事行政复议工作的人员为必要条失败关闭门控；通过考试取得资格与参加统一职前培训两项并列合取、由 negated 主导；不臆造考试年份、培训时长或豁免情形，不把羁束义务弱化为可以，术语相对性限定本条第2款。"
     externalFacts := ["初次从事行政复议工作的人员", "通过国家统一法律职业资格考试取得法律职业资格", "参加统一职前培训"] },
   fun firstTimeEngagesInReconsiderationWork passesNationalUnifiedLegalProfessionExam participatesInUnifiedPreServiceTraining => if firstTimeEngagesInReconsiderationWork = .established then (passesNationalUnifiedLegalProfessionExam).and (participatesInUnifiedPreServiceTraining) else .undetermined⟩

/-- 国务院行政复议机构应当会同有关部门制定行政复议人员工作规范，加强对行政复议人员的业务考核和管理 -/
@[legal_model] def art6StaffNormsAndAssessmentDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 6) "3"
       "国务院行政复议机构应当会同有关部门制定行政复议人员工作规范，加强对行政复议人员的业务考核和管理。"
     methods := [.literal, .systematic]
     conclusion := "国务院行政复议机构应当会同有关部门制定行政复议人员工作规范，加强对行政复议人员的业务考核和管理"
     scopeNote := "「应当」为羁束义务，以国务院行政复议机构会同有关部门为必要条失败关闭门控；制定工作规范与加强业务考核管理两项并列合取、由 negated 主导；「有关部门」「工作规范」「业务考核和管理」为开放列举与开放概念由外部核定，不臆造考核标准或周期，术语相对性限定本条第3款。"
     externalFacts := ["会同有关部门", "制定行政复议人员工作规范", "加强对行政复议人员的业务考核和管理"] },
   fun stateCouncilOfficeWithRelevantDepartments formulatesStaffWorkNorms strengthensBusinessAssessmentAndManagement => if stateCouncilOfficeWithRelevantDepartments = .established then (formulatesStaffWorkNorms).and (strengthensBusinessAssessmentAndManagement) else .undetermined⟩

/-- 行政复议机关应当确保行政复议机构的人员配备与所承担的工作任务相适应，提高行政复议人员专业素质，根据工作需要保障办案场所、装备等设施 -/
@[legal_model] def art7StaffingAndFacilitySupportDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 7) "1"
       "行政复议机关应当确保行政复议机构的人员配备与所承担的工作任务相适应，提高行政复议人员专业素质，根据工作需要保障办案场所、装备等设施。"
     methods := [.literal, .systematic]
     conclusion := "行政复议机关应当确保行政复议机构的人员配备与所承担的工作任务相适应，提高行政复议人员专业素质，根据工作需要保障办案场所、装备等设施"
     scopeNote := "「应当」为羁束义务，以确保人员配备与工作任务相适应为必要条失败关闭门控；提高专业素质与根据工作需要保障场所装备等设施两项并列合取、由 negated 主导；「相适应」「专业素质」「根据工作需要」「等设施」为开放概念与开放列举由外部核定，不臆造编制或装备标准，术语相对性限定本条第1款前句。"
     externalFacts := ["人员配备与所承担的工作任务相适应", "提高行政复议人员专业素质", "根据工作需要保障办案场所、装备等设施"] },
   fun agencyEnsuresStaffingMatchesTasks improvesProfessionalQuality guaranteesPremisesAndEquipmentAsNeeded => if agencyEnsuresStaffingMatchesTasks = .established then (improvesProfessionalQuality).and (guaranteesPremisesAndEquipmentAsNeeded) else .undetermined⟩

/-- 县级以上各级人民政府应当将行政复议工作经费列入本级预算 -/
@[legal_model] def art7BudgetInclusionDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 7) "1"
       "县级以上各级人民政府应当将行政复议工作经费列入本级预算。"
     methods := [.literal, .systematic]
     conclusion := "县级以上各级人民政府应当将行政复议工作经费列入本级预算"
     scopeNote := "「应当」为羁束义务，以县级以上各级人民政府主体为必要条失败关闭门控；经费数额、预算科目与程序为开放概念与转致由外部核定，不臆造金额或比例，不把羁束义务弱化为可以，术语相对性限定本条第1款后句，与前句人员设施义务分列不互推。"
     externalFacts := ["县级以上各级人民政府", "将行政复议工作经费列入本级预算"] },
   fun peopleGovernmentsAtOrAboveCountyLevel includesReconsiderationWorkFundsInBudget => if peopleGovernmentsAtOrAboveCountyLevel = .established then includesReconsiderationWorkFundsInBudget else .undetermined⟩

/-- 行政复议机关应当加强信息化建设，运用现代信息技术，方便公民、法人或者其他组织申请、参加行政复议，提高工作质量和效率 -/
@[legal_model] def art8InformatisationDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 8) "1"
       "行政复议机关应当加强信息化建设，运用现代信息技术，方便公民、法人或者其他组织申请、参加行政复议，提高工作质量和效率。"
     methods := [.literal, .systematic]
     conclusion := "行政复议机关应当加强信息化建设，运用现代信息技术，方便公民、法人或者其他组织申请、参加行政复议，提高工作质量和效率"
     scopeNote := "「应当」为羁束义务，以加强信息化建设、运用现代信息技术为必要条失败关闭门控；方便申请参加与提高工作质量效率两项并列合取、由 negated 主导；「现代信息技术」「方便」「工作质量和效率」为开放列举与开放概念由外部核定，不臆造平台、系统或期限，术语相对性限定本条。"
     externalFacts := ["加强信息化建设，运用现代信息技术", "方便公民、法人或者其他组织申请、参加行政复议", "提高工作质量和效率"] },
   fun agencyStrengthensInformatisation facilitatesApplicationAndParticipation improvesWorkQualityAndEfficiency => if agencyStrengthensInformatisation = .established then (facilitatesApplicationAndParticipation).and (improvesWorkQualityAndEfficiency) else .undetermined⟩

/-- 公民、法人或者其他组织对行政复议决定不服的，可以依照行政诉讼法的规定向人民法院提起行政诉讼，但是法律规定行政复议决定为最终裁决的除外 -/
@[legal_model] def art10RightToLitigationWithFinalDecisionException : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 10) "1"
       "公民、法人或者其他组织对行政复议决定不服的，可以依照《中华人民共和国行政诉讼法》的规定向人民法院提起行政诉讼，但是法律规定行政复议决定为最终裁决的除外。"
     methods := [.literal, .systematic]
     conclusion := "公民、法人或者其他组织对行政复议决定不服的，可以依照行政诉讼法的规定向人民法院提起行政诉讼，但是法律规定行政复议决定为最终裁决的除外"
     scopeNote := "按二分量逐分量锁死：第一分量「可以……提起行政诉讼」为权利性授权，以对复议决定不服为必要条失败关闭门控；第二分量「但是……最终裁决的除外」为法定例外独立门控，作恒等表达不以 .not 倒置、不否定第一分量一般规则。授权不编码为义务，「依照行政诉讼法的规定」为转致由外部核定，不臆造起诉期限或管辖，两个分量不互推，术语相对性限定本条。"
     externalFacts := ["对行政复议决定不服", "可以依照《中华人民共和国行政诉讼法》的规定向人民法院提起行政诉讼", "法律规定行政复议决定为最终裁决的除外"] },
   fun dissatisfiedWithReconsiderationDecision mayBringAdministrativeLitigation lawProvidesFinalReconsiderationDecision => (if dissatisfiedWithReconsiderationDecision = .established then mayBringAdministrativeLitigation else .undetermined, if lawProvidesFinalReconsiderationDecision = .established then lawProvidesFinalReconsiderationDecision else .undetermined)⟩

/-- 有下列情形之一的，公民、法人或者其他组织可以依照本法申请行政复议 -/
@[legal_model] def art11ScopeOfReconsiderationApplication : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 11) "1"
       "有下列情形之一的，公民、法人或者其他组织可以依照本法申请行政复议："
     methods := [.literal, .systematic]
     conclusion := "有下列情形之一的，公民、法人或者其他组织可以依照本法申请行政复议"
     scopeNote := "「可以」为权利性授权，以法定情形之一成立为必要条失败关闭门控；镜像引文止于引导句冒号，十五项法定情形文字在本记录与双语映射披露、不虚构镜像不存在的引文字句；情形清单作开放列举由外部核定，不建有限枚举、不臆断穷尽，不把授权编码为义务，门控未获确证时返回未定不越级，术语相对性限定本条引导句。"
     externalFacts := ["有下列情形之一", "可以依照本法申请行政复议", "公民、法人或者其他组织"] },
   fun statutoryCircumstancesForApplication mayApplyForReconsiderationUnderThisLaw => if statutoryCircumstancesForApplication = .established then mayApplyForReconsiderationUnderThisLaw else .undetermined⟩

/-- （二）行政法规、规章或者行政机关制定、发布的具有普遍约束力的决定、命令等规范性文件 -/
@[legal_model] def art12ExclusionOfNormativeDocuments : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 12) "1"
       "（二）行政法规、规章或者行政机关制定、发布的具有普遍约束力的决定、命令等规范性文件；"
     methods := [.literal, .systematic]
     conclusion := "（二）行政法规、规章或者行政机关制定、发布的具有普遍约束力的决定、命令等规范性文件"
     scopeNote := "「下列事项不属于行政复议范围」项的排除性定义，以行政法规、规章或者具有普遍约束力的决定、命令等规范性文件成立为必要条失败关闭门控，得出该项不属于行政复议范围；不以 .not 倒置、不把范围外未定编码为禁止，也不外推为文件无效或附带审查结论（第13条另定）。「等规范性文件」「具有普遍约束力」为开放列举与开放概念由外部核定，术语相对性限定本条第（二）项。"
     externalFacts := ["行政法规、规章", "具有普遍约束力的决定、命令等规范性文件"] },
   fun itemIsAdministrativeRegulationRuleOrNormativeDocument itemExcludedFromReconsiderationScope => if itemIsAdministrativeRegulationRuleOrNormativeDocument = .established then itemExcludedFromReconsiderationScope else .undetermined⟩

/-- （三）行政机关对行政机关工作人员的奖惩、任免等决定 -/
@[legal_model] def art12ExclusionOfInternalPersonnelDecisions : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 12) "1"
       "（三）行政机关对行政机关工作人员的奖惩、任免等决定；"
     methods := [.literal, .systematic]
     conclusion := "（三）行政机关对行政机关工作人员的奖惩、任免等决定"
     scopeNote := "排除性定义以行政机关对工作人员的奖惩、任免等决定成立为必要条失败关闭门控，得出该项不属于行政复议范围；不以 .not 倒置、不把范围外未定编码为禁止，也不外推为内部救济渠道结论；「等决定」为开放列举由外部核定，术语相对性限定本条第（三）项，与其他排除项分列不互推。"
     externalFacts := ["行政机关对行政机关工作人员的奖惩、任免等决定"] },
   fun agencyRewardPunishmentAppointmentOrRemovalDecision itemExcludedFromReconsiderationScope => if agencyRewardPunishmentAppointmentOrRemovalDecision = .established then itemExcludedFromReconsiderationScope else .undetermined⟩

/-- （四）行政机关对民事纠纷作出的调解 -/
@[legal_model] def art12ExclusionOfMediationOfCivilDisputes : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 12) "1"
       "（四）行政机关对民事纠纷作出的调解。"
     methods := [.literal, .systematic]
     conclusion := "（四）行政机关对民事纠纷作出的调解"
     scopeNote := "排除性定义以行政机关对民事纠纷作出的调解成立为必要条失败关闭门控，得出该项不属于行政复议范围；不以 .not 倒置、不把范围外未定编码为禁止，也不外推为调解协议效力或诉讼通道结论；「民事纠纷」「调解」为开放概念由外部核定，术语相对性限定本条第（四）项，与其他排除项分列不互推。"
     externalFacts := ["行政机关对民事纠纷作出的调解"] },
   fun administrativeAgencyMediationOfCivilDisputes itemExcludedFromReconsiderationScope => if administrativeAgencyMediationOfCivilDisputes = .established then itemExcludedFromReconsiderationScope else .undetermined⟩

/-- 公民、法人或者其他组织认为行政机关的行政行为所依据的下列规范性文件不合法，在对行政行为申请行政复议时，可以一并向行政复议机关提出对该规范性文件的附带审查申请 -/
@[legal_model] def art13IncidentalReviewApplication : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 13) "1"
       "公民、法人或者其他组织认为行政机关的行政行为所依据的下列规范性文件不合法，在对行政行为申请行政复议时，可以一并向行政复议机关提出对该规范性文件的附带审查申请："
     methods := [.literal, .systematic]
     conclusion := "公民、法人或者其他组织认为行政机关的行政行为所依据的下列规范性文件不合法，在对行政行为申请行政复议时，可以一并向行政复议机关提出对该规范性文件的附带审查申请"
     scopeNote := "「可以……一并提出」为权利性授权，以认为所依据规范性文件不合法与对行政行为申请行政复议两项合取为失败关闭门控；镜像引文止于引导句冒号，所附规范性文件列举项在本记录与双语映射披露、不虚构镜像不存在的引文字句；「一并提出」不编码为义务、不外推审查结论或期限，开放列举由外部核定，门控未获确证时返回未定不越级，术语相对性限定本条第1款。"
     externalFacts := ["认为行政行为所依据的规范性文件不合法", "在对行政行为申请行政复议时", "可以一并向行政复议机关提出附带审查申请"] },
   fun believesNormativeDocumentUnlawful appliesForReconsiderationOfAdministrativeAct mayJointlyApplyForIncidentalReview => if (believesNormativeDocumentUnlawful).and (appliesForReconsiderationOfAdministrativeAct) = .established then mayJointlyApplyForIncidentalReview else .undetermined⟩

/-- 前款所列规范性文件不含规章 -/
@[legal_model] def art13RegulationsExcludedFromIncidentalReview : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 13) "2"
       "前款所列规范性文件不含规章。"
     methods := [.literal, .systematic]
     conclusion := "前款所列规范性文件不含规章"
     scopeNote := "「不含」为定义性排除，以规章这一文件类型事实为必要条失败关闭门控，得出其不含于前款附带审查文件清单；不以 .not 倒置、不把范围外未定编码为禁止、不外推规章审查结论（后句另定），术语相对性限定本条第2款前句，与后句转致规则分列不互推。"
     externalFacts := ["前款所列规范性文件不含规章"] },
   fun documentIsRegulation excludedFromIncidentalReviewList => if documentIsRegulation = .established then excludedFromIncidentalReviewList else .undetermined⟩

/-- 规章的审查依照法律、行政法规办理 -/
@[legal_model] def art13ReviewOfRegulationsAccordingToLaws : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 13) "2"
       "规章的审查依照法律、行政法规办理。"
     methods := [.literal, .systematic]
     conclusion := "规章的审查依照法律、行政法规办理"
     scopeNote := "转致规范以规章的审查事项成立为必要条失败关闭门控，得出其依照法律、行政法规办理；「依照法律、行政法规办理」为转致与开放概念由外部核定，不臆造审查主体、程序或期限，不外推为附带审查申请权，术语相对性限定本条第2款后句，与前句排除定义分列不互推。"
     externalFacts := ["规章的审查依照法律、行政法规办理"] },
   fun reviewOfRegulations conductedAccordingToLawsAndAdministrativeRegulations => if reviewOfRegulations = .established then conductedAccordingToLawsAndAdministrativeRegulations else .undetermined⟩

/-- 依照本法申请行政复议的公民、法人或者其他组织是申请人 -/
@[legal_model] def art14DefinitionOfApplicant : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 14) "1"
       "依照本法申请行政复议的公民、法人或者其他组织是申请人。"
     methods := [.literal, .systematic]
     conclusion := "依照本法申请行政复议的公民、法人或者其他组织是申请人"
     scopeNote := "「是」为定义性归属，以依照本法申请行政复议为必要条失败关闭门控；主体类型为开放列举由外部核定，不臆断资格条件或行为能力，不把定义编码为授权或义务，门控未获确证时返回未定不越级，术语相对性限定本条第1款。"
     externalFacts := ["依照本法申请行政复议", "公民、法人或者其他组织是申请人"] },
   fun appliesForReconsiderationUnderThisLaw isApplicant => if appliesForReconsiderationUnderThisLaw = .established then isApplicant else .undetermined⟩

/-- 有权申请行政复议的公民死亡的，其近亲属可以申请行政复议。有权申请行政复议的法人或者其他组织终止的，其权利义务承受人可以申请行政复议 -/
@[legal_model] def art14SuccessionOfApplicantRight : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 14) "2"
       "有权申请行政复议的公民死亡的，其近亲属可以申请行政复议。有权申请行政复议的法人或者其他组织终止的，其权利义务承受人可以申请行政复议。"
     methods := [.literal, .systematic]
     conclusion := "有权申请行政复议的公民死亡的，其近亲属可以申请行政复议。有权申请行政复议的法人或者其他组织终止的，其权利义务承受人可以申请行政复议"
     scopeNote := "两句按主体相对性分列并作 established 主导择一析取的门控：「可以申请」为权利性授权，以公民死亡其近亲属或者法人其他组织终止其权利义务承受人为必要条失败关闭门控；授权不编码为义务、不臆造近亲属范围或承受人认定程序，开放概念由外部核定，门控未获确证时返回未定不越级，术语相对性限定本条第2款。"
     externalFacts := ["有权申请行政复议的公民死亡的，其近亲属", "有权申请行政复议的法人或者其他组织终止的，其权利义务承受人", "可以申请行政复议"] },
   fun closeRelativesOfDeceasedCitizenOrSuccessorOfTerminatedEntity mayApplyForReconsideration => if closeRelativesOfDeceasedCitizenOrSuccessorOfTerminatedEntity = .established then mayApplyForReconsideration else .undetermined⟩

/-- 有权申请行政复议的公民为无民事行为能力人或者限制民事行为能力人的，其法定代理人可以代为申请行政复议 -/
@[legal_model] def art14LegalRepresentativeApplication : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 14) "3"
       "有权申请行政复议的公民为无民事行为能力人或者限制民事行为能力人的，其法定代理人可以代为申请行政复议。"
     methods := [.literal, .systematic]
     conclusion := "有权申请行政复议的公民为无民事行为能力人或者限制民事行为能力人的，其法定代理人可以代为申请行政复议"
     scopeNote := "「可以代为申请」为权利性授权，以有权申请的公民为无民事行为能力人或者限制民事行为能力人作择一析取的必要条失败关闭门控；授权不编码为义务、不臆造代理人资格认定程序，民事行为能力认定由外部核定，门控未获确证时返回未定不越级，术语相对性限定本条第3款。"
     externalFacts := ["无民事行为能力人或者限制民事行为能力人", "其法定代理人可以代为申请行政复议"] },
   fun citizenWithNoOrLimitedCivilCapacity legalRepresentativeMayApplyOnBehalf => if citizenWithNoOrLimitedCivilCapacity = .established then legalRepresentativeMayApplyOnBehalf else .undetermined⟩

/-- 同一行政复议案件申请人人数众多的，可以由申请人推选代表人参加行政复议 -/
@[legal_model] def art15RepresentativeSelection : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 15) "1"
       "同一行政复议案件申请人人数众多的，可以由申请人推选代表人参加行政复议。"
     methods := [.literal, .systematic]
     conclusion := "同一行政复议案件申请人人数众多的，可以由申请人推选代表人参加行政复议"
     scopeNote := "「可以」为裁量授权，以同一案件申请人人数众多为必要条失败关闭门控；授权不编码为义务、不臆造人数众多的阈值或推选程序，开放概念由外部核定，门控未获确证时返回未定不越级，术语相对性限定本条第1款。"
     externalFacts := ["同一行政复议案件申请人人数众多", "可以由申请人推选代表人参加行政复议"] },
   fun numerousApplicantsInSameCase applicantsMayElectRepresentatives => if numerousApplicantsInSameCase = .established then applicantsMayElectRepresentatives else .undetermined⟩

/-- 代表人参加行政复议的行为对其所代表的申请人发生效力，但是代表人变更行政复议请求、撤回行政复议申请、承认第三人请求的，应当经被代表的申请人同意 -/
@[legal_model] def art15RepresentativeActsBindingAndConsentRequirement : LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 15) "2"
       "代表人参加行政复议的行为对其所代表的申请人发生效力，但是代表人变更行政复议请求、撤回行政复议申请、承认第三人请求的，应当经被代表的申请人同意。"
     methods := [.literal, .systematic]
     conclusion := "代表人参加行政复议的行为对其所代表的申请人发生效力，但是代表人变更行政复议请求、撤回行政复议申请、承认第三人请求的，应当经被代表的申请人同意"
     scopeNote := "按二分量逐分量锁死：第一分量为效力归属的恒等表达；第二分量「但是……应当经被代表的申请人同意」为但书独立门控，以变更请求、撤回申请、承认第三人请求作 established 主导择一析取为必要条，触发经同意的羁束要求，例外不否定一般规则、不以 .not 倒置。同意形式与效力范围由外部核定，不臆造书面要件或期限，两个分量不互推，术语相对性限定本条第2款。"
     externalFacts := ["代表人参加行政复议的行为对其所代表的申请人发生效力", "变更行政复议请求、撤回行政复议申请、承认第三人请求", "应当经被代表的申请人同意"] },
   fun representativeParticipationActsBindRepresentedApplicants changesClaimWithdrawsApplicationOrAcknowledgesThirdPartyClaimRequiresConsent => (representativeParticipationActsBindRepresentedApplicants, if changesClaimWithdrawsApplicationOrAcknowledgesThirdPartyClaimRequiresConsent = .established then changesClaimWithdrawsApplicationOrAcknowledgesThirdPartyClaimRequiresConsent else .undetermined)⟩

/-- 申请人以外的同被申请行政复议的行政行为或者行政复议案件处理结果有利害关系的公民、法人或者其他组织，可以作为第三人申请参加行政复议，或者由行政复议机构通知其作为第三人参加行政复议 -/
@[legal_model] def art16ThirdPartyParticipation : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 16) "1"
       "申请人以外的同被申请行政复议的行政行为或者行政复议案件处理结果有利害关系的公民、法人或者其他组织，可以作为第三人申请参加行政复议，或者由行政复议机构通知其作为第三人参加行政复议。"
     methods := [.literal, .systematic]
     conclusion := "申请人以外的同被申请行政复议的行政行为或者行政复议案件处理结果有利害关系的公民、法人或者其他组织，可以作为第三人申请参加行政复议，或者由行政复议机构通知其作为第三人参加行政复议"
     scopeNote := "「可以……或者由……通知」为两种参加方式，以同被申请行政行为或者案件处理结果有利害关系作 established 主导择一析取的必要条失败关闭门控；参加方式为开放列举由外部核定、不建有限枚举，授权不编码为义务、不臆造通知程序，门控未获确证时返回未定不越级，术语相对性限定本条第1款。"
     externalFacts := ["同被申请行政复议的行政行为或者行政复议案件处理结果有利害关系", "可以作为第三人申请参加行政复议", "由行政复议机构通知其作为第三人参加行政复议"] },
   fun hasInterestInActOrCaseResult mayApplyAsThirdPartyOrIsNotifiedByOffice => if hasInterestInActOrCaseResult = .established then mayApplyAsThirdPartyOrIsNotifiedByOffice else .undetermined⟩

/-- 第三人不参加行政复议，不影响行政复议案件的审理 -/
@[legal_model] def art16NoEffectOfThirdPartyNonParticipation : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 16) "2"
       "第三人不参加行政复议，不影响行政复议案件的审理。"
     methods := [.literal, .systematic]
     conclusion := "第三人不参加行政复议，不影响行政复议案件的审理"
     scopeNote := "「不影响」为独立性规范，作以第三人不参加成立为触发的恒等映射；不以 .not 倒置、不把范围外未定编码为禁止或程序加速，也不外推为第三人权利放弃或既判力结论，开放概念由外部核定，术语相对性限定本条第2款，与前款参加方式分列不互推。"
     externalFacts := ["第三人不参加行政复议", "不影响行政复议案件的审理"] },
   fun thirdPartyDoesNotParticipate caseReviewNotAffected => if thirdPartyDoesNotParticipate = .established then caseReviewNotAffected else .undetermined⟩

/-- 申请人、第三人可以委托一至二名律师、基层法律服务工作者或者其他代理人代为参加行政复议 -/
@[legal_model] def art17AgentAppointment : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 17) "1"
       "申请人、第三人可以委托一至二名律师、基层法律服务工作者或者其他代理人代为参加行政复议。"
     methods := [.literal, .systematic]
     conclusion := "申请人、第三人可以委托一至二名律师、基层法律服务工作者或者其他代理人代为参加行政复议"
     scopeNote := "「可以委托」为裁量授权，以申请人或者第三人主体作择一析取的必要条失败关闭门控；一至二名与代理人类型为开放列举由外部核定、不建有限枚举，授权不编码为义务、不臆造委托手续（后款另定），门控未获确证时返回未定不越级，术语相对性限定本条第1款。"
     externalFacts := ["申请人、第三人", "可以委托一至二名律师、基层法律服务工作者或者其他代理人", "代为参加行政复议"] },
   fun applicantOrThirdParty mayEntrustOneOrTwoAgents => if applicantOrThirdParty = .established then mayEntrustOneOrTwoAgents else .undetermined⟩

/-- 申请人、第三人委托代理人的，应当向行政复议机构提交授权委托书、委托人及被委托人的身份证明文件。授权委托书应当载明委托事项、权限和期限。申请人、第三人变更或者解除代理人权限的，应当书面告知行政复议机构 -/
@[legal_model] def art17PowerOfAttorneyRequirements : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 17) "2"
       "申请人、第三人委托代理人的，应当向行政复议机构提交授权委托书、委托人及被委托人的身份证明文件。授权委托书应当载明委托事项、权限和期限。申请人、第三人变更或者解除代理人权限的，应当书面告知行政复议机构。"
     methods := [.literal, .systematic]
     conclusion := "申请人、第三人委托代理人的，应当向行政复议机构提交授权委托书、委托人及被委托人的身份证明文件。授权委托书应当载明委托事项、权限和期限。申请人、第三人变更或者解除代理人权限的，应当书面告知行政复议机构"
     scopeNote := "三句「应当」羁束义务并列合取、由 negated 主导：提交授权委托书与身份证明文件、载明委托事项权限和期限、变更或解除权限时书面告知；「书面」「期限」为形式与开放概念由外部核定，不臆造具体文件份数或期限天数，不把羁束义务弱化为可以，术语相对性限定本条第2款。"
     externalFacts := ["向行政复议机构提交授权委托书、委托人及被委托人的身份证明文件", "授权委托书应当载明委托事项、权限和期限", "变更或者解除代理人权限的，应当书面告知行政复议机构"] },
   fun submitsPowerOfAttorneyAndIdentityDocuments powerOfAttorneyStatesMattersAuthorityAndPeriod writtenNoticeOfChangeOrRevocation => (submitsPowerOfAttorneyAndIdentityDocuments).and ((powerOfAttorneyStatesMattersAuthorityAndPeriod).and (writtenNoticeOfChangeOrRevocation))⟩

/-- 符合法律援助条件的行政复议申请人申请法律援助的，法律援助机构应当依法为其提供法律援助 -/
@[legal_model] def art18LegalAidDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 18) "1"
       "符合法律援助条件的行政复议申请人申请法律援助的，法律援助机构应当依法为其提供法律援助。"
     methods := [.literal, .systematic]
     conclusion := "符合法律援助条件的行政复议申请人申请法律援助的，法律援助机构应当依法为其提供法律援助"
     scopeNote := "「应当」为羁束义务，以符合法律援助条件且提出申请两项合取为失败关闭门控；「法律援助条件」「依法」为转致与开放概念由外部核定，不臆造经济困难标准或援助程序，不把羁束义务弱化为可以，门控未获确证时返回未定不越级，术语相对性限定本条。"
     externalFacts := ["符合法律援助条件的行政复议申请人申请法律援助", "法律援助机构应当依法为其提供法律援助"] },
   fun applicantMeetsLegalAidConditionsAndApplies legalAidAgencyShallProvideLegalAid => if applicantMeetsLegalAidConditionsAndApplies = .established then legalAidAgencyShallProvideLegalAid else .undetermined⟩

/-- 公民、法人或者其他组织对行政行为不服申请行政复议的，作出行政行为的行政机关或者法律、法规、规章授权的组织是被申请人 -/
@[legal_model] def art19RespondentGeneralRule : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 19) "1"
       "公民、法人或者其他组织对行政行为不服申请行政复议的，作出行政行为的行政机关或者法律、法规、规章授权的组织是被申请人。"
     methods := [.literal, .systematic]
     conclusion := "公民、法人或者其他组织对行政行为不服申请行政复议的，作出行政行为的行政机关或者法律、法规、规章授权的组织是被申请人"
     scopeNote := "「是」为定义性归属，以对行政行为不服申请行政复议且作出行政行为的机关或授权组织为必要条失败关闭门控；主体作 established 主导择一析取由外部核定、不建有限枚举，不臆造职权承继或共同行为规则（后三款另定），门控未获确证时返回未定不越级，术语相对性限定本条第1款。"
     externalFacts := ["对行政行为不服申请行政复议", "作出行政行为的行政机关或者法律、法规、规章授权的组织是被申请人"] },
   fun administrativeAgencyOrAuthorisedOrganisationMadeTheAct isRespondent => if administrativeAgencyOrAuthorisedOrganisationMadeTheAct = .established then isRespondent else .undetermined⟩

/-- 两个以上行政机关以共同的名义作出同一行政行为的，共同作出行政行为的行政机关是被申请人 -/
@[legal_model] def art19JointRespondents : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 19) "2"
       "两个以上行政机关以共同的名义作出同一行政行为的，共同作出行政行为的行政机关是被申请人。"
     methods := [.literal, .systematic]
     conclusion := "两个以上行政机关以共同的名义作出同一行政行为的，共同作出行政行为的行政机关是被申请人"
     scopeNote := "「是」为定义性归属，以两个以上行政机关以共同名义作出同一行政行为为必要条失败关闭门控；「共同名义」「同一行政行为」为开放概念由外部核定，不臆造连带责任或代表规则，门控未获确证时返回未定不越级，术语相对性限定本条第2款。"
     externalFacts := ["两个以上行政机关以共同的名义作出同一行政行为", "共同作出行政行为的行政机关是被申请人"] },
   fun twoOrMoreAgenciesMadeSameActJointly jointAgenciesAreRespondents => if twoOrMoreAgenciesMadeSameActJointly = .established then jointAgenciesAreRespondents else .undetermined⟩

/-- 行政机关委托的组织作出行政行为的，委托的行政机关是被申请人 -/
@[legal_model] def art19EntrustedOrganisationRespondent : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 19) "3"
       "行政机关委托的组织作出行政行为的，委托的行政机关是被申请人。"
     methods := [.literal, .systematic]
     conclusion := "行政机关委托的组织作出行政行为的，委托的行政机关是被申请人"
     scopeNote := "「是」为定义性归属，以受委托组织作出行政行为为必要条失败关闭门控；委托关系与行为归属由外部核定，不外推委托范围合法性或责任分担，门控未获确证时返回未定不越级，术语相对性限定本条第3款。"
     externalFacts := ["行政机关委托的组织作出行政行为", "委托的行政机关是被申请人"] },
   fun entrustedOrganisationMadeAdministrativeAct entrustingAgencyIsRespondent => if entrustedOrganisationMadeAdministrativeAct = .established then entrustingAgencyIsRespondent else .undetermined⟩

/-- 作出行政行为的行政机关被撤销或者职权变更的，继续行使其职权的行政机关是被申请人 -/
@[legal_model] def art19SuccessorRespondentOnAbolition : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 19) "4"
       "作出行政行为的行政机关被撤销或者职权变更的，继续行使其职权的行政机关是被申请人。"
     methods := [.literal, .systematic]
     conclusion := "作出行政行为的行政机关被撤销或者职权变更的，继续行使其职权的行政机关是被申请人"
     scopeNote := "「是」为定义性归属，以原机关被撤销或者职权变更作 established 主导择一析取、且存在继续行使其职权的行政机关两项合取为失败关闭门控；原机关被撤销且无职权承继机关时本条未设明文，按范围外未定铁律保持 undetermined，不编码为「无被申请人」也不臆造承继主体或上级机关兜底，该解释空白在模块注释、双语映射与专题记录披露，不作立法技术瑕疵定性；「职权变更」「继续行使其职权」为开放概念由外部核定，门控未获确证时返回未定不越级，术语相对性限定本条第4款。"
     externalFacts := ["作出行政行为的行政机关被撤销或者职权变更", "继续行使其职权的行政机关是被申请人"] },
   fun agencyAbolishedOrAuthorityChanged successorAgencyContinuingAuthority successorAgencyIsRespondent => if (agencyAbolishedOrAuthorityChanged).and (successorAgencyContinuingAuthority) = .established then successorAgencyIsRespondent else .undetermined⟩

theorem art2_scope_of_application_states :
    art2ScopeOfApplication.expected .established .established .established = .established ∧
    art2ScopeOfApplication.expected .established .established .negated = .negated ∧
    art2ScopeOfApplication.expected .established .established .undetermined = .undetermined := by decide

theorem art2_scope_of_application_established_iff (administrativeActInfringesLawfulRights : FactStatus) (applicationToReconsiderationAgency : FactStatus) (lawAppliesToCaseHandling : FactStatus) :
    art2ScopeOfApplication.expected administrativeActInfringesLawfulRights applicationToReconsiderationAgency lawAppliesToCaseHandling = .established ↔ ((administrativeActInfringesLawfulRights = .established ∧ applicationToReconsiderationAgency = .established) ∧ lawAppliesToCaseHandling = .established) := by
  cases administrativeActInfringesLawfulRights <;> cases applicationToReconsiderationAgency <;> cases lawAppliesToCaseHandling <;> decide

theorem art2_scope_of_application_negated_iff (administrativeActInfringesLawfulRights : FactStatus) (applicationToReconsiderationAgency : FactStatus) (lawAppliesToCaseHandling : FactStatus) :
    art2ScopeOfApplication.expected administrativeActInfringesLawfulRights applicationToReconsiderationAgency lawAppliesToCaseHandling = .negated ↔ ((administrativeActInfringesLawfulRights = .established ∧ applicationToReconsiderationAgency = .established) ∧ lawAppliesToCaseHandling = .negated) := by
  cases administrativeActInfringesLawfulRights <;> cases applicationToReconsiderationAgency <;> cases lawAppliesToCaseHandling <;> decide

theorem art2_scope_of_application_gate_undetermined_witness :
    art2ScopeOfApplication.expected .undetermined .established .established = .undetermined ∧
    art2ScopeOfApplication.expected .established .undetermined .established = .undetermined ∧
    art2ScopeOfApplication.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art2_scope_of_application_provision_article : art2ScopeOfApplication.provision.article = .ordinary 2 := by decide

theorem art2_administrative_act_includes_authorised_organisation_states :
    art2AdministrativeActIncludesAuthorisedOrganisation.expected .established .established = .established ∧
    art2AdministrativeActIncludesAuthorisedOrganisation.expected .established .negated = .negated ∧
    art2AdministrativeActIncludesAuthorisedOrganisation.expected .established .undetermined = .undetermined := by decide

theorem art2_administrative_act_includes_authorised_organisation_established_iff (organisationAuthorisedByLawsRegulationsOrRules : FactStatus) (actOfAuthorisedOrganisationIsAdministrativeAct : FactStatus) :
    art2AdministrativeActIncludesAuthorisedOrganisation.expected organisationAuthorisedByLawsRegulationsOrRules actOfAuthorisedOrganisationIsAdministrativeAct = .established ↔ (organisationAuthorisedByLawsRegulationsOrRules = .established ∧ actOfAuthorisedOrganisationIsAdministrativeAct = .established) := by
  cases organisationAuthorisedByLawsRegulationsOrRules <;> cases actOfAuthorisedOrganisationIsAdministrativeAct <;> decide

theorem art2_administrative_act_includes_authorised_organisation_negated_iff (organisationAuthorisedByLawsRegulationsOrRules : FactStatus) (actOfAuthorisedOrganisationIsAdministrativeAct : FactStatus) :
    art2AdministrativeActIncludesAuthorisedOrganisation.expected organisationAuthorisedByLawsRegulationsOrRules actOfAuthorisedOrganisationIsAdministrativeAct = .negated ↔ (organisationAuthorisedByLawsRegulationsOrRules = .established ∧ actOfAuthorisedOrganisationIsAdministrativeAct = .negated) := by
  cases organisationAuthorisedByLawsRegulationsOrRules <;> cases actOfAuthorisedOrganisationIsAdministrativeAct <;> decide

theorem art2_administrative_act_includes_authorised_organisation_gate_undetermined_witness :
    art2AdministrativeActIncludesAuthorisedOrganisation.expected .undetermined .established = .undetermined := by decide

theorem art2_administrative_act_includes_authorised_organisation_provision_article : art2AdministrativeActIncludesAuthorisedOrganisation.provision.article = .ordinary 2 := by decide

theorem art3_principles_of_reconsideration_work_states :
    art3PrinciplesOfReconsiderationWork.expected .established .established .established = .established ∧
    art3PrinciplesOfReconsiderationWork.expected .established .established .negated = .negated ∧
    art3PrinciplesOfReconsiderationWork.expected .established .established .undetermined = .undetermined := by decide

theorem art3_principles_of_reconsideration_work_established_iff (reconsiderationAgencyPerformsDuties : FactStatus) (lawfulFairOpenEfficientConvenientAndPeopleOriented : FactStatus) (correctsErrorsAndSafeguardsCorrectApplication : FactStatus) :
    art3PrinciplesOfReconsiderationWork.expected reconsiderationAgencyPerformsDuties lawfulFairOpenEfficientConvenientAndPeopleOriented correctsErrorsAndSafeguardsCorrectApplication = .established ↔ (reconsiderationAgencyPerformsDuties = .established ∧ (lawfulFairOpenEfficientConvenientAndPeopleOriented = .established ∧ correctsErrorsAndSafeguardsCorrectApplication = .established)) := by
  cases reconsiderationAgencyPerformsDuties <;> cases lawfulFairOpenEfficientConvenientAndPeopleOriented <;> cases correctsErrorsAndSafeguardsCorrectApplication <;> decide

theorem art3_principles_of_reconsideration_work_negated_iff (reconsiderationAgencyPerformsDuties : FactStatus) (lawfulFairOpenEfficientConvenientAndPeopleOriented : FactStatus) (correctsErrorsAndSafeguardsCorrectApplication : FactStatus) :
    art3PrinciplesOfReconsiderationWork.expected reconsiderationAgencyPerformsDuties lawfulFairOpenEfficientConvenientAndPeopleOriented correctsErrorsAndSafeguardsCorrectApplication = .negated ↔ (reconsiderationAgencyPerformsDuties = .established ∧ (lawfulFairOpenEfficientConvenientAndPeopleOriented = .negated ∨ correctsErrorsAndSafeguardsCorrectApplication = .negated)) := by
  cases reconsiderationAgencyPerformsDuties <;> cases lawfulFairOpenEfficientConvenientAndPeopleOriented <;> cases correctsErrorsAndSafeguardsCorrectApplication <;> decide

theorem art3_principles_of_reconsideration_work_gate_undetermined_witness :
    art3PrinciplesOfReconsiderationWork.expected .undetermined .established .established = .undetermined := by decide

theorem art3_principles_of_reconsideration_work_provision_article : art3PrinciplesOfReconsiderationWork.provision.article = .ordinary 3 := by decide

theorem art4_definition_of_reconsideration_agency_states :
    art4DefinitionOfReconsiderationAgency.expected .established .established .established = .established ∧
    art4DefinitionOfReconsiderationAgency.expected .established .established .negated = .negated ∧
    art4DefinitionOfReconsiderationAgency.expected .established .established .undetermined = .undetermined := by decide

theorem art4_definition_of_reconsideration_agency_established_iff (peopleGovernmentsAtOrAboveCountyLevel : FactStatus) (otherAgenciesPerformingReconsiderationDuties : FactStatus) (isReconsiderationAgency : FactStatus) :
    art4DefinitionOfReconsiderationAgency.expected peopleGovernmentsAtOrAboveCountyLevel otherAgenciesPerformingReconsiderationDuties isReconsiderationAgency = .established ↔ ((peopleGovernmentsAtOrAboveCountyLevel = .established ∨ otherAgenciesPerformingReconsiderationDuties = .established) ∧ isReconsiderationAgency = .established) := by
  cases peopleGovernmentsAtOrAboveCountyLevel <;> cases otherAgenciesPerformingReconsiderationDuties <;> cases isReconsiderationAgency <;> decide

theorem art4_definition_of_reconsideration_agency_negated_iff (peopleGovernmentsAtOrAboveCountyLevel : FactStatus) (otherAgenciesPerformingReconsiderationDuties : FactStatus) (isReconsiderationAgency : FactStatus) :
    art4DefinitionOfReconsiderationAgency.expected peopleGovernmentsAtOrAboveCountyLevel otherAgenciesPerformingReconsiderationDuties isReconsiderationAgency = .negated ↔ ((peopleGovernmentsAtOrAboveCountyLevel = .established ∨ otherAgenciesPerformingReconsiderationDuties = .established) ∧ isReconsiderationAgency = .negated) := by
  cases peopleGovernmentsAtOrAboveCountyLevel <;> cases otherAgenciesPerformingReconsiderationDuties <;> cases isReconsiderationAgency <;> decide

theorem art4_definition_of_reconsideration_agency_gate_undetermined_witness :
    art4DefinitionOfReconsiderationAgency.expected .established .undetermined .established = .established ∧
    art4DefinitionOfReconsiderationAgency.expected .undetermined .established .established = .established ∧
    art4DefinitionOfReconsiderationAgency.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art4_definition_of_reconsideration_agency_provision_article : art4DefinitionOfReconsiderationAgency.provision.article = .ordinary 4 := by decide

theorem art4_definition_of_reconsideration_office_states :
    art4DefinitionOfReconsiderationOffice.expected .established .established = .established ∧
    art4DefinitionOfReconsiderationOffice.expected .established .negated = .negated ∧
    art4DefinitionOfReconsiderationOffice.expected .established .undetermined = .undetermined := by decide

theorem art4_definition_of_reconsideration_office_established_iff (agencyOfficeHandlesReconsiderationMatters : FactStatus) (isReconsiderationOffice : FactStatus) :
    art4DefinitionOfReconsiderationOffice.expected agencyOfficeHandlesReconsiderationMatters isReconsiderationOffice = .established ↔ (agencyOfficeHandlesReconsiderationMatters = .established ∧ isReconsiderationOffice = .established) := by
  cases agencyOfficeHandlesReconsiderationMatters <;> cases isReconsiderationOffice <;> decide

theorem art4_definition_of_reconsideration_office_negated_iff (agencyOfficeHandlesReconsiderationMatters : FactStatus) (isReconsiderationOffice : FactStatus) :
    art4DefinitionOfReconsiderationOffice.expected agencyOfficeHandlesReconsiderationMatters isReconsiderationOffice = .negated ↔ (agencyOfficeHandlesReconsiderationMatters = .established ∧ isReconsiderationOffice = .negated) := by
  cases agencyOfficeHandlesReconsiderationMatters <;> cases isReconsiderationOffice <;> decide

theorem art4_definition_of_reconsideration_office_gate_undetermined_witness :
    art4DefinitionOfReconsiderationOffice.expected .undetermined .established = .undetermined := by decide

theorem art4_definition_of_reconsideration_office_provision_article : art4DefinitionOfReconsiderationOffice.provision.article = .ordinary 4 := by decide

theorem art4_office_also_handles_administrative_litigation_states :
    art4OfficeAlsoHandlesAdministrativeLitigation.expected .established .established = .established ∧
    art4OfficeAlsoHandlesAdministrativeLitigation.expected .established .negated = .negated ∧
    art4OfficeAlsoHandlesAdministrativeLitigation.expected .established .undetermined = .undetermined := by decide

theorem art4_office_also_handles_administrative_litigation_established_iff (isReconsiderationOffice : FactStatus) (organisesAdministrativeLitigationResponseOfAgency : FactStatus) :
    art4OfficeAlsoHandlesAdministrativeLitigation.expected isReconsiderationOffice organisesAdministrativeLitigationResponseOfAgency = .established ↔ (isReconsiderationOffice = .established ∧ organisesAdministrativeLitigationResponseOfAgency = .established) := by
  cases isReconsiderationOffice <;> cases organisesAdministrativeLitigationResponseOfAgency <;> decide

theorem art4_office_also_handles_administrative_litigation_negated_iff (isReconsiderationOffice : FactStatus) (organisesAdministrativeLitigationResponseOfAgency : FactStatus) :
    art4OfficeAlsoHandlesAdministrativeLitigation.expected isReconsiderationOffice organisesAdministrativeLitigationResponseOfAgency = .negated ↔ (isReconsiderationOffice = .established ∧ organisesAdministrativeLitigationResponseOfAgency = .negated) := by
  cases isReconsiderationOffice <;> cases organisesAdministrativeLitigationResponseOfAgency <;> decide

theorem art4_office_also_handles_administrative_litigation_gate_undetermined_witness :
    art4OfficeAlsoHandlesAdministrativeLitigation.expected .undetermined .established = .undetermined := by decide

theorem art4_office_also_handles_administrative_litigation_provision_article : art4OfficeAlsoHandlesAdministrativeLitigation.provision.article = .ordinary 4 := by decide

theorem art4_agency_support_and_safeguard_duty_states :
    art4AgencySupportAndSafeguardDuty.expected .established .established = .established ∧
    art4AgencySupportAndSafeguardDuty.expected .established .negated = .negated ∧
    art4AgencySupportAndSafeguardDuty.expected .established .undetermined = .undetermined := by decide

theorem art4_agency_support_and_safeguard_duty_established_iff (agencyStrengthensReconsiderationWork : FactStatus) (supportsAndSafeguardsOfficePerformance : FactStatus) :
    art4AgencySupportAndSafeguardDuty.expected agencyStrengthensReconsiderationWork supportsAndSafeguardsOfficePerformance = .established ↔ (agencyStrengthensReconsiderationWork = .established ∧ supportsAndSafeguardsOfficePerformance = .established) := by
  cases agencyStrengthensReconsiderationWork <;> cases supportsAndSafeguardsOfficePerformance <;> decide

theorem art4_agency_support_and_safeguard_duty_negated_iff (agencyStrengthensReconsiderationWork : FactStatus) (supportsAndSafeguardsOfficePerformance : FactStatus) :
    art4AgencySupportAndSafeguardDuty.expected agencyStrengthensReconsiderationWork supportsAndSafeguardsOfficePerformance = .negated ↔ (agencyStrengthensReconsiderationWork = .established ∧ supportsAndSafeguardsOfficePerformance = .negated) := by
  cases agencyStrengthensReconsiderationWork <;> cases supportsAndSafeguardsOfficePerformance <;> decide

theorem art4_agency_support_and_safeguard_duty_gate_undetermined_witness :
    art4AgencySupportAndSafeguardDuty.expected .undetermined .established = .undetermined := by decide

theorem art4_agency_support_and_safeguard_duty_provision_article : art4AgencySupportAndSafeguardDuty.provision.article = .ordinary 4 := by decide

theorem art4_superior_office_guidance_and_supervision_states :
    art4SuperiorOfficeGuidanceAndSupervision.expected .established .established = .established ∧
    art4SuperiorOfficeGuidanceAndSupervision.expected .established .negated = .negated ∧
    art4SuperiorOfficeGuidanceAndSupervision.expected .established .undetermined = .undetermined := by decide

theorem art4_superior_office_guidance_and_supervision_established_iff (superiorReconsiderationOffice : FactStatus) (guidesAndSupervisesSubordinateWork : FactStatus) :
    art4SuperiorOfficeGuidanceAndSupervision.expected superiorReconsiderationOffice guidesAndSupervisesSubordinateWork = .established ↔ (superiorReconsiderationOffice = .established ∧ guidesAndSupervisesSubordinateWork = .established) := by
  cases superiorReconsiderationOffice <;> cases guidesAndSupervisesSubordinateWork <;> decide

theorem art4_superior_office_guidance_and_supervision_negated_iff (superiorReconsiderationOffice : FactStatus) (guidesAndSupervisesSubordinateWork : FactStatus) :
    art4SuperiorOfficeGuidanceAndSupervision.expected superiorReconsiderationOffice guidesAndSupervisesSubordinateWork = .negated ↔ (superiorReconsiderationOffice = .established ∧ guidesAndSupervisesSubordinateWork = .negated) := by
  cases superiorReconsiderationOffice <;> cases guidesAndSupervisesSubordinateWork <;> decide

theorem art4_superior_office_guidance_and_supervision_gate_undetermined_witness :
    art4SuperiorOfficeGuidanceAndSupervision.expected .undetermined .established = .undetermined := by decide

theorem art4_superior_office_guidance_and_supervision_provision_article : art4SuperiorOfficeGuidanceAndSupervision.provision.article = .ordinary 4 := by decide

theorem art4_guiding_cases_authorisation_states :
    art4GuidingCasesAuthorisation.expected .established .established = .established ∧
    art4GuidingCasesAuthorisation.expected .established .negated = .negated ∧
    art4GuidingCasesAuthorisation.expected .established .undetermined = .undetermined := by decide

theorem art4_guiding_cases_authorisation_established_iff (stateCouncilReconsiderationOffice : FactStatus) (mayPublishGuidingCases : FactStatus) :
    art4GuidingCasesAuthorisation.expected stateCouncilReconsiderationOffice mayPublishGuidingCases = .established ↔ (stateCouncilReconsiderationOffice = .established ∧ mayPublishGuidingCases = .established) := by
  cases stateCouncilReconsiderationOffice <;> cases mayPublishGuidingCases <;> decide

theorem art4_guiding_cases_authorisation_negated_iff (stateCouncilReconsiderationOffice : FactStatus) (mayPublishGuidingCases : FactStatus) :
    art4GuidingCasesAuthorisation.expected stateCouncilReconsiderationOffice mayPublishGuidingCases = .negated ↔ (stateCouncilReconsiderationOffice = .established ∧ mayPublishGuidingCases = .negated) := by
  cases stateCouncilReconsiderationOffice <;> cases mayPublishGuidingCases <;> decide

theorem art4_guiding_cases_authorisation_gate_undetermined_witness :
    art4GuidingCasesAuthorisation.expected .undetermined .established = .undetermined := by decide

theorem art4_guiding_cases_authorisation_provision_article : art4GuidingCasesAuthorisation.provision.article = .ordinary 4 := by decide

theorem art5_mediation_authorisation_states :
    art5MediationAuthorisation.expected .established .established = .established ∧
    art5MediationAuthorisation.expected .established .negated = .negated ∧
    art5MediationAuthorisation.expected .established .undetermined = .undetermined := by decide

theorem art5_mediation_authorisation_established_iff (agencyHandlesReconsiderationCase : FactStatus) (mayConductMediation : FactStatus) :
    art5MediationAuthorisation.expected agencyHandlesReconsiderationCase mayConductMediation = .established ↔ (agencyHandlesReconsiderationCase = .established ∧ mayConductMediation = .established) := by
  cases agencyHandlesReconsiderationCase <;> cases mayConductMediation <;> decide

theorem art5_mediation_authorisation_negated_iff (agencyHandlesReconsiderationCase : FactStatus) (mayConductMediation : FactStatus) :
    art5MediationAuthorisation.expected agencyHandlesReconsiderationCase mayConductMediation = .negated ↔ (agencyHandlesReconsiderationCase = .established ∧ mayConductMediation = .negated) := by
  cases agencyHandlesReconsiderationCase <;> cases mayConductMediation <;> decide

theorem art5_mediation_authorisation_gate_undetermined_witness :
    art5MediationAuthorisation.expected .undetermined .established = .undetermined := by decide

theorem art5_mediation_authorisation_provision_article : art5MediationAuthorisation.provision.article = .ordinary 5 := by decide

theorem art5_mediation_principles_and_prohibitions_states :
    (art5MediationPrinciplesAndProhibitions.expected .established .established).1 = .established ∧ (art5MediationPrinciplesAndProhibitions.expected .established .established).2 = .established ∧
    (art5MediationPrinciplesAndProhibitions.expected .negated .established).1 = .negated ∧ (art5MediationPrinciplesAndProhibitions.expected .negated .established).2 = .established ∧
    (art5MediationPrinciplesAndProhibitions.expected .undetermined .established).1 = .undetermined ∧ (art5MediationPrinciplesAndProhibitions.expected .undetermined .established).2 = .established ∧
    (art5MediationPrinciplesAndProhibitions.expected .established .undetermined).1 = .established ∧ (art5MediationPrinciplesAndProhibitions.expected .established .undetermined).2 = .undetermined := by decide

theorem art5_mediation_principles_and_prohibitions_components_distinct :
    (art5MediationPrinciplesAndProhibitions.expected .established .negated).1 = .established ∧ (art5MediationPrinciplesAndProhibitions.expected .established .negated).2 = .negated := by decide

theorem art5_mediation_principles_and_prohibitions_provision_article : art5MediationPrinciplesAndProhibitions.provision.article = .ordinary 5 := by decide

theorem art6_qualification_of_new_reconsideration_staff_states :
    art6QualificationOfNewReconsiderationStaff.expected .established .established .established = .established ∧
    art6QualificationOfNewReconsiderationStaff.expected .established .established .negated = .negated ∧
    art6QualificationOfNewReconsiderationStaff.expected .established .established .undetermined = .undetermined := by decide

theorem art6_qualification_of_new_reconsideration_staff_established_iff (firstTimeEngagesInReconsiderationWork : FactStatus) (passesNationalUnifiedLegalProfessionExam : FactStatus) (participatesInUnifiedPreServiceTraining : FactStatus) :
    art6QualificationOfNewReconsiderationStaff.expected firstTimeEngagesInReconsiderationWork passesNationalUnifiedLegalProfessionExam participatesInUnifiedPreServiceTraining = .established ↔ (firstTimeEngagesInReconsiderationWork = .established ∧ (passesNationalUnifiedLegalProfessionExam = .established ∧ participatesInUnifiedPreServiceTraining = .established)) := by
  cases firstTimeEngagesInReconsiderationWork <;> cases passesNationalUnifiedLegalProfessionExam <;> cases participatesInUnifiedPreServiceTraining <;> decide

theorem art6_qualification_of_new_reconsideration_staff_negated_iff (firstTimeEngagesInReconsiderationWork : FactStatus) (passesNationalUnifiedLegalProfessionExam : FactStatus) (participatesInUnifiedPreServiceTraining : FactStatus) :
    art6QualificationOfNewReconsiderationStaff.expected firstTimeEngagesInReconsiderationWork passesNationalUnifiedLegalProfessionExam participatesInUnifiedPreServiceTraining = .negated ↔ (firstTimeEngagesInReconsiderationWork = .established ∧ (passesNationalUnifiedLegalProfessionExam = .negated ∨ participatesInUnifiedPreServiceTraining = .negated)) := by
  cases firstTimeEngagesInReconsiderationWork <;> cases passesNationalUnifiedLegalProfessionExam <;> cases participatesInUnifiedPreServiceTraining <;> decide

theorem art6_qualification_of_new_reconsideration_staff_gate_undetermined_witness :
    art6QualificationOfNewReconsiderationStaff.expected .undetermined .established .established = .undetermined := by decide

theorem art6_qualification_of_new_reconsideration_staff_provision_article : art6QualificationOfNewReconsiderationStaff.provision.article = .ordinary 6 := by decide

theorem art6_staff_norms_and_assessment_duty_states :
    art6StaffNormsAndAssessmentDuty.expected .established .established .established = .established ∧
    art6StaffNormsAndAssessmentDuty.expected .established .established .negated = .negated ∧
    art6StaffNormsAndAssessmentDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art6_staff_norms_and_assessment_duty_established_iff (stateCouncilOfficeWithRelevantDepartments : FactStatus) (formulatesStaffWorkNorms : FactStatus) (strengthensBusinessAssessmentAndManagement : FactStatus) :
    art6StaffNormsAndAssessmentDuty.expected stateCouncilOfficeWithRelevantDepartments formulatesStaffWorkNorms strengthensBusinessAssessmentAndManagement = .established ↔ (stateCouncilOfficeWithRelevantDepartments = .established ∧ (formulatesStaffWorkNorms = .established ∧ strengthensBusinessAssessmentAndManagement = .established)) := by
  cases stateCouncilOfficeWithRelevantDepartments <;> cases formulatesStaffWorkNorms <;> cases strengthensBusinessAssessmentAndManagement <;> decide

theorem art6_staff_norms_and_assessment_duty_negated_iff (stateCouncilOfficeWithRelevantDepartments : FactStatus) (formulatesStaffWorkNorms : FactStatus) (strengthensBusinessAssessmentAndManagement : FactStatus) :
    art6StaffNormsAndAssessmentDuty.expected stateCouncilOfficeWithRelevantDepartments formulatesStaffWorkNorms strengthensBusinessAssessmentAndManagement = .negated ↔ (stateCouncilOfficeWithRelevantDepartments = .established ∧ (formulatesStaffWorkNorms = .negated ∨ strengthensBusinessAssessmentAndManagement = .negated)) := by
  cases stateCouncilOfficeWithRelevantDepartments <;> cases formulatesStaffWorkNorms <;> cases strengthensBusinessAssessmentAndManagement <;> decide

theorem art6_staff_norms_and_assessment_duty_gate_undetermined_witness :
    art6StaffNormsAndAssessmentDuty.expected .undetermined .established .established = .undetermined := by decide

theorem art6_staff_norms_and_assessment_duty_provision_article : art6StaffNormsAndAssessmentDuty.provision.article = .ordinary 6 := by decide

theorem art7_staffing_and_facility_support_duty_states :
    art7StaffingAndFacilitySupportDuty.expected .established .established .established = .established ∧
    art7StaffingAndFacilitySupportDuty.expected .established .established .negated = .negated ∧
    art7StaffingAndFacilitySupportDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art7_staffing_and_facility_support_duty_established_iff (agencyEnsuresStaffingMatchesTasks : FactStatus) (improvesProfessionalQuality : FactStatus) (guaranteesPremisesAndEquipmentAsNeeded : FactStatus) :
    art7StaffingAndFacilitySupportDuty.expected agencyEnsuresStaffingMatchesTasks improvesProfessionalQuality guaranteesPremisesAndEquipmentAsNeeded = .established ↔ (agencyEnsuresStaffingMatchesTasks = .established ∧ (improvesProfessionalQuality = .established ∧ guaranteesPremisesAndEquipmentAsNeeded = .established)) := by
  cases agencyEnsuresStaffingMatchesTasks <;> cases improvesProfessionalQuality <;> cases guaranteesPremisesAndEquipmentAsNeeded <;> decide

theorem art7_staffing_and_facility_support_duty_negated_iff (agencyEnsuresStaffingMatchesTasks : FactStatus) (improvesProfessionalQuality : FactStatus) (guaranteesPremisesAndEquipmentAsNeeded : FactStatus) :
    art7StaffingAndFacilitySupportDuty.expected agencyEnsuresStaffingMatchesTasks improvesProfessionalQuality guaranteesPremisesAndEquipmentAsNeeded = .negated ↔ (agencyEnsuresStaffingMatchesTasks = .established ∧ (improvesProfessionalQuality = .negated ∨ guaranteesPremisesAndEquipmentAsNeeded = .negated)) := by
  cases agencyEnsuresStaffingMatchesTasks <;> cases improvesProfessionalQuality <;> cases guaranteesPremisesAndEquipmentAsNeeded <;> decide

theorem art7_staffing_and_facility_support_duty_gate_undetermined_witness :
    art7StaffingAndFacilitySupportDuty.expected .undetermined .established .established = .undetermined := by decide

theorem art7_staffing_and_facility_support_duty_provision_article : art7StaffingAndFacilitySupportDuty.provision.article = .ordinary 7 := by decide

theorem art7_budget_inclusion_duty_states :
    art7BudgetInclusionDuty.expected .established .established = .established ∧
    art7BudgetInclusionDuty.expected .established .negated = .negated ∧
    art7BudgetInclusionDuty.expected .established .undetermined = .undetermined := by decide

theorem art7_budget_inclusion_duty_established_iff (peopleGovernmentsAtOrAboveCountyLevel : FactStatus) (includesReconsiderationWorkFundsInBudget : FactStatus) :
    art7BudgetInclusionDuty.expected peopleGovernmentsAtOrAboveCountyLevel includesReconsiderationWorkFundsInBudget = .established ↔ (peopleGovernmentsAtOrAboveCountyLevel = .established ∧ includesReconsiderationWorkFundsInBudget = .established) := by
  cases peopleGovernmentsAtOrAboveCountyLevel <;> cases includesReconsiderationWorkFundsInBudget <;> decide

theorem art7_budget_inclusion_duty_negated_iff (peopleGovernmentsAtOrAboveCountyLevel : FactStatus) (includesReconsiderationWorkFundsInBudget : FactStatus) :
    art7BudgetInclusionDuty.expected peopleGovernmentsAtOrAboveCountyLevel includesReconsiderationWorkFundsInBudget = .negated ↔ (peopleGovernmentsAtOrAboveCountyLevel = .established ∧ includesReconsiderationWorkFundsInBudget = .negated) := by
  cases peopleGovernmentsAtOrAboveCountyLevel <;> cases includesReconsiderationWorkFundsInBudget <;> decide

theorem art7_budget_inclusion_duty_gate_undetermined_witness :
    art7BudgetInclusionDuty.expected .undetermined .established = .undetermined := by decide

theorem art7_budget_inclusion_duty_provision_article : art7BudgetInclusionDuty.provision.article = .ordinary 7 := by decide

theorem art8_informatisation_duty_states :
    art8InformatisationDuty.expected .established .established .established = .established ∧
    art8InformatisationDuty.expected .established .established .negated = .negated ∧
    art8InformatisationDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art8_informatisation_duty_established_iff (agencyStrengthensInformatisation : FactStatus) (facilitatesApplicationAndParticipation : FactStatus) (improvesWorkQualityAndEfficiency : FactStatus) :
    art8InformatisationDuty.expected agencyStrengthensInformatisation facilitatesApplicationAndParticipation improvesWorkQualityAndEfficiency = .established ↔ (agencyStrengthensInformatisation = .established ∧ (facilitatesApplicationAndParticipation = .established ∧ improvesWorkQualityAndEfficiency = .established)) := by
  cases agencyStrengthensInformatisation <;> cases facilitatesApplicationAndParticipation <;> cases improvesWorkQualityAndEfficiency <;> decide

theorem art8_informatisation_duty_negated_iff (agencyStrengthensInformatisation : FactStatus) (facilitatesApplicationAndParticipation : FactStatus) (improvesWorkQualityAndEfficiency : FactStatus) :
    art8InformatisationDuty.expected agencyStrengthensInformatisation facilitatesApplicationAndParticipation improvesWorkQualityAndEfficiency = .negated ↔ (agencyStrengthensInformatisation = .established ∧ (facilitatesApplicationAndParticipation = .negated ∨ improvesWorkQualityAndEfficiency = .negated)) := by
  cases agencyStrengthensInformatisation <;> cases facilitatesApplicationAndParticipation <;> cases improvesWorkQualityAndEfficiency <;> decide

theorem art8_informatisation_duty_gate_undetermined_witness :
    art8InformatisationDuty.expected .undetermined .established .established = .undetermined := by decide

theorem art8_informatisation_duty_provision_article : art8InformatisationDuty.provision.article = .ordinary 8 := by decide

theorem art10_right_to_litigation_with_final_decision_exception_states :
    (art10RightToLitigationWithFinalDecisionException.expected .established .established .established).1 = .established ∧ (art10RightToLitigationWithFinalDecisionException.expected .established .established .established).2 = .established ∧
    (art10RightToLitigationWithFinalDecisionException.expected .established .negated .established).1 = .negated ∧ (art10RightToLitigationWithFinalDecisionException.expected .established .negated .established).2 = .established ∧
    (art10RightToLitigationWithFinalDecisionException.expected .established .undetermined .established).1 = .undetermined ∧ (art10RightToLitigationWithFinalDecisionException.expected .established .undetermined .established).2 = .established ∧
    (art10RightToLitigationWithFinalDecisionException.expected .established .established .undetermined).1 = .established ∧ (art10RightToLitigationWithFinalDecisionException.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art10_right_to_litigation_with_final_decision_exception_components_distinct :
    (art10RightToLitigationWithFinalDecisionException.expected .established .established .negated).1 = .established ∧ (art10RightToLitigationWithFinalDecisionException.expected .established .established .negated).2 = .undetermined := by decide

theorem art10_right_to_litigation_with_final_decision_exception_gate_undetermined_witness :
    (art10RightToLitigationWithFinalDecisionException.expected .undetermined .established .established).1 = .undetermined ∧ (art10RightToLitigationWithFinalDecisionException.expected .undetermined .established .established).2 = .established ∧
    (art10RightToLitigationWithFinalDecisionException.expected .established .established .undetermined).1 = .established ∧ (art10RightToLitigationWithFinalDecisionException.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art10_right_to_litigation_with_final_decision_exception_provision_article : art10RightToLitigationWithFinalDecisionException.provision.article = .ordinary 10 := by decide

theorem art11_scope_of_reconsideration_application_states :
    art11ScopeOfReconsiderationApplication.expected .established .established = .established ∧
    art11ScopeOfReconsiderationApplication.expected .established .negated = .negated ∧
    art11ScopeOfReconsiderationApplication.expected .established .undetermined = .undetermined := by decide

theorem art11_scope_of_reconsideration_application_established_iff (statutoryCircumstancesForApplication : FactStatus) (mayApplyForReconsiderationUnderThisLaw : FactStatus) :
    art11ScopeOfReconsiderationApplication.expected statutoryCircumstancesForApplication mayApplyForReconsiderationUnderThisLaw = .established ↔ (statutoryCircumstancesForApplication = .established ∧ mayApplyForReconsiderationUnderThisLaw = .established) := by
  cases statutoryCircumstancesForApplication <;> cases mayApplyForReconsiderationUnderThisLaw <;> decide

theorem art11_scope_of_reconsideration_application_negated_iff (statutoryCircumstancesForApplication : FactStatus) (mayApplyForReconsiderationUnderThisLaw : FactStatus) :
    art11ScopeOfReconsiderationApplication.expected statutoryCircumstancesForApplication mayApplyForReconsiderationUnderThisLaw = .negated ↔ (statutoryCircumstancesForApplication = .established ∧ mayApplyForReconsiderationUnderThisLaw = .negated) := by
  cases statutoryCircumstancesForApplication <;> cases mayApplyForReconsiderationUnderThisLaw <;> decide

theorem art11_scope_of_reconsideration_application_gate_undetermined_witness :
    art11ScopeOfReconsiderationApplication.expected .undetermined .established = .undetermined := by decide

theorem art11_scope_of_reconsideration_application_provision_article : art11ScopeOfReconsiderationApplication.provision.article = .ordinary 11 := by decide

theorem art12_exclusion_of_normative_documents_states :
    art12ExclusionOfNormativeDocuments.expected .established .established = .established ∧
    art12ExclusionOfNormativeDocuments.expected .established .negated = .negated ∧
    art12ExclusionOfNormativeDocuments.expected .established .undetermined = .undetermined := by decide

theorem art12_exclusion_of_normative_documents_established_iff (itemIsAdministrativeRegulationRuleOrNormativeDocument : FactStatus) (itemExcludedFromReconsiderationScope : FactStatus) :
    art12ExclusionOfNormativeDocuments.expected itemIsAdministrativeRegulationRuleOrNormativeDocument itemExcludedFromReconsiderationScope = .established ↔ (itemIsAdministrativeRegulationRuleOrNormativeDocument = .established ∧ itemExcludedFromReconsiderationScope = .established) := by
  cases itemIsAdministrativeRegulationRuleOrNormativeDocument <;> cases itemExcludedFromReconsiderationScope <;> decide

theorem art12_exclusion_of_normative_documents_negated_iff (itemIsAdministrativeRegulationRuleOrNormativeDocument : FactStatus) (itemExcludedFromReconsiderationScope : FactStatus) :
    art12ExclusionOfNormativeDocuments.expected itemIsAdministrativeRegulationRuleOrNormativeDocument itemExcludedFromReconsiderationScope = .negated ↔ (itemIsAdministrativeRegulationRuleOrNormativeDocument = .established ∧ itemExcludedFromReconsiderationScope = .negated) := by
  cases itemIsAdministrativeRegulationRuleOrNormativeDocument <;> cases itemExcludedFromReconsiderationScope <;> decide

theorem art12_exclusion_of_normative_documents_gate_undetermined_witness :
    art12ExclusionOfNormativeDocuments.expected .undetermined .established = .undetermined := by decide

theorem art12_exclusion_of_normative_documents_provision_article : art12ExclusionOfNormativeDocuments.provision.article = .ordinary 12 := by decide

theorem art12_exclusion_of_internal_personnel_decisions_states :
    art12ExclusionOfInternalPersonnelDecisions.expected .established .established = .established ∧
    art12ExclusionOfInternalPersonnelDecisions.expected .established .negated = .negated ∧
    art12ExclusionOfInternalPersonnelDecisions.expected .established .undetermined = .undetermined := by decide

theorem art12_exclusion_of_internal_personnel_decisions_established_iff (agencyRewardPunishmentAppointmentOrRemovalDecision : FactStatus) (itemExcludedFromReconsiderationScope : FactStatus) :
    art12ExclusionOfInternalPersonnelDecisions.expected agencyRewardPunishmentAppointmentOrRemovalDecision itemExcludedFromReconsiderationScope = .established ↔ (agencyRewardPunishmentAppointmentOrRemovalDecision = .established ∧ itemExcludedFromReconsiderationScope = .established) := by
  cases agencyRewardPunishmentAppointmentOrRemovalDecision <;> cases itemExcludedFromReconsiderationScope <;> decide

theorem art12_exclusion_of_internal_personnel_decisions_negated_iff (agencyRewardPunishmentAppointmentOrRemovalDecision : FactStatus) (itemExcludedFromReconsiderationScope : FactStatus) :
    art12ExclusionOfInternalPersonnelDecisions.expected agencyRewardPunishmentAppointmentOrRemovalDecision itemExcludedFromReconsiderationScope = .negated ↔ (agencyRewardPunishmentAppointmentOrRemovalDecision = .established ∧ itemExcludedFromReconsiderationScope = .negated) := by
  cases agencyRewardPunishmentAppointmentOrRemovalDecision <;> cases itemExcludedFromReconsiderationScope <;> decide

theorem art12_exclusion_of_internal_personnel_decisions_gate_undetermined_witness :
    art12ExclusionOfInternalPersonnelDecisions.expected .undetermined .established = .undetermined := by decide

theorem art12_exclusion_of_internal_personnel_decisions_provision_article : art12ExclusionOfInternalPersonnelDecisions.provision.article = .ordinary 12 := by decide

theorem art12_exclusion_of_mediation_of_civil_disputes_states :
    art12ExclusionOfMediationOfCivilDisputes.expected .established .established = .established ∧
    art12ExclusionOfMediationOfCivilDisputes.expected .established .negated = .negated ∧
    art12ExclusionOfMediationOfCivilDisputes.expected .established .undetermined = .undetermined := by decide

theorem art12_exclusion_of_mediation_of_civil_disputes_established_iff (administrativeAgencyMediationOfCivilDisputes : FactStatus) (itemExcludedFromReconsiderationScope : FactStatus) :
    art12ExclusionOfMediationOfCivilDisputes.expected administrativeAgencyMediationOfCivilDisputes itemExcludedFromReconsiderationScope = .established ↔ (administrativeAgencyMediationOfCivilDisputes = .established ∧ itemExcludedFromReconsiderationScope = .established) := by
  cases administrativeAgencyMediationOfCivilDisputes <;> cases itemExcludedFromReconsiderationScope <;> decide

theorem art12_exclusion_of_mediation_of_civil_disputes_negated_iff (administrativeAgencyMediationOfCivilDisputes : FactStatus) (itemExcludedFromReconsiderationScope : FactStatus) :
    art12ExclusionOfMediationOfCivilDisputes.expected administrativeAgencyMediationOfCivilDisputes itemExcludedFromReconsiderationScope = .negated ↔ (administrativeAgencyMediationOfCivilDisputes = .established ∧ itemExcludedFromReconsiderationScope = .negated) := by
  cases administrativeAgencyMediationOfCivilDisputes <;> cases itemExcludedFromReconsiderationScope <;> decide

theorem art12_exclusion_of_mediation_of_civil_disputes_gate_undetermined_witness :
    art12ExclusionOfMediationOfCivilDisputes.expected .undetermined .established = .undetermined := by decide

theorem art12_exclusion_of_mediation_of_civil_disputes_provision_article : art12ExclusionOfMediationOfCivilDisputes.provision.article = .ordinary 12 := by decide

theorem art13_incidental_review_application_states :
    art13IncidentalReviewApplication.expected .established .established .established = .established ∧
    art13IncidentalReviewApplication.expected .established .established .negated = .negated ∧
    art13IncidentalReviewApplication.expected .established .established .undetermined = .undetermined := by decide

theorem art13_incidental_review_application_established_iff (believesNormativeDocumentUnlawful : FactStatus) (appliesForReconsiderationOfAdministrativeAct : FactStatus) (mayJointlyApplyForIncidentalReview : FactStatus) :
    art13IncidentalReviewApplication.expected believesNormativeDocumentUnlawful appliesForReconsiderationOfAdministrativeAct mayJointlyApplyForIncidentalReview = .established ↔ ((believesNormativeDocumentUnlawful = .established ∧ appliesForReconsiderationOfAdministrativeAct = .established) ∧ mayJointlyApplyForIncidentalReview = .established) := by
  cases believesNormativeDocumentUnlawful <;> cases appliesForReconsiderationOfAdministrativeAct <;> cases mayJointlyApplyForIncidentalReview <;> decide

theorem art13_incidental_review_application_negated_iff (believesNormativeDocumentUnlawful : FactStatus) (appliesForReconsiderationOfAdministrativeAct : FactStatus) (mayJointlyApplyForIncidentalReview : FactStatus) :
    art13IncidentalReviewApplication.expected believesNormativeDocumentUnlawful appliesForReconsiderationOfAdministrativeAct mayJointlyApplyForIncidentalReview = .negated ↔ ((believesNormativeDocumentUnlawful = .established ∧ appliesForReconsiderationOfAdministrativeAct = .established) ∧ mayJointlyApplyForIncidentalReview = .negated) := by
  cases believesNormativeDocumentUnlawful <;> cases appliesForReconsiderationOfAdministrativeAct <;> cases mayJointlyApplyForIncidentalReview <;> decide

theorem art13_incidental_review_application_gate_undetermined_witness :
    art13IncidentalReviewApplication.expected .established .undetermined .established = .undetermined ∧
    art13IncidentalReviewApplication.expected .undetermined .established .established = .undetermined ∧
    art13IncidentalReviewApplication.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art13_incidental_review_application_provision_article : art13IncidentalReviewApplication.provision.article = .ordinary 13 := by decide

theorem art13_regulations_excluded_from_incidental_review_states :
    art13RegulationsExcludedFromIncidentalReview.expected .established .established = .established ∧
    art13RegulationsExcludedFromIncidentalReview.expected .established .negated = .negated ∧
    art13RegulationsExcludedFromIncidentalReview.expected .established .undetermined = .undetermined := by decide

theorem art13_regulations_excluded_from_incidental_review_established_iff (documentIsRegulation : FactStatus) (excludedFromIncidentalReviewList : FactStatus) :
    art13RegulationsExcludedFromIncidentalReview.expected documentIsRegulation excludedFromIncidentalReviewList = .established ↔ (documentIsRegulation = .established ∧ excludedFromIncidentalReviewList = .established) := by
  cases documentIsRegulation <;> cases excludedFromIncidentalReviewList <;> decide

theorem art13_regulations_excluded_from_incidental_review_negated_iff (documentIsRegulation : FactStatus) (excludedFromIncidentalReviewList : FactStatus) :
    art13RegulationsExcludedFromIncidentalReview.expected documentIsRegulation excludedFromIncidentalReviewList = .negated ↔ (documentIsRegulation = .established ∧ excludedFromIncidentalReviewList = .negated) := by
  cases documentIsRegulation <;> cases excludedFromIncidentalReviewList <;> decide

theorem art13_regulations_excluded_from_incidental_review_gate_undetermined_witness :
    art13RegulationsExcludedFromIncidentalReview.expected .undetermined .established = .undetermined := by decide

theorem art13_regulations_excluded_from_incidental_review_provision_article : art13RegulationsExcludedFromIncidentalReview.provision.article = .ordinary 13 := by decide

theorem art13_review_of_regulations_according_to_laws_states :
    art13ReviewOfRegulationsAccordingToLaws.expected .established .established = .established ∧
    art13ReviewOfRegulationsAccordingToLaws.expected .established .negated = .negated ∧
    art13ReviewOfRegulationsAccordingToLaws.expected .established .undetermined = .undetermined := by decide

theorem art13_review_of_regulations_according_to_laws_established_iff (reviewOfRegulations : FactStatus) (conductedAccordingToLawsAndAdministrativeRegulations : FactStatus) :
    art13ReviewOfRegulationsAccordingToLaws.expected reviewOfRegulations conductedAccordingToLawsAndAdministrativeRegulations = .established ↔ (reviewOfRegulations = .established ∧ conductedAccordingToLawsAndAdministrativeRegulations = .established) := by
  cases reviewOfRegulations <;> cases conductedAccordingToLawsAndAdministrativeRegulations <;> decide

theorem art13_review_of_regulations_according_to_laws_negated_iff (reviewOfRegulations : FactStatus) (conductedAccordingToLawsAndAdministrativeRegulations : FactStatus) :
    art13ReviewOfRegulationsAccordingToLaws.expected reviewOfRegulations conductedAccordingToLawsAndAdministrativeRegulations = .negated ↔ (reviewOfRegulations = .established ∧ conductedAccordingToLawsAndAdministrativeRegulations = .negated) := by
  cases reviewOfRegulations <;> cases conductedAccordingToLawsAndAdministrativeRegulations <;> decide

theorem art13_review_of_regulations_according_to_laws_gate_undetermined_witness :
    art13ReviewOfRegulationsAccordingToLaws.expected .undetermined .established = .undetermined := by decide

theorem art13_review_of_regulations_according_to_laws_provision_article : art13ReviewOfRegulationsAccordingToLaws.provision.article = .ordinary 13 := by decide

theorem art14_definition_of_applicant_states :
    art14DefinitionOfApplicant.expected .established .established = .established ∧
    art14DefinitionOfApplicant.expected .established .negated = .negated ∧
    art14DefinitionOfApplicant.expected .established .undetermined = .undetermined := by decide

theorem art14_definition_of_applicant_established_iff (appliesForReconsiderationUnderThisLaw : FactStatus) (isApplicant : FactStatus) :
    art14DefinitionOfApplicant.expected appliesForReconsiderationUnderThisLaw isApplicant = .established ↔ (appliesForReconsiderationUnderThisLaw = .established ∧ isApplicant = .established) := by
  cases appliesForReconsiderationUnderThisLaw <;> cases isApplicant <;> decide

theorem art14_definition_of_applicant_negated_iff (appliesForReconsiderationUnderThisLaw : FactStatus) (isApplicant : FactStatus) :
    art14DefinitionOfApplicant.expected appliesForReconsiderationUnderThisLaw isApplicant = .negated ↔ (appliesForReconsiderationUnderThisLaw = .established ∧ isApplicant = .negated) := by
  cases appliesForReconsiderationUnderThisLaw <;> cases isApplicant <;> decide

theorem art14_definition_of_applicant_gate_undetermined_witness :
    art14DefinitionOfApplicant.expected .undetermined .established = .undetermined := by decide

theorem art14_definition_of_applicant_provision_article : art14DefinitionOfApplicant.provision.article = .ordinary 14 := by decide

theorem art14_succession_of_applicant_right_states :
    art14SuccessionOfApplicantRight.expected .established .established = .established ∧
    art14SuccessionOfApplicantRight.expected .established .negated = .negated ∧
    art14SuccessionOfApplicantRight.expected .established .undetermined = .undetermined := by decide

theorem art14_succession_of_applicant_right_established_iff (closeRelativesOfDeceasedCitizenOrSuccessorOfTerminatedEntity : FactStatus) (mayApplyForReconsideration : FactStatus) :
    art14SuccessionOfApplicantRight.expected closeRelativesOfDeceasedCitizenOrSuccessorOfTerminatedEntity mayApplyForReconsideration = .established ↔ (closeRelativesOfDeceasedCitizenOrSuccessorOfTerminatedEntity = .established ∧ mayApplyForReconsideration = .established) := by
  cases closeRelativesOfDeceasedCitizenOrSuccessorOfTerminatedEntity <;> cases mayApplyForReconsideration <;> decide

theorem art14_succession_of_applicant_right_negated_iff (closeRelativesOfDeceasedCitizenOrSuccessorOfTerminatedEntity : FactStatus) (mayApplyForReconsideration : FactStatus) :
    art14SuccessionOfApplicantRight.expected closeRelativesOfDeceasedCitizenOrSuccessorOfTerminatedEntity mayApplyForReconsideration = .negated ↔ (closeRelativesOfDeceasedCitizenOrSuccessorOfTerminatedEntity = .established ∧ mayApplyForReconsideration = .negated) := by
  cases closeRelativesOfDeceasedCitizenOrSuccessorOfTerminatedEntity <;> cases mayApplyForReconsideration <;> decide

theorem art14_succession_of_applicant_right_gate_undetermined_witness :
    art14SuccessionOfApplicantRight.expected .undetermined .established = .undetermined := by decide

theorem art14_succession_of_applicant_right_provision_article : art14SuccessionOfApplicantRight.provision.article = .ordinary 14 := by decide

theorem art14_legal_representative_application_states :
    art14LegalRepresentativeApplication.expected .established .established = .established ∧
    art14LegalRepresentativeApplication.expected .established .negated = .negated ∧
    art14LegalRepresentativeApplication.expected .established .undetermined = .undetermined := by decide

theorem art14_legal_representative_application_established_iff (citizenWithNoOrLimitedCivilCapacity : FactStatus) (legalRepresentativeMayApplyOnBehalf : FactStatus) :
    art14LegalRepresentativeApplication.expected citizenWithNoOrLimitedCivilCapacity legalRepresentativeMayApplyOnBehalf = .established ↔ (citizenWithNoOrLimitedCivilCapacity = .established ∧ legalRepresentativeMayApplyOnBehalf = .established) := by
  cases citizenWithNoOrLimitedCivilCapacity <;> cases legalRepresentativeMayApplyOnBehalf <;> decide

theorem art14_legal_representative_application_negated_iff (citizenWithNoOrLimitedCivilCapacity : FactStatus) (legalRepresentativeMayApplyOnBehalf : FactStatus) :
    art14LegalRepresentativeApplication.expected citizenWithNoOrLimitedCivilCapacity legalRepresentativeMayApplyOnBehalf = .negated ↔ (citizenWithNoOrLimitedCivilCapacity = .established ∧ legalRepresentativeMayApplyOnBehalf = .negated) := by
  cases citizenWithNoOrLimitedCivilCapacity <;> cases legalRepresentativeMayApplyOnBehalf <;> decide

theorem art14_legal_representative_application_gate_undetermined_witness :
    art14LegalRepresentativeApplication.expected .undetermined .established = .undetermined := by decide

theorem art14_legal_representative_application_provision_article : art14LegalRepresentativeApplication.provision.article = .ordinary 14 := by decide

theorem art15_representative_selection_states :
    art15RepresentativeSelection.expected .established .established = .established ∧
    art15RepresentativeSelection.expected .established .negated = .negated ∧
    art15RepresentativeSelection.expected .established .undetermined = .undetermined := by decide

theorem art15_representative_selection_established_iff (numerousApplicantsInSameCase : FactStatus) (applicantsMayElectRepresentatives : FactStatus) :
    art15RepresentativeSelection.expected numerousApplicantsInSameCase applicantsMayElectRepresentatives = .established ↔ (numerousApplicantsInSameCase = .established ∧ applicantsMayElectRepresentatives = .established) := by
  cases numerousApplicantsInSameCase <;> cases applicantsMayElectRepresentatives <;> decide

theorem art15_representative_selection_negated_iff (numerousApplicantsInSameCase : FactStatus) (applicantsMayElectRepresentatives : FactStatus) :
    art15RepresentativeSelection.expected numerousApplicantsInSameCase applicantsMayElectRepresentatives = .negated ↔ (numerousApplicantsInSameCase = .established ∧ applicantsMayElectRepresentatives = .negated) := by
  cases numerousApplicantsInSameCase <;> cases applicantsMayElectRepresentatives <;> decide

theorem art15_representative_selection_gate_undetermined_witness :
    art15RepresentativeSelection.expected .undetermined .established = .undetermined := by decide

theorem art15_representative_selection_provision_article : art15RepresentativeSelection.provision.article = .ordinary 15 := by decide

theorem art15_representative_acts_binding_and_consent_requirement_states :
    (art15RepresentativeActsBindingAndConsentRequirement.expected .established .established).1 = .established ∧ (art15RepresentativeActsBindingAndConsentRequirement.expected .established .established).2 = .established ∧
    (art15RepresentativeActsBindingAndConsentRequirement.expected .negated .established).1 = .negated ∧ (art15RepresentativeActsBindingAndConsentRequirement.expected .negated .established).2 = .established ∧
    (art15RepresentativeActsBindingAndConsentRequirement.expected .undetermined .established).1 = .undetermined ∧ (art15RepresentativeActsBindingAndConsentRequirement.expected .undetermined .established).2 = .established ∧
    (art15RepresentativeActsBindingAndConsentRequirement.expected .established .undetermined).1 = .established ∧ (art15RepresentativeActsBindingAndConsentRequirement.expected .established .undetermined).2 = .undetermined := by decide

theorem art15_representative_acts_binding_and_consent_requirement_components_distinct :
    (art15RepresentativeActsBindingAndConsentRequirement.expected .established .negated).1 = .established ∧ (art15RepresentativeActsBindingAndConsentRequirement.expected .established .negated).2 = .undetermined := by decide

theorem art15_representative_acts_binding_and_consent_requirement_gate_undetermined_witness :
    (art15RepresentativeActsBindingAndConsentRequirement.expected .established .undetermined).1 = .established ∧ (art15RepresentativeActsBindingAndConsentRequirement.expected .established .undetermined).2 = .undetermined := by decide

theorem art15_representative_acts_binding_and_consent_requirement_provision_article : art15RepresentativeActsBindingAndConsentRequirement.provision.article = .ordinary 15 := by decide

theorem art16_third_party_participation_states :
    art16ThirdPartyParticipation.expected .established .established = .established ∧
    art16ThirdPartyParticipation.expected .established .negated = .negated ∧
    art16ThirdPartyParticipation.expected .established .undetermined = .undetermined := by decide

theorem art16_third_party_participation_established_iff (hasInterestInActOrCaseResult : FactStatus) (mayApplyAsThirdPartyOrIsNotifiedByOffice : FactStatus) :
    art16ThirdPartyParticipation.expected hasInterestInActOrCaseResult mayApplyAsThirdPartyOrIsNotifiedByOffice = .established ↔ (hasInterestInActOrCaseResult = .established ∧ mayApplyAsThirdPartyOrIsNotifiedByOffice = .established) := by
  cases hasInterestInActOrCaseResult <;> cases mayApplyAsThirdPartyOrIsNotifiedByOffice <;> decide

theorem art16_third_party_participation_negated_iff (hasInterestInActOrCaseResult : FactStatus) (mayApplyAsThirdPartyOrIsNotifiedByOffice : FactStatus) :
    art16ThirdPartyParticipation.expected hasInterestInActOrCaseResult mayApplyAsThirdPartyOrIsNotifiedByOffice = .negated ↔ (hasInterestInActOrCaseResult = .established ∧ mayApplyAsThirdPartyOrIsNotifiedByOffice = .negated) := by
  cases hasInterestInActOrCaseResult <;> cases mayApplyAsThirdPartyOrIsNotifiedByOffice <;> decide

theorem art16_third_party_participation_gate_undetermined_witness :
    art16ThirdPartyParticipation.expected .undetermined .established = .undetermined := by decide

theorem art16_third_party_participation_provision_article : art16ThirdPartyParticipation.provision.article = .ordinary 16 := by decide

theorem art16_no_effect_of_third_party_non_participation_states :
    art16NoEffectOfThirdPartyNonParticipation.expected .established .established = .established ∧
    art16NoEffectOfThirdPartyNonParticipation.expected .established .negated = .negated ∧
    art16NoEffectOfThirdPartyNonParticipation.expected .established .undetermined = .undetermined := by decide

theorem art16_no_effect_of_third_party_non_participation_established_iff (thirdPartyDoesNotParticipate : FactStatus) (caseReviewNotAffected : FactStatus) :
    art16NoEffectOfThirdPartyNonParticipation.expected thirdPartyDoesNotParticipate caseReviewNotAffected = .established ↔ (thirdPartyDoesNotParticipate = .established ∧ caseReviewNotAffected = .established) := by
  cases thirdPartyDoesNotParticipate <;> cases caseReviewNotAffected <;> decide

theorem art16_no_effect_of_third_party_non_participation_negated_iff (thirdPartyDoesNotParticipate : FactStatus) (caseReviewNotAffected : FactStatus) :
    art16NoEffectOfThirdPartyNonParticipation.expected thirdPartyDoesNotParticipate caseReviewNotAffected = .negated ↔ (thirdPartyDoesNotParticipate = .established ∧ caseReviewNotAffected = .negated) := by
  cases thirdPartyDoesNotParticipate <;> cases caseReviewNotAffected <;> decide

theorem art16_no_effect_of_third_party_non_participation_gate_undetermined_witness :
    art16NoEffectOfThirdPartyNonParticipation.expected .undetermined .established = .undetermined := by decide

theorem art16_no_effect_of_third_party_non_participation_provision_article : art16NoEffectOfThirdPartyNonParticipation.provision.article = .ordinary 16 := by decide

theorem art17_agent_appointment_states :
    art17AgentAppointment.expected .established .established = .established ∧
    art17AgentAppointment.expected .established .negated = .negated ∧
    art17AgentAppointment.expected .established .undetermined = .undetermined := by decide

theorem art17_agent_appointment_established_iff (applicantOrThirdParty : FactStatus) (mayEntrustOneOrTwoAgents : FactStatus) :
    art17AgentAppointment.expected applicantOrThirdParty mayEntrustOneOrTwoAgents = .established ↔ (applicantOrThirdParty = .established ∧ mayEntrustOneOrTwoAgents = .established) := by
  cases applicantOrThirdParty <;> cases mayEntrustOneOrTwoAgents <;> decide

theorem art17_agent_appointment_negated_iff (applicantOrThirdParty : FactStatus) (mayEntrustOneOrTwoAgents : FactStatus) :
    art17AgentAppointment.expected applicantOrThirdParty mayEntrustOneOrTwoAgents = .negated ↔ (applicantOrThirdParty = .established ∧ mayEntrustOneOrTwoAgents = .negated) := by
  cases applicantOrThirdParty <;> cases mayEntrustOneOrTwoAgents <;> decide

theorem art17_agent_appointment_gate_undetermined_witness :
    art17AgentAppointment.expected .undetermined .established = .undetermined := by decide

theorem art17_agent_appointment_provision_article : art17AgentAppointment.provision.article = .ordinary 17 := by decide

theorem art17_power_of_attorney_requirements_states :
    art17PowerOfAttorneyRequirements.expected .established .established .established = .established ∧
    art17PowerOfAttorneyRequirements.expected .established .established .negated = .negated ∧
    art17PowerOfAttorneyRequirements.expected .established .established .undetermined = .undetermined := by decide

theorem art17_power_of_attorney_requirements_established_iff (submitsPowerOfAttorneyAndIdentityDocuments : FactStatus) (powerOfAttorneyStatesMattersAuthorityAndPeriod : FactStatus) (writtenNoticeOfChangeOrRevocation : FactStatus) :
    art17PowerOfAttorneyRequirements.expected submitsPowerOfAttorneyAndIdentityDocuments powerOfAttorneyStatesMattersAuthorityAndPeriod writtenNoticeOfChangeOrRevocation = .established ↔ (submitsPowerOfAttorneyAndIdentityDocuments = .established ∧ (powerOfAttorneyStatesMattersAuthorityAndPeriod = .established ∧ writtenNoticeOfChangeOrRevocation = .established)) := by
  cases submitsPowerOfAttorneyAndIdentityDocuments <;> cases powerOfAttorneyStatesMattersAuthorityAndPeriod <;> cases writtenNoticeOfChangeOrRevocation <;> decide

theorem art17_power_of_attorney_requirements_negated_iff (submitsPowerOfAttorneyAndIdentityDocuments : FactStatus) (powerOfAttorneyStatesMattersAuthorityAndPeriod : FactStatus) (writtenNoticeOfChangeOrRevocation : FactStatus) :
    art17PowerOfAttorneyRequirements.expected submitsPowerOfAttorneyAndIdentityDocuments powerOfAttorneyStatesMattersAuthorityAndPeriod writtenNoticeOfChangeOrRevocation = .negated ↔ (submitsPowerOfAttorneyAndIdentityDocuments = .negated ∨ (powerOfAttorneyStatesMattersAuthorityAndPeriod = .negated ∨ writtenNoticeOfChangeOrRevocation = .negated)) := by
  cases submitsPowerOfAttorneyAndIdentityDocuments <;> cases powerOfAttorneyStatesMattersAuthorityAndPeriod <;> cases writtenNoticeOfChangeOrRevocation <;> decide

theorem art17_power_of_attorney_requirements_provision_article : art17PowerOfAttorneyRequirements.provision.article = .ordinary 17 := by decide

theorem art18_legal_aid_duty_states :
    art18LegalAidDuty.expected .established .established = .established ∧
    art18LegalAidDuty.expected .established .negated = .negated ∧
    art18LegalAidDuty.expected .established .undetermined = .undetermined := by decide

theorem art18_legal_aid_duty_established_iff (applicantMeetsLegalAidConditionsAndApplies : FactStatus) (legalAidAgencyShallProvideLegalAid : FactStatus) :
    art18LegalAidDuty.expected applicantMeetsLegalAidConditionsAndApplies legalAidAgencyShallProvideLegalAid = .established ↔ (applicantMeetsLegalAidConditionsAndApplies = .established ∧ legalAidAgencyShallProvideLegalAid = .established) := by
  cases applicantMeetsLegalAidConditionsAndApplies <;> cases legalAidAgencyShallProvideLegalAid <;> decide

theorem art18_legal_aid_duty_negated_iff (applicantMeetsLegalAidConditionsAndApplies : FactStatus) (legalAidAgencyShallProvideLegalAid : FactStatus) :
    art18LegalAidDuty.expected applicantMeetsLegalAidConditionsAndApplies legalAidAgencyShallProvideLegalAid = .negated ↔ (applicantMeetsLegalAidConditionsAndApplies = .established ∧ legalAidAgencyShallProvideLegalAid = .negated) := by
  cases applicantMeetsLegalAidConditionsAndApplies <;> cases legalAidAgencyShallProvideLegalAid <;> decide

theorem art18_legal_aid_duty_gate_undetermined_witness :
    art18LegalAidDuty.expected .undetermined .established = .undetermined := by decide

theorem art18_legal_aid_duty_provision_article : art18LegalAidDuty.provision.article = .ordinary 18 := by decide

theorem art19_respondent_general_rule_states :
    art19RespondentGeneralRule.expected .established .established = .established ∧
    art19RespondentGeneralRule.expected .established .negated = .negated ∧
    art19RespondentGeneralRule.expected .established .undetermined = .undetermined := by decide

theorem art19_respondent_general_rule_established_iff (administrativeAgencyOrAuthorisedOrganisationMadeTheAct : FactStatus) (isRespondent : FactStatus) :
    art19RespondentGeneralRule.expected administrativeAgencyOrAuthorisedOrganisationMadeTheAct isRespondent = .established ↔ (administrativeAgencyOrAuthorisedOrganisationMadeTheAct = .established ∧ isRespondent = .established) := by
  cases administrativeAgencyOrAuthorisedOrganisationMadeTheAct <;> cases isRespondent <;> decide

theorem art19_respondent_general_rule_negated_iff (administrativeAgencyOrAuthorisedOrganisationMadeTheAct : FactStatus) (isRespondent : FactStatus) :
    art19RespondentGeneralRule.expected administrativeAgencyOrAuthorisedOrganisationMadeTheAct isRespondent = .negated ↔ (administrativeAgencyOrAuthorisedOrganisationMadeTheAct = .established ∧ isRespondent = .negated) := by
  cases administrativeAgencyOrAuthorisedOrganisationMadeTheAct <;> cases isRespondent <;> decide

theorem art19_respondent_general_rule_gate_undetermined_witness :
    art19RespondentGeneralRule.expected .undetermined .established = .undetermined := by decide

theorem art19_respondent_general_rule_provision_article : art19RespondentGeneralRule.provision.article = .ordinary 19 := by decide

theorem art19_joint_respondents_states :
    art19JointRespondents.expected .established .established = .established ∧
    art19JointRespondents.expected .established .negated = .negated ∧
    art19JointRespondents.expected .established .undetermined = .undetermined := by decide

theorem art19_joint_respondents_established_iff (twoOrMoreAgenciesMadeSameActJointly : FactStatus) (jointAgenciesAreRespondents : FactStatus) :
    art19JointRespondents.expected twoOrMoreAgenciesMadeSameActJointly jointAgenciesAreRespondents = .established ↔ (twoOrMoreAgenciesMadeSameActJointly = .established ∧ jointAgenciesAreRespondents = .established) := by
  cases twoOrMoreAgenciesMadeSameActJointly <;> cases jointAgenciesAreRespondents <;> decide

theorem art19_joint_respondents_negated_iff (twoOrMoreAgenciesMadeSameActJointly : FactStatus) (jointAgenciesAreRespondents : FactStatus) :
    art19JointRespondents.expected twoOrMoreAgenciesMadeSameActJointly jointAgenciesAreRespondents = .negated ↔ (twoOrMoreAgenciesMadeSameActJointly = .established ∧ jointAgenciesAreRespondents = .negated) := by
  cases twoOrMoreAgenciesMadeSameActJointly <;> cases jointAgenciesAreRespondents <;> decide

theorem art19_joint_respondents_gate_undetermined_witness :
    art19JointRespondents.expected .undetermined .established = .undetermined := by decide

theorem art19_joint_respondents_provision_article : art19JointRespondents.provision.article = .ordinary 19 := by decide

theorem art19_entrusted_organisation_respondent_states :
    art19EntrustedOrganisationRespondent.expected .established .established = .established ∧
    art19EntrustedOrganisationRespondent.expected .established .negated = .negated ∧
    art19EntrustedOrganisationRespondent.expected .established .undetermined = .undetermined := by decide

theorem art19_entrusted_organisation_respondent_established_iff (entrustedOrganisationMadeAdministrativeAct : FactStatus) (entrustingAgencyIsRespondent : FactStatus) :
    art19EntrustedOrganisationRespondent.expected entrustedOrganisationMadeAdministrativeAct entrustingAgencyIsRespondent = .established ↔ (entrustedOrganisationMadeAdministrativeAct = .established ∧ entrustingAgencyIsRespondent = .established) := by
  cases entrustedOrganisationMadeAdministrativeAct <;> cases entrustingAgencyIsRespondent <;> decide

theorem art19_entrusted_organisation_respondent_negated_iff (entrustedOrganisationMadeAdministrativeAct : FactStatus) (entrustingAgencyIsRespondent : FactStatus) :
    art19EntrustedOrganisationRespondent.expected entrustedOrganisationMadeAdministrativeAct entrustingAgencyIsRespondent = .negated ↔ (entrustedOrganisationMadeAdministrativeAct = .established ∧ entrustingAgencyIsRespondent = .negated) := by
  cases entrustedOrganisationMadeAdministrativeAct <;> cases entrustingAgencyIsRespondent <;> decide

theorem art19_entrusted_organisation_respondent_gate_undetermined_witness :
    art19EntrustedOrganisationRespondent.expected .undetermined .established = .undetermined := by decide

theorem art19_entrusted_organisation_respondent_provision_article : art19EntrustedOrganisationRespondent.provision.article = .ordinary 19 := by decide

theorem art19_successor_respondent_on_abolition_states :
    art19SuccessorRespondentOnAbolition.expected .established .established .established = .established ∧
    art19SuccessorRespondentOnAbolition.expected .established .established .negated = .negated ∧
    art19SuccessorRespondentOnAbolition.expected .established .established .undetermined = .undetermined := by decide

theorem art19_successor_respondent_on_abolition_established_iff (agencyAbolishedOrAuthorityChanged : FactStatus) (successorAgencyContinuingAuthority : FactStatus) (successorAgencyIsRespondent : FactStatus) :
    art19SuccessorRespondentOnAbolition.expected agencyAbolishedOrAuthorityChanged successorAgencyContinuingAuthority successorAgencyIsRespondent = .established ↔ ((agencyAbolishedOrAuthorityChanged = .established ∧ successorAgencyContinuingAuthority = .established) ∧ successorAgencyIsRespondent = .established) := by
  cases agencyAbolishedOrAuthorityChanged <;> cases successorAgencyContinuingAuthority <;> cases successorAgencyIsRespondent <;> decide

theorem art19_successor_respondent_on_abolition_negated_iff (agencyAbolishedOrAuthorityChanged : FactStatus) (successorAgencyContinuingAuthority : FactStatus) (successorAgencyIsRespondent : FactStatus) :
    art19SuccessorRespondentOnAbolition.expected agencyAbolishedOrAuthorityChanged successorAgencyContinuingAuthority successorAgencyIsRespondent = .negated ↔ ((agencyAbolishedOrAuthorityChanged = .established ∧ successorAgencyContinuingAuthority = .established) ∧ successorAgencyIsRespondent = .negated) := by
  cases agencyAbolishedOrAuthorityChanged <;> cases successorAgencyContinuingAuthority <;> cases successorAgencyIsRespondent <;> decide

theorem art19_successor_respondent_on_abolition_gate_undetermined_witness :
    art19SuccessorRespondentOnAbolition.expected .undetermined .established .established = .undetermined ∧
    art19SuccessorRespondentOnAbolition.expected .established .undetermined .established = .undetermined ∧
    art19SuccessorRespondentOnAbolition.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art19_successor_respondent_on_abolition_provision_article : art19SuccessorRespondentOnAbolition.provision.article = .ordinary 19 := by decide

end CnLaw.Semantics.Administrative.Reconsideration.ApplicationScopeAndParties
