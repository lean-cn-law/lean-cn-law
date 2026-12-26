import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国外商投资法》第5—14条 · 投资促进、投资管理与优惠待遇基础
2019-03-15 第十三届全国人民代表大会第二次会议通过，2020-01-01 施行，共 6 章 42 条。
版别键取通过日 2019-03-15，与 corpus/national/cn_05_055/source.json
（edition 2019-03-15、effective 2020-01-01、kind consolidated_edition、
mirror_commit 8cfb75cf）及 reports/national_300_skeleton_index.json 一致；第5—14条施行以来
无条号位移、无旧版条号陷阱。官方法条全文（国家法律法规数据库 flk.npc.gov.cn 现行有效文本、
全国人大网公布文本）与仓库固定镜像 CnLawNational.N.Economic.S055
（i_10—i_21 对应 s_5—s_14，14 条逐字引文）及 corpus/national/cn_05_055/articles
逐条双向核对；source.quotation 均为镜像记录逐字子串。

本模块落入既有唯一权威目录 CnLaw/Semantics/Economic/ForeignInvestment，覆盖第5—14条共10条：
合法权益保护、遵守法律法规与国家安全公共利益禁止、中央与地方主管部门职责分工、
工会组织权利与企业活动条件义务、平等适用支持政策、规则制定征求意见建议与文件裁判文书公布、
特殊经济区域与试验性政策措施、优惠待遇授权。同法既有登记分片覆盖第4、15、16、20、21、22、23、
25、26、28、34、35、36、39、42条，本专题区间与之零重叠；第1—4条、第15—42条不在本专题范围。
同题 CLOSED 未合并 PR（覆盖第5—14条）不构成在审或已合并冲突，本轮按最新规范重做并升级至
现行架构门禁，模块、登记分片与双语映射均为新命名路径。
第11条外商投资服务体系、第12条多边双边投资促进合作机制与第14条第1款鼓励引导特定行业领域地区
投资属纯目的性、倡导性条款，按规范经济性门槛不立实质语义模型，逐条在此与双语映射、专题记录披露。

所有未核实事实用 CnLaw.Kernel.Organization 的 FactStatus 强克莱尼三值表达：合取由 negated
主导、析取由 established 主导，未核实事实保持 undetermined。「可以」裁量授权与「应当」羁束义务
分列；禁止规范作恒等映射不以取反倒置含义；授权、批准、认定与必要条作失败关闭门控，必要条未获
确证（未定或明确否定）时返回未定、不越级；开放列举与兜底由外部事实核定，不臆断穷尽；
多分量输出逐分量锁死，术语相对性按法按条按款限定作用域。
第5条其他合法权益、第7条职责分工与相关工作、第8条必要的活动条件、第9条各项政策、
第10条适当方式与依法及时、第13条部分地区与试验性政策措施、第14条法定依据与优惠待遇等
开放列举、开放概念与转致内容均由外部核定；本模块不硬编码天数、金额或比例，不以裸 Nat 表达日期；
期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核。

信源状态：官方现行全文 + 仓库固定镜像 CnLawNational.N.Economic.S055 +
corpus/national/cn_05_055/articles 逐条语料三方双向逐字核定；法大大睿契法律检索工具在本轮
运行前探测未检出可用连接，故未使用；gov.cn/npc.gov.cn 旧公报链跳转首页时回退固定镜像与逐条
语料并在此披露；未使用任何案号识别工具认定案号真实性；仅引法定原文，未复制受版权保护的释义或评注。
-/

namespace CnLaw.Semantics.Economic.ForeignInvestment.PromotionAndManagementFoundations
open CnLaw CnLaw.Organization

/-- 国家依法保护外国投资者在中国境内的投资、收益和其他合法权益 -/
@[legal_model] def art5ProtectionOfLawfulRightsAndInterests : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_055", "2019-03-15"⟩ (.ordinary 5) "1"
       "国家依法保护外国投资者在中国境内的投资、收益和其他合法权益。"
     methods := [.literal, .systematic]
     conclusion := "国家依法保护外国投资者在中国境内的投资、收益和其他合法权益"
     scopeNote := "「依法保护」为权利保护规范，以在中国境内的投资、收益和其他合法权益为必要条失败关闭门控；「依法」「其他合法权益」为转致与开放列举由外部核定，不臆断权益清单或保护方式，不外推为征收补偿、争议解决或处罚规则，术语相对性限定本条，范围外保持未定。"
     externalFacts := ["在中国境内的投资", "收益", "其他合法权益", "依法保护"] },
   fun lawfulInvestmentEarningsAndOtherRightsWithinChina stateProtectionAccordingToLaw => if lawfulInvestmentEarningsAndOtherRightsWithinChina = .established then stateProtectionAccordingToLaw else .undetermined⟩

/-- 在中国境内进行投资活动的外国投资者、外商投资企业，应当遵守中国法律法规，不得危害中国国家安全、损害社会公共利益 -/
@[legal_model] def art6ComplianceDutyAndSecurityPublicInterestProhibition : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_055", "2019-03-15"⟩ (.ordinary 6) "1"
       "在中国境内进行投资活动的外国投资者、外商投资企业，应当遵守中国法律法规，不得危害中国国家安全、损害社会公共利益。"
     methods := [.literal, .systematic]
     conclusion := "在中国境内进行投资活动的外国投资者、外商投资企业，应当遵守中国法律法规，不得危害中国国家安全、损害社会公共利益"
     scopeNote := "按二分量逐分量锁死：第一分量「应当遵守中国法律法规」为羁束义务，以在中国境内进行投资活动为必要条失败关闭门控；第二分量「不得危害中国国家安全、损害社会公共利益」为禁止规范，作以被禁止事实成立为触发的恒等映射，不以取反倒置含义，禁止仅及于所列事实、不外推为处罚或投资无效。危害国家安全与损害社会公共利益为择一或并列事实由外部核定，不建有限枚举；主体术语相对性限定本条，两个分量不互推。"
     externalFacts := ["在中国境内进行投资活动", "遵守中国法律法规", "不得危害中国国家安全", "不得损害社会公共利益"] },
   fun foreignInvestorOrFieConductsInvestmentActivityWithinChina compliesWithChineseLawsAndRegulations endangersNationalSecurityOrHarmsPublicInterest => (if foreignInvestorOrFieConductsInvestmentActivityWithinChina = .established then compliesWithChineseLawsAndRegulations else .undetermined, endangersNationalSecurityOrHarmsPublicInterest)⟩

/-- 国务院商务主管部门、投资主管部门按照职责分工，开展外商投资促进、保护和管理工作；国务院其他有关部门在各自职责范围内，负责外商投资促进、保护和管理的相关工作 -/
@[legal_model] def art7CentralAuthoritiesDivisionOfDuties : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_055", "2019-03-15"⟩ (.ordinary 7) "1"
       "国务院商务主管部门、投资主管部门按照职责分工，开展外商投资促进、保护和管理工作；国务院其他有关部门在各自职责范围内，负责外商投资促进、保护和管理的相关工作。"
     methods := [.literal, .systematic]
     conclusion := "国务院商务主管部门、投资主管部门按照职责分工，开展外商投资促进、保护和管理工作；国务院其他有关部门在各自职责范围内，负责外商投资促进、保护和管理的相关工作"
     scopeNote := "按二分量逐分量锁死，落实中央层两类主体的术语相对性：第一分量以国务院商务主管部门、投资主管部门按照职责分工为必要条失败关闭门控，触发开展外商投资促进、保护和管理工作；第二分量为国务院其他有关部门在各自职责范围内负责相关工作，独立表达不与第一分量互推。「按照职责分工」「在各自职责范围内」「相关工作」为转致与开放概念由外部核定，不臆造部门清单或职权边界，不外推为审批或处罚权。"
     externalFacts := ["国务院商务主管部门、投资主管部门", "按照职责分工", "国务院其他有关部门", "在各自职责范围内"] },
   fun commerceAndInvestmentAuthoritiesDivisionOfDuties conductsPromotionProtectionAndAdministration otherStateCouncilDepartmentsWithinRespectiveDuties => (if commerceAndInvestmentAuthoritiesDivisionOfDuties = .established then conductsPromotionProtectionAndAdministration else .undetermined, otherStateCouncilDepartmentsWithinRespectiveDuties)⟩

/-- 县级以上地方人民政府有关部门依照法律法规和本级人民政府确定的职责分工，开展外商投资促进、保护和管理工作 -/
@[legal_model] def art7LocalAuthoritiesDivisionOfDuties : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_055", "2019-03-15"⟩ (.ordinary 7) "2"
       "县级以上地方人民政府有关部门依照法律法规和本级人民政府确定的职责分工，开展外商投资促进、保护和管理工作。"
     methods := [.literal, .systematic]
     conclusion := "县级以上地方人民政府有关部门依照法律法规和本级人民政府确定的职责分工，开展外商投资促进、保护和管理工作"
     scopeNote := "以县级以上地方人民政府有关部门与依照法律法规和本级人民政府确定的职责分工两项合取为失败关闭门控，触发开展外商投资促进、保护和管理工作的羁束规范；「依照法律法规」「本级人民政府确定的职责分工」为转致由外部核定，不臆造层级清单或职责内容，与第7条第1款中央主管部门按主体相对性分列、不互推，门控未获确证时返回未定不越级。"
     externalFacts := ["县级以上地方人民政府有关部门", "依照法律法规和本级人民政府确定的职责分工", "开展外商投资促进、保护和管理工作"] },
   fun localDepartmentsAboveCountyLevel divisionOfDutiesByLawsAndLocalGovernment conductsPromotionProtectionAndAdministration => if (localDepartmentsAboveCountyLevel).and (divisionOfDutiesByLawsAndLocalGovernment) = .established then conductsPromotionProtectionAndAdministration else .undetermined⟩

/-- 外商投资企业职工依法建立工会组织，开展工会活动，维护职工的合法权益 -/
@[legal_model] def art8TradeUnionOrganisationAndActivitiesRight : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_055", "2019-03-15"⟩ (.ordinary 8) "1"
       "外商投资企业职工依法建立工会组织，开展工会活动，维护职工的合法权益。"
     methods := [.literal, .systematic]
     conclusion := "外商投资企业职工依法建立工会组织，开展工会活动，维护职工的合法权益"
     scopeNote := "「依法建立工会组织」为职工的权利性规范，以依法建立工会组织为必要条失败关闭门控，触发开展工会活动与维护职工合法权益；「依法」「职工的合法权益」为转致与开放概念由外部核定，不臆造工会组建程序或权益清单，不把权利性规范编码为企业义务，与企业提供必要活动条件的义务按主体相对性分列。"
     externalFacts := ["依法建立工会组织", "开展工会活动", "维护职工的合法权益"] },
   fun fieEmployeesEstablishTradeUnionAccordingToLaw conductsTradeUnionActivitiesAndSafeguardsLawfulRights => if fieEmployeesEstablishTradeUnionAccordingToLaw = .established then conductsTradeUnionActivitiesAndSafeguardsLawfulRights else .undetermined⟩

/-- 外商投资企业应当为本企业工会提供必要的活动条件 -/
@[legal_model] def art8EnterpriseProvidesNecessaryActivityConditionsDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_055", "2019-03-15"⟩ (.ordinary 8) "1"
       "外商投资企业应当为本企业工会提供必要的活动条件。"
     methods := [.literal, .systematic]
     conclusion := "外商投资企业应当为本企业工会提供必要的活动条件"
     scopeNote := "「应当」为羁束义务，以本企业工会存在为必要条失败关闭门控；「必要的活动条件」为开放概念由外部核定，不臆造场所、经费或人员标准，不把羁束义务弱化为裁量授权，与职工建工会及开展活动的权利规范分列不互推。"
     externalFacts := ["本企业工会", "必要的活动条件"] },
   fun fieHasItsOwnTradeUnion providesNecessaryActivityConditions => if fieHasItsOwnTradeUnion = .established then providesNecessaryActivityConditions else .undetermined⟩

/-- 外商投资企业依法平等适用国家支持企业发展的各项政策 -/
@[legal_model] def art9EqualApplicationOfStateSupportPolicies : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_055", "2019-03-15"⟩ (.ordinary 9) "1"
       "外商投资企业依法平等适用国家支持企业发展的各项政策。"
     methods := [.literal, .systematic]
     conclusion := "外商投资企业依法平等适用国家支持企业发展的各项政策"
     scopeNote := "「依法平等适用」为平等适用规范，以适用国家支持企业发展的各项政策为必要条失败关闭门控；「依法」「各项政策」为转致与开放列举由外部核定，不臆造政策清单、适用条件或优惠幅度，不外推为国民待遇全面规则或争端救济，术语相对性限定本条，范围外保持未定。"
     externalFacts := ["依法平等适用", "国家支持企业发展的各项政策"] },
   fun fieAppliesStateSupportPolicies equalApplicationAccordingToLaw => if fieAppliesStateSupportPolicies = .established then equalApplicationAccordingToLaw else .undetermined⟩

/-- 制定与外商投资有关的法律、法规、规章，应当采取适当方式征求外商投资企业的意见和建议 -/
@[legal_model] def art10SolicitationOfOpinionsInRulemaking : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_055", "2019-03-15"⟩ (.ordinary 10) "1"
       "制定与外商投资有关的法律、法规、规章，应当采取适当方式征求外商投资企业的意见和建议。"
     methods := [.literal, .systematic]
     conclusion := "制定与外商投资有关的法律、法规、规章，应当采取适当方式征求外商投资企业的意见和建议"
     scopeNote := "「应当」为羁束义务，以制定与外商投资有关的法律、法规、规章为必要条失败关闭门控；「适当方式」为开放概念由外部核定，不臆造听证、公示或期限要求，不把征求意见建议编码为采纳义务或审批要件，与规范性文件裁判文书公布义务按款分列。"
     externalFacts := ["制定与外商投资有关的法律、法规、规章", "采取适当方式征求外商投资企业的意见和建议"] },
   fun formulatesLawsRegulationsOrRulesConcerningForeignInvestment solicitsOpinionsAndSuggestionsInAppropriateManner => if formulatesLawsRegulationsOrRulesConcerningForeignInvestment = .established then solicitsOpinionsAndSuggestionsInAppropriateManner else .undetermined⟩

/-- 与外商投资有关的规范性文件、裁判文书等，应当依法及时公布 -/
@[legal_model] def art10PublicationOfNormativeDocumentsAndJudgments : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_055", "2019-03-15"⟩ (.ordinary 10) "2"
       "与外商投资有关的规范性文件、裁判文书等，应当依法及时公布。"
     methods := [.literal, .systematic]
     conclusion := "与外商投资有关的规范性文件、裁判文书等，应当依法及时公布"
     scopeNote := "「应当」为羁束义务，以与外商投资有关的规范性文件、裁判文书等为必要条失败关闭门控；「等」「依法」「及时」为开放列举、转致与开放概念由外部核定，不臆造公布平台或期限天数，不以裸 Nat 表达日期、期限数值衔接公历期间内核，不把公布义务外推为效力要件。"
     externalFacts := ["规范性文件、裁判文书等", "依法及时公布"] },
   fun normativeDocumentsOrJudicialDocumentsConcerningForeignInvestment publishedAccordingToLawAndPromptly => if normativeDocumentsOrJudicialDocumentsConcerningForeignInvestment = .established then publishedAccordingToLawAndPromptly else .undetermined⟩

/-- 国家根据需要，设立特殊经济区域，或者在部分地区实行外商投资试验性政策措施，促进外商投资，扩大对外开放 -/
@[legal_model] def art13SpecialEconomicAreasAndPilotPolicyMeasures : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_055", "2019-03-15"⟩ (.ordinary 13) "1"
       "国家根据需要，设立特殊经济区域，或者在部分地区实行外商投资试验性政策措施，促进外商投资，扩大对外开放。"
     methods := [.literal, .systematic]
     conclusion := "国家根据需要，设立特殊经济区域，或者在部分地区实行外商投资试验性政策措施，促进外商投资，扩大对外开放"
     scopeNote := "「根据需要」为裁量门控而非无条件义务，以国家需要为必要条失败关闭门控；设立特殊经济区域或者在部分地区实行外商投资试验性政策措施为 established 主导择一析取，不编码为同时必须采取、「促进外商投资，扩大对外开放」为目的表述不立独立语义模型。「部分地区」「试验性政策措施」为开放概念由外部核定，不建有限枚举、不臆造区域或政策清单，门控未获确证时返回未定不越级。"
     externalFacts := ["根据需要", "设立特殊经济区域", "在部分地区实行外商投资试验性政策措施"] },
   fun stateNeedsAccordingToDevelopment establishesSpecialEconomicAreas implementsPilotPolicyMeasuresInSomeRegions => if stateNeedsAccordingToDevelopment = .established then (establishesSpecialEconomicAreas).or (implementsPilotPolicyMeasuresInSomeRegions) else .undetermined⟩

/-- 外国投资者、外商投资企业可以依照法律、行政法规或者国务院的规定享受优惠待遇 -/
@[legal_model] def art14PreferentialTreatmentAuthorisation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_055", "2019-03-15"⟩ (.ordinary 14) "1"
       "外国投资者、外商投资企业可以依照法律、行政法规或者国务院的规定享受优惠待遇。"
     methods := [.literal, .systematic]
     conclusion := "外国投资者、外商投资企业可以依照法律、行政法规或者国务院的规定享受优惠待遇"
     scopeNote := "「可以」为裁量授权而非羁束义务，以外国投资者、外商投资企业主体与依照法律、行政法规或者国务院的规定两项合取为失败关闭门控；三为依据的择一关系由外部核定、不建有限枚举，不臆造优惠种类、幅度或审批程序，不把授权编码为义务或与第1款鼓励引导的倡导性表述互推，门控未获确证时返回未定不越级。"
     externalFacts := ["外国投资者、外商投资企业", "依照法律、行政法规或者国务院的规定", "享受优惠待遇"] },
   fun foreignInvestorOrFie basisInLawsOrAdministrativeRegulationsOrStateCouncilProvisions enjoysPreferentialTreatment => if (foreignInvestorOrFie).and (basisInLawsOrAdministrativeRegulationsOrStateCouncilProvisions) = .established then enjoysPreferentialTreatment else .undetermined⟩

theorem art5_protection_of_lawful_rights_and_interests_states :
    art5ProtectionOfLawfulRightsAndInterests.expected .established .established = .established ∧
    art5ProtectionOfLawfulRightsAndInterests.expected .established .negated = .negated ∧
    art5ProtectionOfLawfulRightsAndInterests.expected .established .undetermined = .undetermined := by decide

theorem art5_protection_of_lawful_rights_and_interests_established_iff (lawfulInvestmentEarningsAndOtherRightsWithinChina : FactStatus) (stateProtectionAccordingToLaw : FactStatus) :
    art5ProtectionOfLawfulRightsAndInterests.expected lawfulInvestmentEarningsAndOtherRightsWithinChina stateProtectionAccordingToLaw = .established ↔ (lawfulInvestmentEarningsAndOtherRightsWithinChina = .established ∧ stateProtectionAccordingToLaw = .established) := by
  cases lawfulInvestmentEarningsAndOtherRightsWithinChina <;> cases stateProtectionAccordingToLaw <;> decide

theorem art5_protection_of_lawful_rights_and_interests_negated_iff (lawfulInvestmentEarningsAndOtherRightsWithinChina : FactStatus) (stateProtectionAccordingToLaw : FactStatus) :
    art5ProtectionOfLawfulRightsAndInterests.expected lawfulInvestmentEarningsAndOtherRightsWithinChina stateProtectionAccordingToLaw = .negated ↔ (lawfulInvestmentEarningsAndOtherRightsWithinChina = .established ∧ stateProtectionAccordingToLaw = .negated) := by
  cases lawfulInvestmentEarningsAndOtherRightsWithinChina <;> cases stateProtectionAccordingToLaw <;> decide

theorem art5_protection_of_lawful_rights_and_interests_gate_undetermined_witness :
    art5ProtectionOfLawfulRightsAndInterests.expected .undetermined .established = .undetermined := by decide

theorem art5_protection_of_lawful_rights_and_interests_provision_article : art5ProtectionOfLawfulRightsAndInterests.provision.article = .ordinary 5 := by decide

theorem art6_compliance_duty_and_security_public_interest_prohibition_states :
    (art6ComplianceDutyAndSecurityPublicInterestProhibition.expected .established .established .established).1 = .established ∧ (art6ComplianceDutyAndSecurityPublicInterestProhibition.expected .established .established .established).2 = .established ∧
    (art6ComplianceDutyAndSecurityPublicInterestProhibition.expected .established .negated .established).1 = .negated ∧ (art6ComplianceDutyAndSecurityPublicInterestProhibition.expected .established .negated .established).2 = .established ∧
    (art6ComplianceDutyAndSecurityPublicInterestProhibition.expected .established .undetermined .established).1 = .undetermined ∧ (art6ComplianceDutyAndSecurityPublicInterestProhibition.expected .established .undetermined .established).2 = .established ∧
    (art6ComplianceDutyAndSecurityPublicInterestProhibition.expected .established .established .undetermined).1 = .established ∧ (art6ComplianceDutyAndSecurityPublicInterestProhibition.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art6_compliance_duty_and_security_public_interest_prohibition_components_distinct :
    (art6ComplianceDutyAndSecurityPublicInterestProhibition.expected .established .established .negated).1 = .established ∧ (art6ComplianceDutyAndSecurityPublicInterestProhibition.expected .established .established .negated).2 = .negated := by decide

theorem art6_compliance_duty_and_security_public_interest_prohibition_gate_undetermined_witness :
    (art6ComplianceDutyAndSecurityPublicInterestProhibition.expected .undetermined .established .established).1 = .undetermined ∧ (art6ComplianceDutyAndSecurityPublicInterestProhibition.expected .undetermined .established .established).2 = .established := by decide

theorem art6_compliance_duty_and_security_public_interest_prohibition_provision_article : art6ComplianceDutyAndSecurityPublicInterestProhibition.provision.article = .ordinary 6 := by decide

theorem art7_central_authorities_division_of_duties_states :
    (art7CentralAuthoritiesDivisionOfDuties.expected .established .established .established).1 = .established ∧ (art7CentralAuthoritiesDivisionOfDuties.expected .established .established .established).2 = .established ∧
    (art7CentralAuthoritiesDivisionOfDuties.expected .established .negated .established).1 = .negated ∧ (art7CentralAuthoritiesDivisionOfDuties.expected .established .negated .established).2 = .established ∧
    (art7CentralAuthoritiesDivisionOfDuties.expected .established .undetermined .established).1 = .undetermined ∧ (art7CentralAuthoritiesDivisionOfDuties.expected .established .undetermined .established).2 = .established ∧
    (art7CentralAuthoritiesDivisionOfDuties.expected .established .established .undetermined).1 = .established ∧ (art7CentralAuthoritiesDivisionOfDuties.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art7_central_authorities_division_of_duties_components_distinct :
    (art7CentralAuthoritiesDivisionOfDuties.expected .established .established .negated).1 = .established ∧ (art7CentralAuthoritiesDivisionOfDuties.expected .established .established .negated).2 = .negated := by decide

theorem art7_central_authorities_division_of_duties_gate_undetermined_witness :
    (art7CentralAuthoritiesDivisionOfDuties.expected .undetermined .established .established).1 = .undetermined ∧ (art7CentralAuthoritiesDivisionOfDuties.expected .undetermined .established .established).2 = .established := by decide

theorem art7_central_authorities_division_of_duties_provision_article : art7CentralAuthoritiesDivisionOfDuties.provision.article = .ordinary 7 := by decide

theorem art7_local_authorities_division_of_duties_states :
    art7LocalAuthoritiesDivisionOfDuties.expected .established .established .established = .established ∧
    art7LocalAuthoritiesDivisionOfDuties.expected .established .established .negated = .negated ∧
    art7LocalAuthoritiesDivisionOfDuties.expected .established .established .undetermined = .undetermined := by decide

theorem art7_local_authorities_division_of_duties_established_iff (localDepartmentsAboveCountyLevel : FactStatus) (divisionOfDutiesByLawsAndLocalGovernment : FactStatus) (conductsPromotionProtectionAndAdministration : FactStatus) :
    art7LocalAuthoritiesDivisionOfDuties.expected localDepartmentsAboveCountyLevel divisionOfDutiesByLawsAndLocalGovernment conductsPromotionProtectionAndAdministration = .established ↔ ((localDepartmentsAboveCountyLevel = .established ∧ divisionOfDutiesByLawsAndLocalGovernment = .established) ∧ conductsPromotionProtectionAndAdministration = .established) := by
  cases localDepartmentsAboveCountyLevel <;> cases divisionOfDutiesByLawsAndLocalGovernment <;> cases conductsPromotionProtectionAndAdministration <;> decide

theorem art7_local_authorities_division_of_duties_negated_iff (localDepartmentsAboveCountyLevel : FactStatus) (divisionOfDutiesByLawsAndLocalGovernment : FactStatus) (conductsPromotionProtectionAndAdministration : FactStatus) :
    art7LocalAuthoritiesDivisionOfDuties.expected localDepartmentsAboveCountyLevel divisionOfDutiesByLawsAndLocalGovernment conductsPromotionProtectionAndAdministration = .negated ↔ ((localDepartmentsAboveCountyLevel = .established ∧ divisionOfDutiesByLawsAndLocalGovernment = .established) ∧ conductsPromotionProtectionAndAdministration = .negated) := by
  cases localDepartmentsAboveCountyLevel <;> cases divisionOfDutiesByLawsAndLocalGovernment <;> cases conductsPromotionProtectionAndAdministration <;> decide

theorem art7_local_authorities_division_of_duties_gate_undetermined_witness :
    art7LocalAuthoritiesDivisionOfDuties.expected .established .undetermined .established = .undetermined ∧
    art7LocalAuthoritiesDivisionOfDuties.expected .undetermined .established .established = .undetermined ∧
    art7LocalAuthoritiesDivisionOfDuties.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art7_local_authorities_division_of_duties_provision_article : art7LocalAuthoritiesDivisionOfDuties.provision.article = .ordinary 7 := by decide

theorem art8_trade_union_organisation_and_activities_right_states :
    art8TradeUnionOrganisationAndActivitiesRight.expected .established .established = .established ∧
    art8TradeUnionOrganisationAndActivitiesRight.expected .established .negated = .negated ∧
    art8TradeUnionOrganisationAndActivitiesRight.expected .established .undetermined = .undetermined := by decide

theorem art8_trade_union_organisation_and_activities_right_established_iff (fieEmployeesEstablishTradeUnionAccordingToLaw : FactStatus) (conductsTradeUnionActivitiesAndSafeguardsLawfulRights : FactStatus) :
    art8TradeUnionOrganisationAndActivitiesRight.expected fieEmployeesEstablishTradeUnionAccordingToLaw conductsTradeUnionActivitiesAndSafeguardsLawfulRights = .established ↔ (fieEmployeesEstablishTradeUnionAccordingToLaw = .established ∧ conductsTradeUnionActivitiesAndSafeguardsLawfulRights = .established) := by
  cases fieEmployeesEstablishTradeUnionAccordingToLaw <;> cases conductsTradeUnionActivitiesAndSafeguardsLawfulRights <;> decide

theorem art8_trade_union_organisation_and_activities_right_negated_iff (fieEmployeesEstablishTradeUnionAccordingToLaw : FactStatus) (conductsTradeUnionActivitiesAndSafeguardsLawfulRights : FactStatus) :
    art8TradeUnionOrganisationAndActivitiesRight.expected fieEmployeesEstablishTradeUnionAccordingToLaw conductsTradeUnionActivitiesAndSafeguardsLawfulRights = .negated ↔ (fieEmployeesEstablishTradeUnionAccordingToLaw = .established ∧ conductsTradeUnionActivitiesAndSafeguardsLawfulRights = .negated) := by
  cases fieEmployeesEstablishTradeUnionAccordingToLaw <;> cases conductsTradeUnionActivitiesAndSafeguardsLawfulRights <;> decide

theorem art8_trade_union_organisation_and_activities_right_gate_undetermined_witness :
    art8TradeUnionOrganisationAndActivitiesRight.expected .undetermined .established = .undetermined := by decide

theorem art8_trade_union_organisation_and_activities_right_provision_article : art8TradeUnionOrganisationAndActivitiesRight.provision.article = .ordinary 8 := by decide

theorem art8_enterprise_provides_necessary_activity_conditions_duty_states :
    art8EnterpriseProvidesNecessaryActivityConditionsDuty.expected .established .established = .established ∧
    art8EnterpriseProvidesNecessaryActivityConditionsDuty.expected .established .negated = .negated ∧
    art8EnterpriseProvidesNecessaryActivityConditionsDuty.expected .established .undetermined = .undetermined := by decide

theorem art8_enterprise_provides_necessary_activity_conditions_duty_established_iff (fieHasItsOwnTradeUnion : FactStatus) (providesNecessaryActivityConditions : FactStatus) :
    art8EnterpriseProvidesNecessaryActivityConditionsDuty.expected fieHasItsOwnTradeUnion providesNecessaryActivityConditions = .established ↔ (fieHasItsOwnTradeUnion = .established ∧ providesNecessaryActivityConditions = .established) := by
  cases fieHasItsOwnTradeUnion <;> cases providesNecessaryActivityConditions <;> decide

theorem art8_enterprise_provides_necessary_activity_conditions_duty_negated_iff (fieHasItsOwnTradeUnion : FactStatus) (providesNecessaryActivityConditions : FactStatus) :
    art8EnterpriseProvidesNecessaryActivityConditionsDuty.expected fieHasItsOwnTradeUnion providesNecessaryActivityConditions = .negated ↔ (fieHasItsOwnTradeUnion = .established ∧ providesNecessaryActivityConditions = .negated) := by
  cases fieHasItsOwnTradeUnion <;> cases providesNecessaryActivityConditions <;> decide

theorem art8_enterprise_provides_necessary_activity_conditions_duty_gate_undetermined_witness :
    art8EnterpriseProvidesNecessaryActivityConditionsDuty.expected .undetermined .established = .undetermined := by decide

theorem art8_enterprise_provides_necessary_activity_conditions_duty_provision_article : art8EnterpriseProvidesNecessaryActivityConditionsDuty.provision.article = .ordinary 8 := by decide

theorem art9_equal_application_of_state_support_policies_states :
    art9EqualApplicationOfStateSupportPolicies.expected .established .established = .established ∧
    art9EqualApplicationOfStateSupportPolicies.expected .established .negated = .negated ∧
    art9EqualApplicationOfStateSupportPolicies.expected .established .undetermined = .undetermined := by decide

theorem art9_equal_application_of_state_support_policies_established_iff (fieAppliesStateSupportPolicies : FactStatus) (equalApplicationAccordingToLaw : FactStatus) :
    art9EqualApplicationOfStateSupportPolicies.expected fieAppliesStateSupportPolicies equalApplicationAccordingToLaw = .established ↔ (fieAppliesStateSupportPolicies = .established ∧ equalApplicationAccordingToLaw = .established) := by
  cases fieAppliesStateSupportPolicies <;> cases equalApplicationAccordingToLaw <;> decide

theorem art9_equal_application_of_state_support_policies_negated_iff (fieAppliesStateSupportPolicies : FactStatus) (equalApplicationAccordingToLaw : FactStatus) :
    art9EqualApplicationOfStateSupportPolicies.expected fieAppliesStateSupportPolicies equalApplicationAccordingToLaw = .negated ↔ (fieAppliesStateSupportPolicies = .established ∧ equalApplicationAccordingToLaw = .negated) := by
  cases fieAppliesStateSupportPolicies <;> cases equalApplicationAccordingToLaw <;> decide

theorem art9_equal_application_of_state_support_policies_gate_undetermined_witness :
    art9EqualApplicationOfStateSupportPolicies.expected .undetermined .established = .undetermined := by decide

theorem art9_equal_application_of_state_support_policies_provision_article : art9EqualApplicationOfStateSupportPolicies.provision.article = .ordinary 9 := by decide

theorem art10_solicitation_of_opinions_in_rulemaking_states :
    art10SolicitationOfOpinionsInRulemaking.expected .established .established = .established ∧
    art10SolicitationOfOpinionsInRulemaking.expected .established .negated = .negated ∧
    art10SolicitationOfOpinionsInRulemaking.expected .established .undetermined = .undetermined := by decide

theorem art10_solicitation_of_opinions_in_rulemaking_established_iff (formulatesLawsRegulationsOrRulesConcerningForeignInvestment : FactStatus) (solicitsOpinionsAndSuggestionsInAppropriateManner : FactStatus) :
    art10SolicitationOfOpinionsInRulemaking.expected formulatesLawsRegulationsOrRulesConcerningForeignInvestment solicitsOpinionsAndSuggestionsInAppropriateManner = .established ↔ (formulatesLawsRegulationsOrRulesConcerningForeignInvestment = .established ∧ solicitsOpinionsAndSuggestionsInAppropriateManner = .established) := by
  cases formulatesLawsRegulationsOrRulesConcerningForeignInvestment <;> cases solicitsOpinionsAndSuggestionsInAppropriateManner <;> decide

theorem art10_solicitation_of_opinions_in_rulemaking_negated_iff (formulatesLawsRegulationsOrRulesConcerningForeignInvestment : FactStatus) (solicitsOpinionsAndSuggestionsInAppropriateManner : FactStatus) :
    art10SolicitationOfOpinionsInRulemaking.expected formulatesLawsRegulationsOrRulesConcerningForeignInvestment solicitsOpinionsAndSuggestionsInAppropriateManner = .negated ↔ (formulatesLawsRegulationsOrRulesConcerningForeignInvestment = .established ∧ solicitsOpinionsAndSuggestionsInAppropriateManner = .negated) := by
  cases formulatesLawsRegulationsOrRulesConcerningForeignInvestment <;> cases solicitsOpinionsAndSuggestionsInAppropriateManner <;> decide

theorem art10_solicitation_of_opinions_in_rulemaking_gate_undetermined_witness :
    art10SolicitationOfOpinionsInRulemaking.expected .undetermined .established = .undetermined := by decide

theorem art10_solicitation_of_opinions_in_rulemaking_provision_article : art10SolicitationOfOpinionsInRulemaking.provision.article = .ordinary 10 := by decide

theorem art10_publication_of_normative_documents_and_judgments_states :
    art10PublicationOfNormativeDocumentsAndJudgments.expected .established .established = .established ∧
    art10PublicationOfNormativeDocumentsAndJudgments.expected .established .negated = .negated ∧
    art10PublicationOfNormativeDocumentsAndJudgments.expected .established .undetermined = .undetermined := by decide

theorem art10_publication_of_normative_documents_and_judgments_established_iff (normativeDocumentsOrJudicialDocumentsConcerningForeignInvestment : FactStatus) (publishedAccordingToLawAndPromptly : FactStatus) :
    art10PublicationOfNormativeDocumentsAndJudgments.expected normativeDocumentsOrJudicialDocumentsConcerningForeignInvestment publishedAccordingToLawAndPromptly = .established ↔ (normativeDocumentsOrJudicialDocumentsConcerningForeignInvestment = .established ∧ publishedAccordingToLawAndPromptly = .established) := by
  cases normativeDocumentsOrJudicialDocumentsConcerningForeignInvestment <;> cases publishedAccordingToLawAndPromptly <;> decide

theorem art10_publication_of_normative_documents_and_judgments_negated_iff (normativeDocumentsOrJudicialDocumentsConcerningForeignInvestment : FactStatus) (publishedAccordingToLawAndPromptly : FactStatus) :
    art10PublicationOfNormativeDocumentsAndJudgments.expected normativeDocumentsOrJudicialDocumentsConcerningForeignInvestment publishedAccordingToLawAndPromptly = .negated ↔ (normativeDocumentsOrJudicialDocumentsConcerningForeignInvestment = .established ∧ publishedAccordingToLawAndPromptly = .negated) := by
  cases normativeDocumentsOrJudicialDocumentsConcerningForeignInvestment <;> cases publishedAccordingToLawAndPromptly <;> decide

theorem art10_publication_of_normative_documents_and_judgments_gate_undetermined_witness :
    art10PublicationOfNormativeDocumentsAndJudgments.expected .undetermined .established = .undetermined := by decide

theorem art10_publication_of_normative_documents_and_judgments_provision_article : art10PublicationOfNormativeDocumentsAndJudgments.provision.article = .ordinary 10 := by decide

theorem art13_special_economic_areas_and_pilot_policy_measures_states :
    art13SpecialEconomicAreasAndPilotPolicyMeasures.expected .established .established .established = .established ∧
    art13SpecialEconomicAreasAndPilotPolicyMeasures.expected .established .negated .negated = .negated ∧
    art13SpecialEconomicAreasAndPilotPolicyMeasures.expected .established .negated .undetermined = .undetermined ∧
    art13SpecialEconomicAreasAndPilotPolicyMeasures.expected .established .established .undetermined = .established := by decide

theorem art13_special_economic_areas_and_pilot_policy_measures_established_iff (stateNeedsAccordingToDevelopment : FactStatus) (establishesSpecialEconomicAreas : FactStatus) (implementsPilotPolicyMeasuresInSomeRegions : FactStatus) :
    art13SpecialEconomicAreasAndPilotPolicyMeasures.expected stateNeedsAccordingToDevelopment establishesSpecialEconomicAreas implementsPilotPolicyMeasuresInSomeRegions = .established ↔ (stateNeedsAccordingToDevelopment = .established ∧ (establishesSpecialEconomicAreas = .established ∨ implementsPilotPolicyMeasuresInSomeRegions = .established)) := by
  cases stateNeedsAccordingToDevelopment <;> cases establishesSpecialEconomicAreas <;> cases implementsPilotPolicyMeasuresInSomeRegions <;> decide

theorem art13_special_economic_areas_and_pilot_policy_measures_negated_iff (stateNeedsAccordingToDevelopment : FactStatus) (establishesSpecialEconomicAreas : FactStatus) (implementsPilotPolicyMeasuresInSomeRegions : FactStatus) :
    art13SpecialEconomicAreasAndPilotPolicyMeasures.expected stateNeedsAccordingToDevelopment establishesSpecialEconomicAreas implementsPilotPolicyMeasuresInSomeRegions = .negated ↔ (stateNeedsAccordingToDevelopment = .established ∧ (establishesSpecialEconomicAreas = .negated ∧ implementsPilotPolicyMeasuresInSomeRegions = .negated)) := by
  cases stateNeedsAccordingToDevelopment <;> cases establishesSpecialEconomicAreas <;> cases implementsPilotPolicyMeasuresInSomeRegions <;> decide

theorem art13_special_economic_areas_and_pilot_policy_measures_gate_undetermined_witness :
    art13SpecialEconomicAreasAndPilotPolicyMeasures.expected .undetermined .established .established = .undetermined := by decide

theorem art13_special_economic_areas_and_pilot_policy_measures_provision_article : art13SpecialEconomicAreasAndPilotPolicyMeasures.provision.article = .ordinary 13 := by decide

theorem art14_preferential_treatment_authorisation_states :
    art14PreferentialTreatmentAuthorisation.expected .established .established .established = .established ∧
    art14PreferentialTreatmentAuthorisation.expected .established .established .negated = .negated ∧
    art14PreferentialTreatmentAuthorisation.expected .established .established .undetermined = .undetermined := by decide

theorem art14_preferential_treatment_authorisation_established_iff (foreignInvestorOrFie : FactStatus) (basisInLawsOrAdministrativeRegulationsOrStateCouncilProvisions : FactStatus) (enjoysPreferentialTreatment : FactStatus) :
    art14PreferentialTreatmentAuthorisation.expected foreignInvestorOrFie basisInLawsOrAdministrativeRegulationsOrStateCouncilProvisions enjoysPreferentialTreatment = .established ↔ ((foreignInvestorOrFie = .established ∧ basisInLawsOrAdministrativeRegulationsOrStateCouncilProvisions = .established) ∧ enjoysPreferentialTreatment = .established) := by
  cases foreignInvestorOrFie <;> cases basisInLawsOrAdministrativeRegulationsOrStateCouncilProvisions <;> cases enjoysPreferentialTreatment <;> decide

theorem art14_preferential_treatment_authorisation_negated_iff (foreignInvestorOrFie : FactStatus) (basisInLawsOrAdministrativeRegulationsOrStateCouncilProvisions : FactStatus) (enjoysPreferentialTreatment : FactStatus) :
    art14PreferentialTreatmentAuthorisation.expected foreignInvestorOrFie basisInLawsOrAdministrativeRegulationsOrStateCouncilProvisions enjoysPreferentialTreatment = .negated ↔ ((foreignInvestorOrFie = .established ∧ basisInLawsOrAdministrativeRegulationsOrStateCouncilProvisions = .established) ∧ enjoysPreferentialTreatment = .negated) := by
  cases foreignInvestorOrFie <;> cases basisInLawsOrAdministrativeRegulationsOrStateCouncilProvisions <;> cases enjoysPreferentialTreatment <;> decide

theorem art14_preferential_treatment_authorisation_gate_undetermined_witness :
    art14PreferentialTreatmentAuthorisation.expected .established .undetermined .established = .undetermined ∧
    art14PreferentialTreatmentAuthorisation.expected .undetermined .established .established = .undetermined ∧
    art14PreferentialTreatmentAuthorisation.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art14_preferential_treatment_authorisation_provision_article : art14PreferentialTreatmentAuthorisation.provision.article = .ordinary 14 := by decide

end CnLaw.Semantics.Economic.ForeignInvestment.PromotionAndManagementFoundations
