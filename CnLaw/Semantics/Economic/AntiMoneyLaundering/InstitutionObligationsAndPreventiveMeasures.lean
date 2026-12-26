import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反洗钱法》第27、28、31、33、35—42条 · 金融机构反洗钱义务与特别预防措施
2006-10-31 通过，2024-11-08 第十四届全国人民代表大会常务委员会第十二次会议修订，2025-01-01 施行，
共 7 章 65 条。版别键取施行日 2025-01-01，与 corpus/national/cn_05_039/source.json
（edition 2024-11-08 为修订通过日、effective 2025-01-01、kind consolidated_edition、
mirror_commit 8cfb75cf）及 reports/national_300_skeleton_index.json 一致；本区间条号自 2024 年
修订施行以来无位移，无旧版条号陷阱。官方法条全文（国家市场监督管理总局公布的现行有效文本、
国家法律法规数据库 flk.npc.gov.cn）与仓库固定镜像 CnLawNational.N.Economic.S039
（i_45—i_80 对应 s_27—s_42，120 款规范节点／150 条霍菲尔德规范）及
corpus/national/cn_05_039/articles 逐条双向核对；source.quotation 均为镜像记录逐字子串。

本模块落入既有唯一权威目录 CnLaw/Semantics/Economic/AntiMoneyLaundering，覆盖第三章
「反洗钱义务」第27、28、31、33、35、36、37、38、39、40、41、42条共12条：内部控制与审计监督、
客户尽职调查禁止、代理与受益人身份核实、部门核实与配合、大额与可疑交易报告、新技术风险评估、
集团统筹与信息共享、单位个人配合与风险管理措施、异议处理与救济、特别预防措施与名单异议、
金融机构名单核查、特定非金融机构参照适用。同法既有登记分片覆盖第29、30、32、34、43、44、45、
52、53、54、55、56条，本专题区间与之零重叠；第1—26条、第43—65条不在本专题范围。
同题 CLOSED 未合并 PR（覆盖第28、31、35、38—41条）不构成在审或已合并冲突，本轮按最新规范重做
并扩展至本章全部未登记条款，模块、登记分片与双语映射均为新命名路径。

所有未核实事实用 CnLaw.Kernel.Organization 的 FactStatus 三值表示，
合取由 negated 主导、析取由 established 主导（强克莱尼）；「可以」裁量授权与
「应当」羁束义务分列，禁止规范作恒等映射不以 .not 倒置，法定例外以独立门控表达，
授权、批准、认定与必要条作失败关闭门控且未获确证不越级，开放列举与兜底由外部事实核定，
范围外保持未定。第27条机构形式与培训周期、第28条身份不明与匿名假名账户认定、第31条人身保险
信托等合同、第33条部门清单与必要便利、第35条规定金额与一定期限与及时标准、第36条新技术
新产品新业务清单、第37条集团结构与必要信息、第38条真实有效与如实提供、第39条十五日处理期限
与及时标准与基本的必需金融服务、第40条三类名单与措施定义与基本开支、第41条名单获取与核查
程序、第42条特定业务与行业特点等开放列举、开放概念与转致内容均由外部核定；本模块不硬编码
天数、金额、比例或技术清单，不以裸 Nat 表达日期，期限数值衔接 CnLaw.Kernel.TimePeriod 的
公历期间内核；多分量输出逐分量锁死，术语相对性按法按条按款限定作用域。
镜像 i_61#1 引文止于分句逗号、i_68#1 止于分号、i_75#1 止于引导句冒号，截断处后段字句
另建模型或在双语映射与审查记录披露，不虚构镜像不存在的引文字句。
-/

namespace CnLaw.Semantics.Economic.AntiMoneyLaundering.InstitutionObligationsAndPreventiveMeasures
open CnLaw CnLaw.Organization

/-- 金融机构应当依照本法规定建立健全反洗钱内部控制制度，设立专门机构或者指定内设机构牵头负责反洗钱工作，根据经营规模和洗钱风险状况配备相应的人员，按照要求开展反洗钱培训和宣传 -/
@[legal_model] def art27InternalControlSystemDuties : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 27) "1"
       "金融机构应当依照本法规定建立健全反洗钱内部控制制度，设立专门机构或者指定内设机构牵头负责反洗钱工作，根据经营规模和洗钱风险状况配备相应的人员，按照要求开展反洗钱培训和宣传。"
     methods := [.literal, .systematic]
     conclusion := "金融机构应当依照本法规定建立健全反洗钱内部控制制度，设立专门机构或者指定内设机构牵头负责反洗钱工作，根据经营规模和洗钱风险状况配备相应的人员，按照要求开展反洗钱培训和宣传"
     scopeNote := "「应当」为羁束义务，建立健全内控制度、设立专门机构或者指定内设机构、按经营规模与洗钱风险配备人员、按要求开展培训宣传四项并列合取、由 negated 主导；「依照本法规定」「根据经营规模和洗钱风险状况」「按照要求」为转致与开放概念由外部核定，不臆造机构形式、人数或培训周期，不把羁束义务弱化为可以，术语相对性限定本条第1款。"
     externalFacts := ["依照本法规定建立健全反洗钱内部控制制度", "设立专门机构或者指定内设机构牵头负责反洗钱工作", "根据经营规模和洗钱风险状况配备相应的人员", "按照要求开展反洗钱培训和宣传"] },
   fun establishesAmlInternalControlSystem designatesSpecialOrInternalLeadUnit staffsAccordingToScaleAndRisk conductsAmlTrainingAndPublicityAsRequired => (establishesAmlInternalControlSystem).and ((designatesSpecialOrInternalLeadUnit).and ((staffsAccordingToScaleAndRisk).and (conductsAmlTrainingAndPublicityAsRequired)))⟩

/-- 金融机构应当定期评估洗钱风险状况并制定相应的风险管理制度和流程，根据需要建立相关信息系统 -/
@[legal_model] def art27RiskAssessmentAndInfoSystemDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 27) "2"
       "金融机构应当定期评估洗钱风险状况并制定相应的风险管理制度和流程，根据需要建立相关信息系统。"
     methods := [.literal, .systematic]
     conclusion := "金融机构应当定期评估洗钱风险状况并制定相应的风险管理制度和流程，根据需要建立相关信息系统"
     scopeNote := "「应当」定期评估并制定制度流程为羁束义务，与「根据需要建立相关信息系统」并列合取；「定期」「根据需要」「相应」为开放概念由外部核定，不硬编码周期、不把依需要而定的建系统义务编码为无条件义务，任一项未定且无明确否定时整体保持未定、有明确否定即由 negated 主导，术语相对性限定本条第2款。"
     externalFacts := ["定期评估洗钱风险状况", "制定相应的风险管理制度和流程", "根据需要建立相关信息系统"] },
   fun periodicallyAssessesMoneyLaunderingRisk formulatesRiskManagementSystemsAndProcesses establishesRelevantInfoSystemAsNeeded => ((periodicallyAssessesMoneyLaunderingRisk).and (formulatesRiskManagementSystemsAndProcesses)).and (establishesRelevantInfoSystemAsNeeded)⟩

/-- 金融机构应当通过内部审计或者社会审计等方式，监督反洗钱内部控制制度的有效实施 -/
@[legal_model] def art27AuditSupervisionOfEffectiveImplementation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 27) "3"
       "金融机构应当通过内部审计或者社会审计等方式，监督反洗钱内部控制制度的有效实施。"
     methods := [.literal, .systematic]
     conclusion := "金融机构应当通过内部审计或者社会审计等方式，监督反洗钱内部控制制度的有效实施"
     scopeNote := "「应当」监督为羁束义务，以内部审计或者社会审计等方式作 established 主导择一析取的失败关闭门控；「或者」「等方式」属开放列举由外部核定、不建有限枚举、不臆断审计主体清单，门控未获确证时返回未定不越级，术语相对性限定本条第3款。"
     externalFacts := ["通过内部审计或者社会审计等方式", "监督反洗钱内部控制制度的有效实施"] },
   fun internalAuditConducted socialAuditOrOtherMeansConducted supervisesEffectiveImplementationOfInternalControl => if (internalAuditConducted).or (socialAuditOrOtherMeansConducted) = .established then supervisesEffectiveImplementationOfInternalControl else .undetermined⟩

/-- 金融机构的负责人对反洗钱内部控制制度的有效实施负责 -/
@[legal_model] def art27HeadResponsibilityForImplementation : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 27) "4"
       "金融机构的负责人对反洗钱内部控制制度的有效实施负责。"
     methods := [.literal, .systematic]
     conclusion := "金融机构的负责人对反洗钱内部控制制度的有效实施负责"
     scopeNote := "「对……负责」为责任归属的羁束规范，以金融机构负责人身份为必要条失败关闭门控；不编码罚则、行政责任或具体责任形式，不外推为机构整体义务，主体术语相对性与本条前3款金融机构义务分列。"
     externalFacts := ["金融机构的负责人", "对反洗钱内部控制制度的有效实施负责"] },
   fun headOfFinancialInstitution responsibleForEffectiveImplementationOfAmlInternalControl => if headOfFinancialInstitution = .established then responsibleForEffectiveImplementationOfAmlInternalControl else .undetermined⟩

/-- 金融机构应当按照规定建立客户尽职调查制度 -/
@[legal_model] def art28EstablishCustomerDueDiligenceSystemDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 28) "1"
       "金融机构应当按照规定建立客户尽职调查制度。"
     methods := [.literal, .systematic]
     conclusion := "金融机构应当按照规定建立客户尽职调查制度"
     scopeNote := "「应当按照规定建立」为羁束义务，以金融机构为必要条失败关闭门控；「规定」为转致由外部核定，不臆造尽职调查措施清单、适用情形或程序，不把羁束义务编码为许可，术语相对性限定本条第1款。"
     externalFacts := ["金融机构", "按照规定建立客户尽职调查制度"] },
   fun financialInstitution establishesCustomerDueDiligenceSystemAsPrescribed => if financialInstitution = .established then establishesCustomerDueDiligenceSystemAsPrescribed else .undetermined⟩

/-- 金融机构不得为身份不明的客户提供服务或者与其进行交易，不得为客户开立匿名账户或者假名账户，不得为冒用他人身份的客户开立账户 -/
@[legal_model] def art28ProhibitionOnUnidentifiedAnonymousAndImpersonatedCustomers : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 28) "2"
       "金融机构不得为身份不明的客户提供服务或者与其进行交易，不得为客户开立匿名账户或者假名账户，不得为冒用他人身份的客户开立账户。"
     methods := [.literal, .systematic]
     conclusion := "金融机构不得为身份不明的客户提供服务或者与其进行交易，不得为客户开立匿名账户或者假名账户，不得为冒用他人身份的客户开立账户"
     scopeNote := "「不得」三项为禁止规范，作以三类被禁止事实 established 主导择一析取为触发的恒等映射，established 事实→established 禁止成立，不以 .not 倒置含义；身份不明、匿名账户或者假名账户、冒用他人身份由外部核定，不建有限枚举，禁止仅及于所列三类行为、不外推为处罚或合同无效，范围外保持未定，术语相对性限定本条第2款。"
     externalFacts := ["为身份不明的客户提供服务或者与其进行交易", "为客户开立匿名账户或者假名账户", "为冒用他人身份的客户开立账户"] },
   fun serviceOrTransactionForUnidentifiedCustomer opensAnonymousOrFictitiousNameAccount opensAccountForIdentityUsurper prohibitionOnThreeListedBehavioursEstablished => if ((serviceOrTransactionForUnidentifiedCustomer).or (opensAnonymousOrFictitiousNameAccount)).or (opensAccountForIdentityUsurper) = .established then prohibitionOnThreeListedBehavioursEstablished else .undetermined⟩

/-- 客户由他人代理办理业务的，金融机构应当按照规定核实代理关系，识别并核实代理人的身份 -/
@[legal_model] def art31AgencyRelationshipAndAgentIdentityVerification : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 31) "1"
       "客户由他人代理办理业务的，金融机构应当按照规定核实代理关系，识别并核实代理人的身份。"
     methods := [.literal, .systematic]
     conclusion := "客户由他人代理办理业务的，金融机构应当按照规定核实代理关系，识别并核实代理人的身份"
     scopeNote := "「客户由他人代理办理业务」为必要条失败关闭门控，「应当按照规定核实代理关系」与「识别并核实代理人的身份」两项羁束义务合取、由 negated 主导；「按照规定」为转致由外部核定，门控未获确证时返回未定不越级，术语相对性限定本条第1款。"
     externalFacts := ["客户由他人代理办理业务", "按照规定核实代理关系", "识别并核实代理人的身份"] },
   fun customerRepresentedByAnotherPerson verifiesAgencyRelationshipAsPrescribed identifiesAndVerifiesAgentIdentity => if customerRepresentedByAnotherPerson = .established then (verifiesAgencyRelationshipAsPrescribed).and (identifiesAndVerifiesAgentIdentity) else .undetermined⟩

/-- 金融机构与客户订立人身保险、信托等合同，合同的受益人不是客户本人的，金融机构应当识别并核实受益人的身份 -/
@[legal_model] def art31BeneficiaryIdentityVerificationInInsuranceTrustContracts : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 31) "2"
       "金融机构与客户订立人身保险、信托等合同，合同的受益人不是客户本人的，金融机构应当识别并核实受益人的身份。"
     methods := [.literal, .systematic]
     conclusion := "金融机构与客户订立人身保险、信托等合同，合同的受益人不是客户本人的，金融机构应当识别并核实受益人的身份"
     scopeNote := "以订立人身保险、信托等合同与受益人不是客户本人两项合取为失败关闭门控，「应当识别并核实受益人的身份」为羁束义务；「人身保险、信托等合同」属开放列举由外部核定、不建有限枚举，与第1款代理关系核实按款分列、不互推，术语相对性限定本条第2款。"
     externalFacts := ["订立人身保险、信托等合同", "合同的受益人不是客户本人", "应当识别并核实受益人的身份"] },
   fun concludesLifeInsuranceTrustEtcContract beneficiaryIsNotCustomerItself identifiesAndVerifiesBeneficiaryIdentity => if (concludesLifeInsuranceTrustEtcContract).and (beneficiaryIsNotCustomerItself) = .established then identifiesAndVerifiesBeneficiaryIdentity else .undetermined⟩

/-- 金融机构进行客户尽职调查，可以通过反洗钱行政主管部门以及公安、市场监督管理、民政、税务、移民管理、电信管理等部门依法核实客户身份等有关信息 -/
@[legal_model] def art33MayVerifyCustomerIdentityThroughDepartments : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 33) "1"
       "金融机构进行客户尽职调查，可以通过反洗钱行政主管部门以及公安、市场监督管理、民政、税务、移民管理、电信管理等部门依法核实客户身份等有关信息，"
     methods := [.literal, .systematic]
     conclusion := "金融机构进行客户尽职调查，可以通过反洗钱行政主管部门以及公安、市场监督管理、民政、税务、移民管理、电信管理等部门依法核实客户身份等有关信息"
     scopeNote := "「可以」为裁量授权非羁束义务，以进行客户尽职调查为必要条失败关闭门控；反洗钱行政主管部门以及公安、市场监督管理、民政、税务、移民管理、电信管理等部门与「等」「有关信息」为开放列举由外部核定、不建有限枚举、不把授权编码为义务；镜像引文止于引导分句逗号，后段「相关部门应当依法予以支持」另见下一模型，术语相对性限定本条第1款前段。"
     externalFacts := ["金融机构进行客户尽职调查", "可以依法核实客户身份等有关信息", "所列部门与「等」为开放列举"] },
   fun conductingCustomerDueDiligence mayVerifyCustomerIdentityInfoThroughListedDepartments => if conductingCustomerDueDiligence = .established then mayVerifyCustomerIdentityInfoThroughListedDepartments else .undetermined⟩

/-- 相关部门应当依法予以支持 -/
@[legal_model] def art33RelevantDepartmentsLawfulSupportDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 33) "1"
       "相关部门应当依法予以支持。"
     methods := [.literal, .systematic]
     conclusion := "相关部门应当依法予以支持"
     scopeNote := "「应当依法予以支持」为羁束义务，以相关部门为必要条失败关闭门控；「依法」为转致由外部核定，不臆造支持方式、范围或时限；与前句金融机构的「可以核实」按主体相对性分列，授权与义务不互推，术语相对性限定本条第1款后段。"
     externalFacts := ["相关部门", "应当依法予以支持"] },
   fun relevantDepartments lawfullySupportsIdentityVerification => if relevantDepartments = .established then lawfullySupportsIdentityVerification else .undetermined⟩

/-- 国务院反洗钱行政主管部门应当协调推动相关部门为金融机构开展客户尽职调查提供必要的便利 -/
@[legal_model] def art33AuthorityCoordinationForDueDiligenceFacilitation : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 33) "2"
       "国务院反洗钱行政主管部门应当协调推动相关部门为金融机构开展客户尽职调查提供必要的便利。"
     methods := [.literal, .systematic]
     conclusion := "国务院反洗钱行政主管部门应当协调推动相关部门为金融机构开展客户尽职调查提供必要的便利"
     scopeNote := "「应当协调推动」为羁束义务，以国务院反洗钱行政主管部门为必要条失败关闭门控；「必要的便利」为开放概念由外部核定，不臆造便利内容或程序；主体限于国务院反洗钱行政主管部门，与第1款金融机构、相关部门按主体相对性分列，术语相对性限定本条第2款。"
     externalFacts := ["国务院反洗钱行政主管部门", "协调推动相关部门为金融机构开展客户尽职调查提供必要的便利"] },
   fun stateCouncilAmlAdministrativeAuthority coordinatesAndPromotesNecessaryFacilitationForDueDiligence => if stateCouncilAmlAdministrativeAuthority = .established then coordinatesAndPromotesNecessaryFacilitationForDueDiligence else .undetermined⟩

/-- 金融机构应当按照规定执行大额交易报告制度，客户单笔交易或者在一定期限内的累计交易超过规定金额的，应当及时向反洗钱监测分析机构报告 -/
@[legal_model] def art35LargeTransactionReportingDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 35) "1"
       "金融机构应当按照规定执行大额交易报告制度，客户单笔交易或者在一定期限内的累计交易超过规定金额的，应当及时向反洗钱监测分析机构报告。"
     methods := [.literal, .systematic]
     conclusion := "金融机构应当按照规定执行大额交易报告制度，客户单笔交易或者在一定期限内的累计交易超过规定金额的，应当及时向反洗钱监测分析机构报告"
     scopeNote := "两分量逐分量锁死：第一分量「应当按照规定执行大额交易报告制度」为羁束义务，以金融机构为必要条失败关闭门控；第二分量以客户单笔交易或者在一定期限内的累计交易超过规定金额作 established 主导择一析取门控，触发「应当及时向反洗钱监测分析机构报告」羁束义务。「规定金额」「一定期限」「及时」「按照规定」均由外部核定，期限与金额衔接 CnLaw.Kernel.TimePeriod 的公历期间内核与整数分金额口径，本模型不硬编码天数或金额、不以裸 Nat 表达日期；术语相对性限定本条第1款。"
     externalFacts := ["按照规定执行大额交易报告制度", "客户单笔交易超过规定金额", "在一定期限内的累计交易超过规定金额", "应当及时向反洗钱监测分析机构报告"] },
   fun financialInstitution executesLargeTransactionReportingSystem singleTransactionExceedsPrescribedAmount cumulativeTransactionExceedsPrescribedAmountInPeriod timelyReportsToAmlMonitoringAndAnalysisAgency => (if financialInstitution = .established then executesLargeTransactionReportingSystem else .undetermined, if (singleTransactionExceedsPrescribedAmount).or (cumulativeTransactionExceedsPrescribedAmountInPeriod) = .established then timelyReportsToAmlMonitoringAndAnalysisAgency else .undetermined)⟩

/-- 金融机构应当按照规定执行可疑交易报告制度，制定并不断优化监测标准，有效识别、分析可疑交易活动，及时向反洗钱监测分析机构提交可疑交易报告 -/
@[legal_model] def art35SuspiciousTransactionReportingDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 35) "2"
       "金融机构应当按照规定执行可疑交易报告制度，制定并不断优化监测标准，有效识别、分析可疑交易活动，及时向反洗钱监测分析机构提交可疑交易报告；"
     methods := [.literal, .systematic]
     conclusion := "金融机构应当按照规定执行可疑交易报告制度，制定并不断优化监测标准，有效识别、分析可疑交易活动，及时向反洗钱监测分析机构提交可疑交易报告"
     scopeNote := "「应当」为羁束义务，执行制度、制定并不断优化监测标准、有效识别分析可疑交易活动、及时提交可疑交易报告四项并列合取、由 negated 主导；「按照规定」「不断优化」「有效」「及时」为转致与开放概念由外部核定，不硬编码周期或天数；镜像引文止于分号，后段保密义务另见下一模型，术语相对性限定本条第2款前段。"
     externalFacts := ["按照规定执行可疑交易报告制度", "制定并不断优化监测标准", "有效识别、分析可疑交易活动", "及时向反洗钱监测分析机构提交可疑交易报告"] },
   fun executesSuspiciousTransactionReportingSystem formulatesAndOptimisesMonitoringStandards effectivelyIdentifiesAndAnalysesSuspiciousTransactions timelySubmitsSuspiciousTransactionReport => ((executesSuspiciousTransactionReportingSystem).and (formulatesAndOptimisesMonitoringStandards)).and ((effectivelyIdentifiesAndAnalysesSuspiciousTransactions).and (timelySubmitsSuspiciousTransactionReport))⟩

/-- 提交可疑交易报告的情况应当保密 -/
@[legal_model] def art35ConfidentialityOfSuspiciousReportSubmission : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 35) "2"
       "提交可疑交易报告的情况应当保密。"
     methods := [.literal, .systematic]
     conclusion := "提交可疑交易报告的情况应当保密"
     scopeNote := "「应当保密」为羁束义务，以提交可疑交易报告的情况为必要条失败关闭门控；保密范围与法定例外由外部核定，不外推为对客户的披露义务、不臆造罚则，不以 .not 倒置，术语相对性限定本条第2款后段。"
     externalFacts := ["提交可疑交易报告的情况", "应当保密"] },
   fun circumstancesOfSubmittingSuspiciousTransactionReport keptConfidential => if circumstancesOfSubmittingSuspiciousTransactionReport = .established then keptConfidential else .undetermined⟩

/-- 金融机构应当在反洗钱行政主管部门的指导下，关注、评估运用新技术、新产品、新业务等带来的洗钱风险，根据情形采取相应措施，降低洗钱风险 -/
@[legal_model] def art36NewTechnologyRiskAssessmentAndMeasures : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 36) "1"
       "金融机构应当在反洗钱行政主管部门的指导下，关注、评估运用新技术、新产品、新业务等带来的洗钱风险，根据情形采取相应措施，降低洗钱风险。"
     methods := [.literal, .systematic]
     conclusion := "金融机构应当在反洗钱行政主管部门的指导下，关注、评估运用新技术、新产品、新业务等带来的洗钱风险，根据情形采取相应措施，降低洗钱风险"
     scopeNote := "「应当……关注、评估……根据情形采取相应措施，降低洗钱风险」为羁束义务，以在反洗钱行政主管部门指导下与关注评估运用新技术、新产品、新业务等带来的洗钱风险两项合取为失败关闭门控，采取相应措施与降低洗钱风险并列合取；「等」「根据情形」「相应措施」为开放列举与开放概念由外部核定，不臆造技术清单或措施种类，门控未获确证时返回未定不越级，术语相对性限定本条。"
     externalFacts := ["在反洗钱行政主管部门的指导下", "关注、评估运用新技术、新产品、新业务等带来的洗钱风险", "根据情形采取相应措施", "降低洗钱风险"] },
   fun underGuidanceOfAmlAdministrativeAuthority assessesRiskFromNewTechProductsBusinessEtc adoptsCorrespondingMeasuresAccordingToCircumstances reducesMoneyLaunderingRisk => if (underGuidanceOfAmlAdministrativeAuthority).and (assessesRiskFromNewTechProductsBusinessEtc) = .established then (adoptsCorrespondingMeasuresAccordingToCircumstances).and (reducesMoneyLaunderingRisk) else .undetermined⟩

/-- 在境内外设有分支机构或者控股其他金融机构的金融机构，以及金融控股公司，应当在总部或者集团层面统筹安排反洗钱工作 -/
@[legal_model] def art37GroupLevelAmlArrangementDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 37) "1"
       "在境内外设有分支机构或者控股其他金融机构的金融机构，以及金融控股公司，应当在总部或者集团层面统筹安排反洗钱工作。"
     methods := [.literal, .systematic]
     conclusion := "在境内外设有分支机构或者控股其他金融机构的金融机构，以及金融控股公司，应当在总部或者集团层面统筹安排反洗钱工作"
     scopeNote := "主体范围「在境内外设有分支机构或者控股其他金融机构的金融机构，以及金融控股公司」作 established 主导择一析取的必要条失败关闭门控，「应当……统筹安排」为羁束义务；总部或者集团层面由外部核定，不建有限枚举、不臆断集团结构认定标准，与后段信息共享义务分列，术语相对性限定本条前段。"
     externalFacts := ["在境内外设有分支机构或者控股其他金融机构的金融机构", "金融控股公司", "应当在总部或者集团层面统筹安排反洗钱工作"] },
   fun financialInstitutionWithDomesticOrOverseasBranchesOrControllingOthers financialHoldingCompany coordinatesAmlWorkAtHeadOfficeOrGroupLevel => if (financialInstitutionWithDomesticOrOverseasBranchesOrControllingOthers).or (financialHoldingCompany) = .established then coordinatesAmlWorkAtHeadOfficeOrGroupLevel else .undetermined⟩

/-- 为履行反洗钱义务在公司内部、集团成员之间共享必要的反洗钱信息的，应当明确信息共享机制和程序 -/
@[legal_model] def art37InformationSharingMechanismDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 37) "1"
       "为履行反洗钱义务在公司内部、集团成员之间共享必要的反洗钱信息的，应当明确信息共享机制和程序。"
     methods := [.literal, .systematic]
     conclusion := "为履行反洗钱义务在公司内部、集团成员之间共享必要的反洗钱信息的，应当明确信息共享机制和程序"
     scopeNote := "「为履行反洗钱义务……共享必要的反洗钱信息的」为必要条失败关闭门控，「应当明确信息共享机制和程序」为羁束义务；共享范围与「必要」由外部核定，不以 .not 把不共享编码为禁止、不臆造机制内容，术语相对性限定本条中段。"
     externalFacts := ["在公司内部、集团成员之间共享必要的反洗钱信息", "应当明确信息共享机制和程序"] },
   fun sharesNecessaryAmlInformationWithinCompanyOrAmongGroupMembers specifiesInformationSharingMechanismAndProcedures => if sharesNecessaryAmlInformationWithinCompanyOrAmongGroupMembers = .established then specifiesInformationSharingMechanismAndProcedures else .undetermined⟩

/-- 共享反洗钱信息，应当符合有关信息保护的法律规定，并确保相关信息不被用于反洗钱和反恐怖主义融资以外的用途 -/
@[legal_model] def art37InformationProtectionAndUseLimitation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 37) "1"
       "共享反洗钱信息，应当符合有关信息保护的法律规定，并确保相关信息不被用于反洗钱和反恐怖主义融资以外的用途。"
     methods := [.literal, .systematic]
     conclusion := "共享反洗钱信息，应当符合有关信息保护的法律规定，并确保相关信息不被用于反洗钱和反恐怖主义融资以外的用途"
     scopeNote := "以共享反洗钱信息为必要条失败关闭门控，「应当符合有关信息保护的法律规定」与「确保相关信息不被用于……以外的用途」两项羁束义务合取、由 negated 主导；信息保护法律规定为转致由外部核定，用途限制作恒等表达不以 .not 倒置、不臆造例外清单，术语相对性限定本条后段。"
     externalFacts := ["共享反洗钱信息", "应当符合有关信息保护的法律规定", "确保相关信息不被用于反洗钱和反恐怖主义融资以外的用途"] },
   fun sharesAmlInformation compliesWithInformationProtectionLaws ensuresInformationNotUsedBeyondAmlAndCtfPurposes => if sharesAmlInformation = .established then (compliesWithInformationProtectionLaws).and (ensuresInformationNotUsedBeyondAmlAndCtfPurposes) else .undetermined⟩

/-- 与金融机构存在业务关系的单位和个人应当配合金融机构的客户尽职调查，提供真实有效的身份证件或者其他身份证明文件，准确、完整填报身份信息，如实提供与交易和资金相关的资料 -/
@[legal_model] def art38CooperationWithDueDiligenceDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 38) "1"
       "与金融机构存在业务关系的单位和个人应当配合金融机构的客户尽职调查，提供真实有效的身份证件或者其他身份证明文件，准确、完整填报身份信息，如实提供与交易和资金相关的资料。"
     methods := [.literal, .systematic]
     conclusion := "与金融机构存在业务关系的单位和个人应当配合金融机构的客户尽职调查，提供真实有效的身份证件或者其他身份证明文件，准确、完整填报身份信息，如实提供与交易和资金相关的资料"
     scopeNote := "「与金融机构存在业务关系的单位和个人」为必要条失败关闭门控，「应当配合……提供……填报……如实提供」四项羁束义务合取、由 negated 主导；「真实有效」「准确、完整」「如实」与资料范围由外部核定，不臆造材料清单，主体术语相对性与本条第2款金融机构措施分列，门控未获确证时返回未定不越级。"
     externalFacts := ["与金融机构存在业务关系的单位和个人", "配合金融机构的客户尽职调查", "提供真实有效的身份证件或者其他身份证明文件", "准确、完整填报身份信息", "如实提供与交易和资金相关的资料"] },
   fun unitOrIndividualHasBusinessRelationshipWithFinancialInstitution cooperatesWithCustomerDueDiligence providesAuthenticEffectiveIdentityDocuments accuratelyAndCompletelyFillsIdentityInformation truthfullyProvidesTransactionAndFundRelatedMaterials => if unitOrIndividualHasBusinessRelationshipWithFinancialInstitution = .established then ((cooperatesWithCustomerDueDiligence).and (providesAuthenticEffectiveIdentityDocuments)).and ((accuratelyAndCompletelyFillsIdentityInformation).and (truthfullyProvidesTransactionAndFundRelatedMaterials)) else .undetermined⟩

/-- 单位和个人拒不配合金融机构依照本法采取的合理的客户尽职调查措施的，金融机构按照规定的程序，可以采取限制或者拒绝办理业务、终止业务关系等洗钱风险管理措施，并根据情况提交可疑交易报告 -/
@[legal_model] def art38RiskManagementMeasuresOnRefusalOfCooperation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 38) "2"
       "单位和个人拒不配合金融机构依照本法采取的合理的客户尽职调查措施的，金融机构按照规定的程序，可以采取限制或者拒绝办理业务、终止业务关系等洗钱风险管理措施，并根据情况提交可疑交易报告。"
     methods := [.literal, .systematic]
     conclusion := "单位和个人拒不配合金融机构依照本法采取的合理的客户尽职调查措施的，金融机构按照规定的程序，可以采取限制或者拒绝办理业务、终止业务关系等洗钱风险管理措施，并根据情况提交可疑交易报告"
     scopeNote := "以拒不配合合理的客户尽职调查措施与按照规定的程序两项合取为失败关闭门控；「可以采取」为裁量授权非羁束义务，「限制或者拒绝办理业务、终止业务关系等洗钱风险管理措施」属开放列举由外部核定、不建有限枚举；「并根据情况提交可疑交易报告」并列但以根据情况为外部核定，不把裁量编码为义务、不臆造程序内容，术语相对性限定本条第2款。"
     externalFacts := ["拒不配合合理的客户尽职调查措施", "按照规定的程序", "可以采取限制或者拒绝办理业务、终止业务关系等洗钱风险管理措施", "并根据情况提交可疑交易报告"] },
   fun unitOrIndividualRefusesReasonableDueDiligenceMeasures financialInstitutionFollowsPrescribedProcedures mayAdoptRiskManagementMeasuresSuchAsRestrictionRefusalTermination submitsSuspiciousTransactionReportAccordingToCircumstances => if (unitOrIndividualRefusesReasonableDueDiligenceMeasures).and (financialInstitutionFollowsPrescribedProcedures) = .established then (mayAdoptRiskManagementMeasuresSuchAsRestrictionRefusalTermination).and (submitsSuspiciousTransactionReportAccordingToCircumstances) else .undetermined⟩

/-- 单位和个人对金融机构采取洗钱风险管理措施有异议的，可以向金融机构提出 -/
@[legal_model] def art39MayRaiseObjectionToFinancialInstitution : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 39) "1"
       "单位和个人对金融机构采取洗钱风险管理措施有异议的，可以向金融机构提出。"
     methods := [.literal, .systematic]
     conclusion := "单位和个人对金融机构采取洗钱风险管理措施有异议的，可以向金融机构提出"
     scopeNote := "「可以向金融机构提出」为权利性与裁量授权规范、非羁束义务，以对金融机构采取洗钱风险管理措施有异议为必要条失败关闭门控；不编码金融机构的对应处理义务（另见同款后段），不臆造异议形式或期限，术语相对性限定本条第1款前段。"
     externalFacts := ["对金融机构采取洗钱风险管理措施有异议", "可以向金融机构提出"] },
   fun unitOrIndividualObjectsToRiskManagementMeasures mayRaiseObjectionToFinancialInstitution => if unitOrIndividualObjectsToRiskManagementMeasures = .established then mayRaiseObjectionToFinancialInstitution else .undetermined⟩

-- anti-false-negative-ok: 十五日处理期限与「及时」标准属法定期限与开放概念，期限数值由 CnLaw.Kernel.TimePeriod 公历期间内核衔接并由外部核定，本模型不以裸 Nat 表达日期、不硬编码天数，故不作定量阈值断定
/-- 金融机构应当在十五日内进行处理，并将结果答复当事人；涉及客户基本的、必需的金融服务的，应当及时处理并答复当事人 -/
@[legal_model] def art39ProcessingAndReplyDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 39) "1"
       "金融机构应当在十五日内进行处理，并将结果答复当事人；涉及客户基本的、必需的金融服务的，应当及时处理并答复当事人。"
     methods := [.literal, .systematic]
     conclusion := "金融机构应当在十五日内进行处理，并将结果答复当事人；涉及客户基本的、必需的金融服务的，应当及时处理并答复当事人"
     scopeNote := "两分量逐分量锁死：第一分量「应当在十五日内进行处理，并将结果答复当事人」为羁束义务，以异议提出为必要条失败关闭门控；第二分量「涉及客户基本的、必需的金融服务的，应当及时处理并答复当事人」为独立法定例外门控，以异议提出与涉及基本必需金融服务两项合取，例外不以 .not 倒置、不否定第一分量的一般规则。「十五日」「及时」「基本的、必需的」为期限与开放概念，期限数值由外部核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核，不以裸 Nat 表达日期，术语相对性限定本条第1款中段。"
     externalFacts := ["应当在十五日内进行处理，并将结果答复当事人", "涉及客户基本的、必需的金融服务", "应当及时处理并答复当事人"] },
   fun objectionRaisedToFinancialInstitution processesWithinFifteenDaysAndReplies concernsBasicEssentialFinancialServices promptlyProcessesAndReplies => (if objectionRaisedToFinancialInstitution = .established then processesWithinFifteenDaysAndReplies else .undetermined, if (objectionRaisedToFinancialInstitution).and (concernsBasicEssentialFinancialServices) = .established then promptlyProcessesAndReplies else .undetermined)⟩

/-- 相关单位和个人逾期未收到答复，或者对处理结果不满意的，可以向反洗钱行政主管部门投诉 -/
@[legal_model] def art39ComplaintToAmlAuthority : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 39) "1"
       "相关单位和个人逾期未收到答复，或者对处理结果不满意的，可以向反洗钱行政主管部门投诉。"
     methods := [.literal, .systematic]
     conclusion := "相关单位和个人逾期未收到答复，或者对处理结果不满意的，可以向反洗钱行政主管部门投诉"
     scopeNote := "「逾期未收到答复，或者对处理结果不满意」为 established 主导择一析取的必要条失败关闭门控；「可以向反洗钱行政主管部门投诉」为权利性与裁量授权规范、非羁束义务；「逾期」以第1款十五日期限为参照由外部核定、不以裸 Nat 表达日期，不臆造投诉程序或时限，术语相对性限定本条第1款后段。"
     externalFacts := ["逾期未收到答复", "对处理结果不满意", "可以向反洗钱行政主管部门投诉"] },
   fun noReplyAfterDeadline dissatisfiedWithProcessingResult mayComplainToAmlAdministrativeAuthority => if (noReplyAfterDeadline).or (dissatisfiedWithProcessingResult) = .established then mayComplainToAmlAdministrativeAuthority else .undetermined⟩

/-- 前款规定的单位和个人对金融机构采取洗钱风险管理措施有异议的，也可以依法直接向人民法院提起诉讼 -/
@[legal_model] def art39DirectLawsuitRight : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 39) "2"
       "前款规定的单位和个人对金融机构采取洗钱风险管理措施有异议的，也可以依法直接向人民法院提起诉讼。"
     methods := [.literal, .systematic]
     conclusion := "前款规定的单位和个人对金融机构采取洗钱风险管理措施有异议的，也可以依法直接向人民法院提起诉讼"
     scopeNote := "「也可以依法直接向人民法院提起诉讼」为权利性与裁量授权规范、非羁束义务，以前款规定的有异议单位和个人为必要条失败关闭门控；「依法」「直接」「也」表明与投诉、异议并列的开放关系，受理条件与程序为转致由外部核定，本模型不推断穷尽或先后顺位、不编码为义务，术语相对性限定本条第2款。"
     externalFacts := ["前款规定的单位和个人有异议", "可以依法直接向人民法院提起诉讼"] },
   fun unitOrIndividualWithObjectionUnderPrecedingParagraph mayDirectlyFileLawsuitWithPeoplesCourtAccordingToLaw => if unitOrIndividualWithObjectionUnderPrecedingParagraph = .established then mayDirectlyFileLawsuitWithPeoplesCourtAccordingToLaw else .undetermined⟩

/-- 任何单位和个人应当按照国家有关机关要求对下列名单所列对象采取反洗钱特别预防措施 -/
@[legal_model] def art40SpecialPreventiveMeasuresDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 40) "1"
       "任何单位和个人应当按照国家有关机关要求对下列名单所列对象采取反洗钱特别预防措施："
     methods := [.literal, .systematic]
     conclusion := "任何单位和个人应当按照国家有关机关要求对下列名单所列对象采取反洗钱特别预防措施"
     scopeNote := "「应当按照国家有关机关要求」与「对下列名单所列对象」两项合取为失败关闭门控，「采取反洗钱特别预防措施」为羁束义务；「下列名单」三类分项与措施内容由本条第1款分项及第3款外部核定，镜像引文止于引导句冒号（截断），本模型不虚构名单内容、不建有限枚举、不臆造措施种类，术语相对性限定本条第1款引导句。"
     externalFacts := ["按照国家机关要求", "对下列名单所列对象", "采取反洗钱特别预防措施"] },
   fun requirementOfRelevantStateAuthority objectsListedUnderParagraphOne adoptsAmlSpecialPreventiveMeasures => if (requirementOfRelevantStateAuthority).and (objectsListedUnderParagraphOne) = .established then adoptsAmlSpecialPreventiveMeasures else .undetermined⟩

/-- 对前款第一项规定的名单有异议的，当事人可以依照《中华人民共和国反恐怖主义法》的规定申请复核 -/
@[legal_model] def art40ReviewOfTerrorismListUnderCounterTerrorismLaw : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 40) "2"
       "对前款第一项规定的名单有异议的，当事人可以依照《中华人民共和国反恐怖主义法》的规定申请复核。"
     methods := [.literal, .systematic]
     conclusion := "对前款第一项规定的名单有异议的，当事人可以依照《中华人民共和国反恐怖主义法》的规定申请复核"
     scopeNote := "「可以……申请复核」为权利性与裁量授权规范、非羁束义务，以对前款第一项规定的名单有异议为必要条失败关闭门控；《中华人民共和国反恐怖主义法》的具体规定为转致由外部核定，不臆造复核程序、主体或期限，与第（二）（三）项救济路径按项分列，术语相对性限定本条第2款第一分句。"
     externalFacts := ["对前款第一项规定的名单有异议", "可以依照《中华人民共和国反恐怖主义法》的规定申请复核"] },
   fun objectionToListUnderItemOne mayApplyForReviewUnderCounterTerrorismLaw => if objectionToListUnderItemOne = .established then mayApplyForReviewUnderCounterTerrorismLaw else .undetermined⟩

/-- 对前款第二项规定的名单有异议的，当事人可以按照有关程序提出从名单中除去的申请 -/
@[legal_model] def art40RemovalApplicationForUnSanctionsList : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 40) "2"
       "对前款第二项规定的名单有异议的，当事人可以按照有关程序提出从名单中除去的申请。"
     methods := [.literal, .systematic]
     conclusion := "对前款第二项规定的名单有异议的，当事人可以按照有关程序提出从名单中除去的申请"
     scopeNote := "「可以按照有关程序提出从名单中除去的申请」为权利性与裁量授权规范、非羁束义务，以对前款第二项规定的名单有异议为必要条失败关闭门控；「按照有关程序」为转致由外部核定，不臆造程序内容或除名标准，与第（一）（三）项救济路径按项分列、不互推，术语相对性限定本条第2款第二分句。"
     externalFacts := ["对前款第二项规定的名单有异议", "按照有关程序提出从名单中除去的申请"] },
   fun objectionToListUnderItemTwo mayApplyForRemovalFromListUnderRelevantProcedures => if objectionToListUnderItemTwo = .established then mayApplyForRemovalFromListUnderRelevantProcedures else .undetermined⟩

/-- 对前款第三项规定的名单有异议的，当事人可以向作出认定的部门申请行政复议；对行政复议决定不服的，可以依法提起行政诉讼 -/
@[legal_model] def art40ReconsiderationAndLawsuitForMajorRiskList : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 40) "2"
       "对前款第三项规定的名单有异议的，当事人可以向作出认定的部门申请行政复议；对行政复议决定不服的，可以依法提起行政诉讼。"
     methods := [.literal, .systematic]
     conclusion := "对前款第三项规定的名单有异议的，当事人可以向作出认定的部门申请行政复议；对行政复议决定不服的，可以依法提起行政诉讼"
     scopeNote := "两分量逐分量锁死：第一分量「可以向作出认定的部门申请行政复议」为权利性与裁量授权规范，以对第三项名单有异议为必要条失败关闭门控；第二分量「对行政复议决定不服的，可以依法提起行政诉讼」为独立门控（以不服复议决定为条件）。两项均为授权非义务、不以 .not 倒置、不臆造复议或诉讼期限，术语相对性限定本条第2款第三分句。"
     externalFacts := ["对前款第三项规定的名单有异议", "向作出认定的部门申请行政复议", "对行政复议决定不服", "可以依法提起行政诉讼"] },
   fun objectionToListUnderItemThree mayApplyForAdministrativeReconsiderationToDeterminingAuthority dissatisfiedWithReconsiderationDecision mayFileAdministrativeLawsuitAccordingToLaw => (if objectionToListUnderItemThree = .established then mayApplyForAdministrativeReconsiderationToDeterminingAuthority else .undetermined, if dissatisfiedWithReconsiderationDecision = .established then mayFileAdministrativeLawsuitAccordingToLaw else .undetermined)⟩

/-- 反洗钱特别预防措施包括立即停止向名单所列对象及其代理人、受其指使的组织和人员、其直接或者间接控制的组织提供金融等服务或者资金、资产，立即限制相关资金、资产转移等 -/
@[legal_model] def art40DefinitionOfSpecialPreventiveMeasures : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 40) "3"
       "反洗钱特别预防措施包括立即停止向名单所列对象及其代理人、受其指使的组织和人员、其直接或者间接控制的组织提供金融等服务或者资金、资产，立即限制相关资金、资产转移等。"
     methods := [.literal, .systematic]
     conclusion := "反洗钱特别预防措施包括立即停止向名单所列对象及其代理人、受其指使的组织和人员、其直接或者间接控制的组织提供金融等服务或者资金、资产，立即限制相关资金、资产转移等"
     scopeNote := "「包括……，……等」为开放列举定义，以两类措施作 established 主导择一析取、不建有限枚举、不臆断穷尽；「其代理人、受其指使的组织和人员、其直接或者间接控制的组织」「金融等服务或者资金、资产」「相关资金、资产转移」由外部核定，不硬编码对象范围或资产种类；本模型只固定定义性列举，与第1款采取义务、第4款权利救济分列，术语相对性限定本条第3款。"
     externalFacts := ["立即停止向名单所列对象及其代理人等提供金融等服务或者资金、资产", "立即限制相关资金、资产转移等"] },
   fun immediatelyStopsProvidingFinancialServicesOrFundsAssetsToListedObjectsAndRelatedParties immediatelyRestrictsTransferOfRelatedFundsAssets => (immediatelyStopsProvidingFinancialServicesOrFundsAssetsToListedObjectsAndRelatedParties).or (immediatelyRestrictsTransferOfRelatedFundsAssets)⟩

/-- 第一款规定的名单所列对象可以按照规定向国家有关机关申请使用被限制的资金、资产用于单位和个人的基本开支及其他必需支付的费用 -/
@[legal_model] def art40ApplicationForUseOfRestrictedFunds : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 40) "4"
       "第一款规定的名单所列对象可以按照规定向国家有关机关申请使用被限制的资金、资产用于单位和个人的基本开支及其他必需支付的费用。"
     methods := [.literal, .systematic]
     conclusion := "第一款规定的名单所列对象可以按照规定向国家有关机关申请使用被限制的资金、资产用于单位和个人的基本开支及其他必需支付的费用"
     scopeNote := "「可以按照规定……申请使用」为权利性与裁量授权规范、非羁束义务，以第一款规定的名单所列对象为必要条失败关闭门控；「基本开支及其他必需支付的费用」「按照规定」为开放列举与转致由外部核定，不建有限枚举、不编码批准的必然性或额度，术语相对性限定本条第4款前段。"
     externalFacts := ["第一款规定的名单所列对象", "按照规定向国家有关机关申请使用被限制的资金、资产", "用于单位和个人的基本开支及其他必需支付的费用"] },
   fun objectListedUnderParagraphOne appliesToStateAuthorityForUseOfRestrictedFundsForBasicAndNecessaryExpensesAsPrescribed => if objectListedUnderParagraphOne = .established then appliesToStateAuthorityForUseOfRestrictedFundsForBasicAndNecessaryExpensesAsPrescribed else .undetermined⟩

/-- 采取反洗钱特别预防措施应当保护善意第三人合法权益 -/
@[legal_model] def art40ProtectionOfBonaFideThirdParties : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 40) "4"
       "采取反洗钱特别预防措施应当保护善意第三人合法权益，善意第三人可以依法进行权利救济。"
     methods := [.literal, .systematic]
     conclusion := "采取反洗钱特别预防措施应当保护善意第三人合法权益"
     scopeNote := "「应当保护」为羁束义务，以采取反洗钱特别预防措施为必要条失败关闭门控；「善意第三人」「合法权益」为开放概念由外部核定，不臆造认定标准或救济方式（善意第三人权利救济另见下一模型），不以 .not 倒置，术语相对性限定本条第4款中段。"
     externalFacts := ["采取反洗钱特别预防措施", "应当保护善意第三人合法权益"] },
   fun adoptsAmlSpecialPreventiveMeasures protectsLawfulRightsAndInterestsOfBonaFideThirdParties => if adoptsAmlSpecialPreventiveMeasures = .established then protectsLawfulRightsAndInterestsOfBonaFideThirdParties else .undetermined⟩

/-- 善意第三人可以依法进行权利救济 -/
@[legal_model] def art40BonaFideThirdPartyLegalRemedy : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 40) "4"
       "善意第三人可以依法进行权利救济。"
     methods := [.literal, .systematic]
     conclusion := "善意第三人可以依法进行权利救济"
     scopeNote := "「可以依法进行权利救济」为权利性与裁量授权规范、非羁束义务，以善意第三人身份为必要条失败关闭门控；「依法」为转致由外部核定，不臆造救济途径或期限、不与前段保护义务互推，术语相对性限定本条第4款后段。"
     externalFacts := ["善意第三人", "可以依法进行权利救济"] },
   fun bonaFideThirdParty maySeekLegalRemedyAccordingToLaw => if bonaFideThirdParty = .established then maySeekLegalRemedyAccordingToLaw else .undetermined⟩

/-- 金融机构应当识别、评估相关风险并制定相应的制度，及时获取本法第四十条第一款规定的名单，对客户及其交易对象进行核查，采取相应措施，并向反洗钱行政主管部门报告 -/
@[legal_model] def art41InstitutionListCheckingAndReportingDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 41) "1"
       "金融机构应当识别、评估相关风险并制定相应的制度，及时获取本法第四十条第一款规定的名单，对客户及其交易对象进行核查，采取相应措施，并向反洗钱行政主管部门报告。"
     methods := [.literal, .systematic]
     conclusion := "金融机构应当识别、评估相关风险并制定相应的制度，及时获取本法第四十条第一款规定的名单，对客户及其交易对象进行核查，采取相应措施，并向反洗钱行政主管部门报告"
     scopeNote := "「应当」为羁束义务，识别评估风险并制定制度、及时获取名单、核查客户及其交易对象、采取相应措施、向主管部门报告五项并列合取、由 negated 主导，以金融机构为必要条失败关闭门控；「本法第四十条第一款规定的名单」为条文转致由外部核定，不臆造名单内容或核查程序；「及时」「相应措施」为开放概念由外部核定，不硬编码天数，术语相对性限定本条。"
     externalFacts := ["识别、评估相关风险并制定相应的制度", "及时获取本法第四十条第一款规定的名单", "对客户及其交易对象进行核查", "采取相应措施", "并向反洗钱行政主管部门报告"] },
   fun financialInstitution identifiesAssessesRisksAndFormulatesSystems timelyObtainsListUnderArticle40Paragraph1 checksCustomersAndCounterparties adoptsCorrespondingMeasures reportsToAmlAdministrativeAuthority => if financialInstitution = .established then ((identifiesAssessesRisksAndFormulatesSystems).and (timelyObtainsListUnderArticle40Paragraph1)).and (((checksCustomersAndCounterparties).and (adoptsCorrespondingMeasures)).and (reportsToAmlAdministrativeAuthority)) else .undetermined⟩

/-- 特定非金融机构在从事规定的特定业务时，参照本章关于金融机构履行反洗钱义务的相关规定，根据行业特点、经营规模、洗钱风险状况履行反洗钱义务 -/
@[legal_model] def art42DesignatedNonFinancialInstitutionDutiesByReference : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 42) "1"
       "特定非金融机构在从事规定的特定业务时，参照本章关于金融机构履行反洗钱义务的相关规定，根据行业特点、经营规模、洗钱风险状况履行反洗钱义务。"
     methods := [.literal, .systematic]
     conclusion := "特定非金融机构在从事规定的特定业务时，参照本章关于金融机构履行反洗钱义务的相关规定，根据行业特点、经营规模、洗钱风险状况履行反洗钱义务"
     scopeNote := "「在从事规定的特定业务时」为必要条失败关闭门控；「参照本章关于金融机构履行反洗钱义务的相关规定」为转致条款由外部核定，不臆造具体义务清单；「根据行业特点、经营规模、洗钱风险状况」为开放概念由外部核定，不把参照编码为与金融机构完全同等的义务、不编码罚则，术语相对性限定本条。"
     externalFacts := ["特定非金融机构在从事规定的特定业务时", "参照本章关于金融机构履行反洗钱义务的相关规定", "根据行业特点、经营规模、洗钱风险状况履行反洗钱义务"] },
   fun designatedNonFinancialInstitutionEngagesInSpecifiedBusiness refersToRelevantProvisionsOfThisChapterOnFinancialInstitutionDuties performsAmlDutiesAccordingToIndustryFeaturesScaleAndRiskStatus => if designatedNonFinancialInstitutionEngagesInSpecifiedBusiness = .established then (refersToRelevantProvisionsOfThisChapterOnFinancialInstitutionDuties).and (performsAmlDutiesAccordingToIndustryFeaturesScaleAndRiskStatus) else .undetermined⟩

theorem art27_internal_control_system_duties_states :
    art27InternalControlSystemDuties.expected .established .established .established .established = .established ∧
    art27InternalControlSystemDuties.expected .established .established .established .negated = .negated ∧
    art27InternalControlSystemDuties.expected .established .established .established .undetermined = .undetermined := by decide

theorem art27_internal_control_system_duties_established_iff (establishesAmlInternalControlSystem : FactStatus) (designatesSpecialOrInternalLeadUnit : FactStatus) (staffsAccordingToScaleAndRisk : FactStatus) (conductsAmlTrainingAndPublicityAsRequired : FactStatus) :
    art27InternalControlSystemDuties.expected establishesAmlInternalControlSystem designatesSpecialOrInternalLeadUnit staffsAccordingToScaleAndRisk conductsAmlTrainingAndPublicityAsRequired = .established ↔ (establishesAmlInternalControlSystem = .established ∧ (designatesSpecialOrInternalLeadUnit = .established ∧ (staffsAccordingToScaleAndRisk = .established ∧ conductsAmlTrainingAndPublicityAsRequired = .established))) := by
  cases establishesAmlInternalControlSystem <;> cases designatesSpecialOrInternalLeadUnit <;> cases staffsAccordingToScaleAndRisk <;> cases conductsAmlTrainingAndPublicityAsRequired <;> decide

theorem art27_internal_control_system_duties_provision_article : art27InternalControlSystemDuties.provision.article = .ordinary 27 := by decide

theorem art27_risk_assessment_and_info_system_duty_states :
    art27RiskAssessmentAndInfoSystemDuty.expected .established .established .established = .established ∧
    art27RiskAssessmentAndInfoSystemDuty.expected .established .established .negated = .negated ∧
    art27RiskAssessmentAndInfoSystemDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art27_risk_assessment_and_info_system_duty_established_iff (periodicallyAssessesMoneyLaunderingRisk : FactStatus) (formulatesRiskManagementSystemsAndProcesses : FactStatus) (establishesRelevantInfoSystemAsNeeded : FactStatus) :
    art27RiskAssessmentAndInfoSystemDuty.expected periodicallyAssessesMoneyLaunderingRisk formulatesRiskManagementSystemsAndProcesses establishesRelevantInfoSystemAsNeeded = .established ↔ ((periodicallyAssessesMoneyLaunderingRisk = .established ∧ formulatesRiskManagementSystemsAndProcesses = .established) ∧ establishesRelevantInfoSystemAsNeeded = .established) := by
  cases periodicallyAssessesMoneyLaunderingRisk <;> cases formulatesRiskManagementSystemsAndProcesses <;> cases establishesRelevantInfoSystemAsNeeded <;> decide

theorem art27_risk_assessment_and_info_system_duty_negated_iff (periodicallyAssessesMoneyLaunderingRisk : FactStatus) (formulatesRiskManagementSystemsAndProcesses : FactStatus) (establishesRelevantInfoSystemAsNeeded : FactStatus) :
    art27RiskAssessmentAndInfoSystemDuty.expected periodicallyAssessesMoneyLaunderingRisk formulatesRiskManagementSystemsAndProcesses establishesRelevantInfoSystemAsNeeded = .negated ↔ ((periodicallyAssessesMoneyLaunderingRisk = .negated ∨ formulatesRiskManagementSystemsAndProcesses = .negated) ∨ establishesRelevantInfoSystemAsNeeded = .negated) := by
  cases periodicallyAssessesMoneyLaunderingRisk <;> cases formulatesRiskManagementSystemsAndProcesses <;> cases establishesRelevantInfoSystemAsNeeded <;> decide

theorem art27_risk_assessment_and_info_system_duty_provision_article : art27RiskAssessmentAndInfoSystemDuty.provision.article = .ordinary 27 := by decide

theorem art27_audit_supervision_of_effective_implementation_states :
    art27AuditSupervisionOfEffectiveImplementation.expected .established .established .established = .established ∧
    art27AuditSupervisionOfEffectiveImplementation.expected .established .established .negated = .negated ∧
    art27AuditSupervisionOfEffectiveImplementation.expected .established .established .undetermined = .undetermined := by decide

theorem art27_audit_supervision_of_effective_implementation_established_iff (internalAuditConducted : FactStatus) (socialAuditOrOtherMeansConducted : FactStatus) (supervisesEffectiveImplementationOfInternalControl : FactStatus) :
    art27AuditSupervisionOfEffectiveImplementation.expected internalAuditConducted socialAuditOrOtherMeansConducted supervisesEffectiveImplementationOfInternalControl = .established ↔ ((internalAuditConducted = .established ∨ socialAuditOrOtherMeansConducted = .established) ∧ supervisesEffectiveImplementationOfInternalControl = .established) := by
  cases internalAuditConducted <;> cases socialAuditOrOtherMeansConducted <;> cases supervisesEffectiveImplementationOfInternalControl <;> decide

theorem art27_audit_supervision_of_effective_implementation_negated_iff (internalAuditConducted : FactStatus) (socialAuditOrOtherMeansConducted : FactStatus) (supervisesEffectiveImplementationOfInternalControl : FactStatus) :
    art27AuditSupervisionOfEffectiveImplementation.expected internalAuditConducted socialAuditOrOtherMeansConducted supervisesEffectiveImplementationOfInternalControl = .negated ↔ ((internalAuditConducted = .established ∨ socialAuditOrOtherMeansConducted = .established) ∧ supervisesEffectiveImplementationOfInternalControl = .negated) := by
  cases internalAuditConducted <;> cases socialAuditOrOtherMeansConducted <;> cases supervisesEffectiveImplementationOfInternalControl <;> decide

theorem art27_audit_supervision_of_effective_implementation_gate_undetermined_witness :
    art27AuditSupervisionOfEffectiveImplementation.expected .undetermined .established .established = .established ∧
    art27AuditSupervisionOfEffectiveImplementation.expected .established .undetermined .established = .established ∧
    art27AuditSupervisionOfEffectiveImplementation.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art27_audit_supervision_of_effective_implementation_provision_article : art27AuditSupervisionOfEffectiveImplementation.provision.article = .ordinary 27 := by decide

theorem art27_head_responsibility_for_implementation_states :
    art27HeadResponsibilityForImplementation.expected .established .established = .established ∧
    art27HeadResponsibilityForImplementation.expected .established .negated = .negated ∧
    art27HeadResponsibilityForImplementation.expected .established .undetermined = .undetermined := by decide

theorem art27_head_responsibility_for_implementation_established_iff (headOfFinancialInstitution : FactStatus) (responsibleForEffectiveImplementationOfAmlInternalControl : FactStatus) :
    art27HeadResponsibilityForImplementation.expected headOfFinancialInstitution responsibleForEffectiveImplementationOfAmlInternalControl = .established ↔ (headOfFinancialInstitution = .established ∧ responsibleForEffectiveImplementationOfAmlInternalControl = .established) := by
  cases headOfFinancialInstitution <;> cases responsibleForEffectiveImplementationOfAmlInternalControl <;> decide

theorem art27_head_responsibility_for_implementation_negated_iff (headOfFinancialInstitution : FactStatus) (responsibleForEffectiveImplementationOfAmlInternalControl : FactStatus) :
    art27HeadResponsibilityForImplementation.expected headOfFinancialInstitution responsibleForEffectiveImplementationOfAmlInternalControl = .negated ↔ (headOfFinancialInstitution = .established ∧ responsibleForEffectiveImplementationOfAmlInternalControl = .negated) := by
  cases headOfFinancialInstitution <;> cases responsibleForEffectiveImplementationOfAmlInternalControl <;> decide

theorem art27_head_responsibility_for_implementation_gate_undetermined_witness :
    art27HeadResponsibilityForImplementation.expected .undetermined .established = .undetermined := by decide

theorem art27_head_responsibility_for_implementation_provision_article : art27HeadResponsibilityForImplementation.provision.article = .ordinary 27 := by decide

theorem art28_establish_customer_due_diligence_system_duty_states :
    art28EstablishCustomerDueDiligenceSystemDuty.expected .established .established = .established ∧
    art28EstablishCustomerDueDiligenceSystemDuty.expected .established .negated = .negated ∧
    art28EstablishCustomerDueDiligenceSystemDuty.expected .established .undetermined = .undetermined := by decide

theorem art28_establish_customer_due_diligence_system_duty_established_iff (financialInstitution : FactStatus) (establishesCustomerDueDiligenceSystemAsPrescribed : FactStatus) :
    art28EstablishCustomerDueDiligenceSystemDuty.expected financialInstitution establishesCustomerDueDiligenceSystemAsPrescribed = .established ↔ (financialInstitution = .established ∧ establishesCustomerDueDiligenceSystemAsPrescribed = .established) := by
  cases financialInstitution <;> cases establishesCustomerDueDiligenceSystemAsPrescribed <;> decide

theorem art28_establish_customer_due_diligence_system_duty_negated_iff (financialInstitution : FactStatus) (establishesCustomerDueDiligenceSystemAsPrescribed : FactStatus) :
    art28EstablishCustomerDueDiligenceSystemDuty.expected financialInstitution establishesCustomerDueDiligenceSystemAsPrescribed = .negated ↔ (financialInstitution = .established ∧ establishesCustomerDueDiligenceSystemAsPrescribed = .negated) := by
  cases financialInstitution <;> cases establishesCustomerDueDiligenceSystemAsPrescribed <;> decide

theorem art28_establish_customer_due_diligence_system_duty_gate_undetermined_witness :
    art28EstablishCustomerDueDiligenceSystemDuty.expected .undetermined .established = .undetermined := by decide

theorem art28_establish_customer_due_diligence_system_duty_provision_article : art28EstablishCustomerDueDiligenceSystemDuty.provision.article = .ordinary 28 := by decide

theorem art28_prohibition_on_unidentified_anonymous_and_impersonated_customers_states :
    art28ProhibitionOnUnidentifiedAnonymousAndImpersonatedCustomers.expected .established .established .established .established = .established ∧
    art28ProhibitionOnUnidentifiedAnonymousAndImpersonatedCustomers.expected .established .established .established .negated = .negated ∧
    art28ProhibitionOnUnidentifiedAnonymousAndImpersonatedCustomers.expected .established .established .established .undetermined = .undetermined := by decide

theorem art28_prohibition_on_unidentified_anonymous_and_impersonated_customers_established_iff (serviceOrTransactionForUnidentifiedCustomer : FactStatus) (opensAnonymousOrFictitiousNameAccount : FactStatus) (opensAccountForIdentityUsurper : FactStatus) (prohibitionOnThreeListedBehavioursEstablished : FactStatus) :
    art28ProhibitionOnUnidentifiedAnonymousAndImpersonatedCustomers.expected serviceOrTransactionForUnidentifiedCustomer opensAnonymousOrFictitiousNameAccount opensAccountForIdentityUsurper prohibitionOnThreeListedBehavioursEstablished = .established ↔ (((serviceOrTransactionForUnidentifiedCustomer = .established ∨ opensAnonymousOrFictitiousNameAccount = .established) ∨ opensAccountForIdentityUsurper = .established) ∧ prohibitionOnThreeListedBehavioursEstablished = .established) := by
  cases serviceOrTransactionForUnidentifiedCustomer <;> cases opensAnonymousOrFictitiousNameAccount <;> cases opensAccountForIdentityUsurper <;> cases prohibitionOnThreeListedBehavioursEstablished <;> decide

theorem art28_prohibition_on_unidentified_anonymous_and_impersonated_customers_gate_undetermined_witness :
    art28ProhibitionOnUnidentifiedAnonymousAndImpersonatedCustomers.expected .established .established .undetermined .established = .established ∧
    art28ProhibitionOnUnidentifiedAnonymousAndImpersonatedCustomers.expected .established .undetermined .established .established = .established ∧
    art28ProhibitionOnUnidentifiedAnonymousAndImpersonatedCustomers.expected .undetermined .established .established .established = .established ∧
    art28ProhibitionOnUnidentifiedAnonymousAndImpersonatedCustomers.expected .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art28_prohibition_on_unidentified_anonymous_and_impersonated_customers_provision_article : art28ProhibitionOnUnidentifiedAnonymousAndImpersonatedCustomers.provision.article = .ordinary 28 := by decide

theorem art31_agency_relationship_and_agent_identity_verification_states :
    art31AgencyRelationshipAndAgentIdentityVerification.expected .established .established .established = .established ∧
    art31AgencyRelationshipAndAgentIdentityVerification.expected .established .established .negated = .negated ∧
    art31AgencyRelationshipAndAgentIdentityVerification.expected .established .established .undetermined = .undetermined := by decide

theorem art31_agency_relationship_and_agent_identity_verification_established_iff (customerRepresentedByAnotherPerson : FactStatus) (verifiesAgencyRelationshipAsPrescribed : FactStatus) (identifiesAndVerifiesAgentIdentity : FactStatus) :
    art31AgencyRelationshipAndAgentIdentityVerification.expected customerRepresentedByAnotherPerson verifiesAgencyRelationshipAsPrescribed identifiesAndVerifiesAgentIdentity = .established ↔ (customerRepresentedByAnotherPerson = .established ∧ (verifiesAgencyRelationshipAsPrescribed = .established ∧ identifiesAndVerifiesAgentIdentity = .established)) := by
  cases customerRepresentedByAnotherPerson <;> cases verifiesAgencyRelationshipAsPrescribed <;> cases identifiesAndVerifiesAgentIdentity <;> decide

theorem art31_agency_relationship_and_agent_identity_verification_negated_iff (customerRepresentedByAnotherPerson : FactStatus) (verifiesAgencyRelationshipAsPrescribed : FactStatus) (identifiesAndVerifiesAgentIdentity : FactStatus) :
    art31AgencyRelationshipAndAgentIdentityVerification.expected customerRepresentedByAnotherPerson verifiesAgencyRelationshipAsPrescribed identifiesAndVerifiesAgentIdentity = .negated ↔ (customerRepresentedByAnotherPerson = .established ∧ (verifiesAgencyRelationshipAsPrescribed = .negated ∨ identifiesAndVerifiesAgentIdentity = .negated)) := by
  cases customerRepresentedByAnotherPerson <;> cases verifiesAgencyRelationshipAsPrescribed <;> cases identifiesAndVerifiesAgentIdentity <;> decide

theorem art31_agency_relationship_and_agent_identity_verification_gate_undetermined_witness :
    art31AgencyRelationshipAndAgentIdentityVerification.expected .undetermined .established .established = .undetermined := by decide

theorem art31_agency_relationship_and_agent_identity_verification_provision_article : art31AgencyRelationshipAndAgentIdentityVerification.provision.article = .ordinary 31 := by decide

theorem art31_beneficiary_identity_verification_in_insurance_trust_contracts_states :
    art31BeneficiaryIdentityVerificationInInsuranceTrustContracts.expected .established .established .established = .established ∧
    art31BeneficiaryIdentityVerificationInInsuranceTrustContracts.expected .established .established .negated = .negated ∧
    art31BeneficiaryIdentityVerificationInInsuranceTrustContracts.expected .established .established .undetermined = .undetermined := by decide

theorem art31_beneficiary_identity_verification_in_insurance_trust_contracts_established_iff (concludesLifeInsuranceTrustEtcContract : FactStatus) (beneficiaryIsNotCustomerItself : FactStatus) (identifiesAndVerifiesBeneficiaryIdentity : FactStatus) :
    art31BeneficiaryIdentityVerificationInInsuranceTrustContracts.expected concludesLifeInsuranceTrustEtcContract beneficiaryIsNotCustomerItself identifiesAndVerifiesBeneficiaryIdentity = .established ↔ ((concludesLifeInsuranceTrustEtcContract = .established ∧ beneficiaryIsNotCustomerItself = .established) ∧ identifiesAndVerifiesBeneficiaryIdentity = .established) := by
  cases concludesLifeInsuranceTrustEtcContract <;> cases beneficiaryIsNotCustomerItself <;> cases identifiesAndVerifiesBeneficiaryIdentity <;> decide

theorem art31_beneficiary_identity_verification_in_insurance_trust_contracts_negated_iff (concludesLifeInsuranceTrustEtcContract : FactStatus) (beneficiaryIsNotCustomerItself : FactStatus) (identifiesAndVerifiesBeneficiaryIdentity : FactStatus) :
    art31BeneficiaryIdentityVerificationInInsuranceTrustContracts.expected concludesLifeInsuranceTrustEtcContract beneficiaryIsNotCustomerItself identifiesAndVerifiesBeneficiaryIdentity = .negated ↔ ((concludesLifeInsuranceTrustEtcContract = .established ∧ beneficiaryIsNotCustomerItself = .established) ∧ identifiesAndVerifiesBeneficiaryIdentity = .negated) := by
  cases concludesLifeInsuranceTrustEtcContract <;> cases beneficiaryIsNotCustomerItself <;> cases identifiesAndVerifiesBeneficiaryIdentity <;> decide

theorem art31_beneficiary_identity_verification_in_insurance_trust_contracts_gate_undetermined_witness :
    art31BeneficiaryIdentityVerificationInInsuranceTrustContracts.expected .established .undetermined .established = .undetermined ∧
    art31BeneficiaryIdentityVerificationInInsuranceTrustContracts.expected .undetermined .established .established = .undetermined ∧
    art31BeneficiaryIdentityVerificationInInsuranceTrustContracts.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art31_beneficiary_identity_verification_in_insurance_trust_contracts_provision_article : art31BeneficiaryIdentityVerificationInInsuranceTrustContracts.provision.article = .ordinary 31 := by decide

theorem art33_may_verify_customer_identity_through_departments_states :
    art33MayVerifyCustomerIdentityThroughDepartments.expected .established .established = .established ∧
    art33MayVerifyCustomerIdentityThroughDepartments.expected .established .negated = .negated ∧
    art33MayVerifyCustomerIdentityThroughDepartments.expected .established .undetermined = .undetermined := by decide

theorem art33_may_verify_customer_identity_through_departments_established_iff (conductingCustomerDueDiligence : FactStatus) (mayVerifyCustomerIdentityInfoThroughListedDepartments : FactStatus) :
    art33MayVerifyCustomerIdentityThroughDepartments.expected conductingCustomerDueDiligence mayVerifyCustomerIdentityInfoThroughListedDepartments = .established ↔ (conductingCustomerDueDiligence = .established ∧ mayVerifyCustomerIdentityInfoThroughListedDepartments = .established) := by
  cases conductingCustomerDueDiligence <;> cases mayVerifyCustomerIdentityInfoThroughListedDepartments <;> decide

theorem art33_may_verify_customer_identity_through_departments_negated_iff (conductingCustomerDueDiligence : FactStatus) (mayVerifyCustomerIdentityInfoThroughListedDepartments : FactStatus) :
    art33MayVerifyCustomerIdentityThroughDepartments.expected conductingCustomerDueDiligence mayVerifyCustomerIdentityInfoThroughListedDepartments = .negated ↔ (conductingCustomerDueDiligence = .established ∧ mayVerifyCustomerIdentityInfoThroughListedDepartments = .negated) := by
  cases conductingCustomerDueDiligence <;> cases mayVerifyCustomerIdentityInfoThroughListedDepartments <;> decide

theorem art33_may_verify_customer_identity_through_departments_gate_undetermined_witness :
    art33MayVerifyCustomerIdentityThroughDepartments.expected .undetermined .established = .undetermined := by decide

theorem art33_may_verify_customer_identity_through_departments_provision_article : art33MayVerifyCustomerIdentityThroughDepartments.provision.article = .ordinary 33 := by decide

theorem art33_relevant_departments_lawful_support_duty_states :
    art33RelevantDepartmentsLawfulSupportDuty.expected .established .established = .established ∧
    art33RelevantDepartmentsLawfulSupportDuty.expected .established .negated = .negated ∧
    art33RelevantDepartmentsLawfulSupportDuty.expected .established .undetermined = .undetermined := by decide

theorem art33_relevant_departments_lawful_support_duty_established_iff (relevantDepartments : FactStatus) (lawfullySupportsIdentityVerification : FactStatus) :
    art33RelevantDepartmentsLawfulSupportDuty.expected relevantDepartments lawfullySupportsIdentityVerification = .established ↔ (relevantDepartments = .established ∧ lawfullySupportsIdentityVerification = .established) := by
  cases relevantDepartments <;> cases lawfullySupportsIdentityVerification <;> decide

theorem art33_relevant_departments_lawful_support_duty_negated_iff (relevantDepartments : FactStatus) (lawfullySupportsIdentityVerification : FactStatus) :
    art33RelevantDepartmentsLawfulSupportDuty.expected relevantDepartments lawfullySupportsIdentityVerification = .negated ↔ (relevantDepartments = .established ∧ lawfullySupportsIdentityVerification = .negated) := by
  cases relevantDepartments <;> cases lawfullySupportsIdentityVerification <;> decide

theorem art33_relevant_departments_lawful_support_duty_gate_undetermined_witness :
    art33RelevantDepartmentsLawfulSupportDuty.expected .undetermined .established = .undetermined := by decide

theorem art33_relevant_departments_lawful_support_duty_provision_article : art33RelevantDepartmentsLawfulSupportDuty.provision.article = .ordinary 33 := by decide

theorem art33_authority_coordination_for_due_diligence_facilitation_states :
    art33AuthorityCoordinationForDueDiligenceFacilitation.expected .established .established = .established ∧
    art33AuthorityCoordinationForDueDiligenceFacilitation.expected .established .negated = .negated ∧
    art33AuthorityCoordinationForDueDiligenceFacilitation.expected .established .undetermined = .undetermined := by decide

theorem art33_authority_coordination_for_due_diligence_facilitation_established_iff (stateCouncilAmlAdministrativeAuthority : FactStatus) (coordinatesAndPromotesNecessaryFacilitationForDueDiligence : FactStatus) :
    art33AuthorityCoordinationForDueDiligenceFacilitation.expected stateCouncilAmlAdministrativeAuthority coordinatesAndPromotesNecessaryFacilitationForDueDiligence = .established ↔ (stateCouncilAmlAdministrativeAuthority = .established ∧ coordinatesAndPromotesNecessaryFacilitationForDueDiligence = .established) := by
  cases stateCouncilAmlAdministrativeAuthority <;> cases coordinatesAndPromotesNecessaryFacilitationForDueDiligence <;> decide

theorem art33_authority_coordination_for_due_diligence_facilitation_negated_iff (stateCouncilAmlAdministrativeAuthority : FactStatus) (coordinatesAndPromotesNecessaryFacilitationForDueDiligence : FactStatus) :
    art33AuthorityCoordinationForDueDiligenceFacilitation.expected stateCouncilAmlAdministrativeAuthority coordinatesAndPromotesNecessaryFacilitationForDueDiligence = .negated ↔ (stateCouncilAmlAdministrativeAuthority = .established ∧ coordinatesAndPromotesNecessaryFacilitationForDueDiligence = .negated) := by
  cases stateCouncilAmlAdministrativeAuthority <;> cases coordinatesAndPromotesNecessaryFacilitationForDueDiligence <;> decide

theorem art33_authority_coordination_for_due_diligence_facilitation_gate_undetermined_witness :
    art33AuthorityCoordinationForDueDiligenceFacilitation.expected .undetermined .established = .undetermined := by decide

theorem art33_authority_coordination_for_due_diligence_facilitation_provision_article : art33AuthorityCoordinationForDueDiligenceFacilitation.provision.article = .ordinary 33 := by decide

theorem art35_large_transaction_reporting_duty_states :
    (art35LargeTransactionReportingDuty.expected .established .established .established .established .established).1 = .established ∧ (art35LargeTransactionReportingDuty.expected .established .established .established .established .established).2 = .established ∧
    (art35LargeTransactionReportingDuty.expected .established .negated .established .established .established).1 = .negated ∧ (art35LargeTransactionReportingDuty.expected .established .negated .established .established .established).2 = .established ∧
    (art35LargeTransactionReportingDuty.expected .established .undetermined .established .established .established).1 = .undetermined ∧ (art35LargeTransactionReportingDuty.expected .established .undetermined .established .established .established).2 = .established ∧
    (art35LargeTransactionReportingDuty.expected .established .established .established .established .undetermined).1 = .established ∧ (art35LargeTransactionReportingDuty.expected .established .established .established .established .undetermined).2 = .undetermined := by decide

theorem art35_large_transaction_reporting_duty_components_distinct :
    (art35LargeTransactionReportingDuty.expected .established .established .established .established .negated).1 = .established ∧ (art35LargeTransactionReportingDuty.expected .established .established .established .established .negated).2 = .negated := by decide

theorem art35_large_transaction_reporting_duty_gate_undetermined_witness :
    (art35LargeTransactionReportingDuty.expected .undetermined .established .established .established .established).1 = .undetermined ∧ (art35LargeTransactionReportingDuty.expected .undetermined .established .established .established .established).2 = .established ∧
    (art35LargeTransactionReportingDuty.expected .established .established .established .undetermined .established).1 = .established ∧ (art35LargeTransactionReportingDuty.expected .established .established .established .undetermined .established).2 = .established ∧
    (art35LargeTransactionReportingDuty.expected .established .established .undetermined .established .established).1 = .established ∧ (art35LargeTransactionReportingDuty.expected .established .established .undetermined .established .established).2 = .established ∧
    (art35LargeTransactionReportingDuty.expected .established .established .undetermined .undetermined .established).1 = .established ∧ (art35LargeTransactionReportingDuty.expected .established .established .undetermined .undetermined .established).2 = .undetermined := by decide

theorem art35_large_transaction_reporting_duty_provision_article : art35LargeTransactionReportingDuty.provision.article = .ordinary 35 := by decide

theorem art35_suspicious_transaction_reporting_duty_states :
    art35SuspiciousTransactionReportingDuty.expected .established .established .established .established = .established ∧
    art35SuspiciousTransactionReportingDuty.expected .established .established .established .negated = .negated ∧
    art35SuspiciousTransactionReportingDuty.expected .established .established .established .undetermined = .undetermined := by decide

theorem art35_suspicious_transaction_reporting_duty_established_iff (executesSuspiciousTransactionReportingSystem : FactStatus) (formulatesAndOptimisesMonitoringStandards : FactStatus) (effectivelyIdentifiesAndAnalysesSuspiciousTransactions : FactStatus) (timelySubmitsSuspiciousTransactionReport : FactStatus) :
    art35SuspiciousTransactionReportingDuty.expected executesSuspiciousTransactionReportingSystem formulatesAndOptimisesMonitoringStandards effectivelyIdentifiesAndAnalysesSuspiciousTransactions timelySubmitsSuspiciousTransactionReport = .established ↔ ((executesSuspiciousTransactionReportingSystem = .established ∧ formulatesAndOptimisesMonitoringStandards = .established) ∧ (effectivelyIdentifiesAndAnalysesSuspiciousTransactions = .established ∧ timelySubmitsSuspiciousTransactionReport = .established)) := by
  cases executesSuspiciousTransactionReportingSystem <;> cases formulatesAndOptimisesMonitoringStandards <;> cases effectivelyIdentifiesAndAnalysesSuspiciousTransactions <;> cases timelySubmitsSuspiciousTransactionReport <;> decide

theorem art35_suspicious_transaction_reporting_duty_provision_article : art35SuspiciousTransactionReportingDuty.provision.article = .ordinary 35 := by decide

theorem art35_confidentiality_of_suspicious_report_submission_states :
    art35ConfidentialityOfSuspiciousReportSubmission.expected .established .established = .established ∧
    art35ConfidentialityOfSuspiciousReportSubmission.expected .established .negated = .negated ∧
    art35ConfidentialityOfSuspiciousReportSubmission.expected .established .undetermined = .undetermined := by decide

theorem art35_confidentiality_of_suspicious_report_submission_established_iff (circumstancesOfSubmittingSuspiciousTransactionReport : FactStatus) (keptConfidential : FactStatus) :
    art35ConfidentialityOfSuspiciousReportSubmission.expected circumstancesOfSubmittingSuspiciousTransactionReport keptConfidential = .established ↔ (circumstancesOfSubmittingSuspiciousTransactionReport = .established ∧ keptConfidential = .established) := by
  cases circumstancesOfSubmittingSuspiciousTransactionReport <;> cases keptConfidential <;> decide

theorem art35_confidentiality_of_suspicious_report_submission_negated_iff (circumstancesOfSubmittingSuspiciousTransactionReport : FactStatus) (keptConfidential : FactStatus) :
    art35ConfidentialityOfSuspiciousReportSubmission.expected circumstancesOfSubmittingSuspiciousTransactionReport keptConfidential = .negated ↔ (circumstancesOfSubmittingSuspiciousTransactionReport = .established ∧ keptConfidential = .negated) := by
  cases circumstancesOfSubmittingSuspiciousTransactionReport <;> cases keptConfidential <;> decide

theorem art35_confidentiality_of_suspicious_report_submission_gate_undetermined_witness :
    art35ConfidentialityOfSuspiciousReportSubmission.expected .undetermined .established = .undetermined := by decide

theorem art35_confidentiality_of_suspicious_report_submission_provision_article : art35ConfidentialityOfSuspiciousReportSubmission.provision.article = .ordinary 35 := by decide

theorem art36_new_technology_risk_assessment_and_measures_states :
    art36NewTechnologyRiskAssessmentAndMeasures.expected .established .established .established .established = .established ∧
    art36NewTechnologyRiskAssessmentAndMeasures.expected .established .established .established .negated = .negated ∧
    art36NewTechnologyRiskAssessmentAndMeasures.expected .established .established .established .undetermined = .undetermined := by decide

theorem art36_new_technology_risk_assessment_and_measures_established_iff (underGuidanceOfAmlAdministrativeAuthority : FactStatus) (assessesRiskFromNewTechProductsBusinessEtc : FactStatus) (adoptsCorrespondingMeasuresAccordingToCircumstances : FactStatus) (reducesMoneyLaunderingRisk : FactStatus) :
    art36NewTechnologyRiskAssessmentAndMeasures.expected underGuidanceOfAmlAdministrativeAuthority assessesRiskFromNewTechProductsBusinessEtc adoptsCorrespondingMeasuresAccordingToCircumstances reducesMoneyLaunderingRisk = .established ↔ ((underGuidanceOfAmlAdministrativeAuthority = .established ∧ assessesRiskFromNewTechProductsBusinessEtc = .established) ∧ (adoptsCorrespondingMeasuresAccordingToCircumstances = .established ∧ reducesMoneyLaunderingRisk = .established)) := by
  cases underGuidanceOfAmlAdministrativeAuthority <;> cases assessesRiskFromNewTechProductsBusinessEtc <;> cases adoptsCorrespondingMeasuresAccordingToCircumstances <;> cases reducesMoneyLaunderingRisk <;> decide

theorem art36_new_technology_risk_assessment_and_measures_gate_undetermined_witness :
    art36NewTechnologyRiskAssessmentAndMeasures.expected .established .undetermined .established .established = .undetermined ∧
    art36NewTechnologyRiskAssessmentAndMeasures.expected .undetermined .established .established .established = .undetermined ∧
    art36NewTechnologyRiskAssessmentAndMeasures.expected .undetermined .undetermined .established .established = .undetermined := by decide

theorem art36_new_technology_risk_assessment_and_measures_provision_article : art36NewTechnologyRiskAssessmentAndMeasures.provision.article = .ordinary 36 := by decide

theorem art37_group_level_aml_arrangement_duty_states :
    art37GroupLevelAmlArrangementDuty.expected .established .established .established = .established ∧
    art37GroupLevelAmlArrangementDuty.expected .established .established .negated = .negated ∧
    art37GroupLevelAmlArrangementDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art37_group_level_aml_arrangement_duty_established_iff (financialInstitutionWithDomesticOrOverseasBranchesOrControllingOthers : FactStatus) (financialHoldingCompany : FactStatus) (coordinatesAmlWorkAtHeadOfficeOrGroupLevel : FactStatus) :
    art37GroupLevelAmlArrangementDuty.expected financialInstitutionWithDomesticOrOverseasBranchesOrControllingOthers financialHoldingCompany coordinatesAmlWorkAtHeadOfficeOrGroupLevel = .established ↔ ((financialInstitutionWithDomesticOrOverseasBranchesOrControllingOthers = .established ∨ financialHoldingCompany = .established) ∧ coordinatesAmlWorkAtHeadOfficeOrGroupLevel = .established) := by
  cases financialInstitutionWithDomesticOrOverseasBranchesOrControllingOthers <;> cases financialHoldingCompany <;> cases coordinatesAmlWorkAtHeadOfficeOrGroupLevel <;> decide

theorem art37_group_level_aml_arrangement_duty_negated_iff (financialInstitutionWithDomesticOrOverseasBranchesOrControllingOthers : FactStatus) (financialHoldingCompany : FactStatus) (coordinatesAmlWorkAtHeadOfficeOrGroupLevel : FactStatus) :
    art37GroupLevelAmlArrangementDuty.expected financialInstitutionWithDomesticOrOverseasBranchesOrControllingOthers financialHoldingCompany coordinatesAmlWorkAtHeadOfficeOrGroupLevel = .negated ↔ ((financialInstitutionWithDomesticOrOverseasBranchesOrControllingOthers = .established ∨ financialHoldingCompany = .established) ∧ coordinatesAmlWorkAtHeadOfficeOrGroupLevel = .negated) := by
  cases financialInstitutionWithDomesticOrOverseasBranchesOrControllingOthers <;> cases financialHoldingCompany <;> cases coordinatesAmlWorkAtHeadOfficeOrGroupLevel <;> decide

theorem art37_group_level_aml_arrangement_duty_gate_undetermined_witness :
    art37GroupLevelAmlArrangementDuty.expected .established .undetermined .established = .established ∧
    art37GroupLevelAmlArrangementDuty.expected .undetermined .established .established = .established ∧
    art37GroupLevelAmlArrangementDuty.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art37_group_level_aml_arrangement_duty_provision_article : art37GroupLevelAmlArrangementDuty.provision.article = .ordinary 37 := by decide

theorem art37_information_sharing_mechanism_duty_states :
    art37InformationSharingMechanismDuty.expected .established .established = .established ∧
    art37InformationSharingMechanismDuty.expected .established .negated = .negated ∧
    art37InformationSharingMechanismDuty.expected .established .undetermined = .undetermined := by decide

theorem art37_information_sharing_mechanism_duty_established_iff (sharesNecessaryAmlInformationWithinCompanyOrAmongGroupMembers : FactStatus) (specifiesInformationSharingMechanismAndProcedures : FactStatus) :
    art37InformationSharingMechanismDuty.expected sharesNecessaryAmlInformationWithinCompanyOrAmongGroupMembers specifiesInformationSharingMechanismAndProcedures = .established ↔ (sharesNecessaryAmlInformationWithinCompanyOrAmongGroupMembers = .established ∧ specifiesInformationSharingMechanismAndProcedures = .established) := by
  cases sharesNecessaryAmlInformationWithinCompanyOrAmongGroupMembers <;> cases specifiesInformationSharingMechanismAndProcedures <;> decide

theorem art37_information_sharing_mechanism_duty_negated_iff (sharesNecessaryAmlInformationWithinCompanyOrAmongGroupMembers : FactStatus) (specifiesInformationSharingMechanismAndProcedures : FactStatus) :
    art37InformationSharingMechanismDuty.expected sharesNecessaryAmlInformationWithinCompanyOrAmongGroupMembers specifiesInformationSharingMechanismAndProcedures = .negated ↔ (sharesNecessaryAmlInformationWithinCompanyOrAmongGroupMembers = .established ∧ specifiesInformationSharingMechanismAndProcedures = .negated) := by
  cases sharesNecessaryAmlInformationWithinCompanyOrAmongGroupMembers <;> cases specifiesInformationSharingMechanismAndProcedures <;> decide

theorem art37_information_sharing_mechanism_duty_gate_undetermined_witness :
    art37InformationSharingMechanismDuty.expected .undetermined .established = .undetermined := by decide

theorem art37_information_sharing_mechanism_duty_provision_article : art37InformationSharingMechanismDuty.provision.article = .ordinary 37 := by decide

theorem art37_information_protection_and_use_limitation_states :
    art37InformationProtectionAndUseLimitation.expected .established .established .established = .established ∧
    art37InformationProtectionAndUseLimitation.expected .established .established .negated = .negated ∧
    art37InformationProtectionAndUseLimitation.expected .established .established .undetermined = .undetermined := by decide

theorem art37_information_protection_and_use_limitation_established_iff (sharesAmlInformation : FactStatus) (compliesWithInformationProtectionLaws : FactStatus) (ensuresInformationNotUsedBeyondAmlAndCtfPurposes : FactStatus) :
    art37InformationProtectionAndUseLimitation.expected sharesAmlInformation compliesWithInformationProtectionLaws ensuresInformationNotUsedBeyondAmlAndCtfPurposes = .established ↔ (sharesAmlInformation = .established ∧ (compliesWithInformationProtectionLaws = .established ∧ ensuresInformationNotUsedBeyondAmlAndCtfPurposes = .established)) := by
  cases sharesAmlInformation <;> cases compliesWithInformationProtectionLaws <;> cases ensuresInformationNotUsedBeyondAmlAndCtfPurposes <;> decide

theorem art37_information_protection_and_use_limitation_negated_iff (sharesAmlInformation : FactStatus) (compliesWithInformationProtectionLaws : FactStatus) (ensuresInformationNotUsedBeyondAmlAndCtfPurposes : FactStatus) :
    art37InformationProtectionAndUseLimitation.expected sharesAmlInformation compliesWithInformationProtectionLaws ensuresInformationNotUsedBeyondAmlAndCtfPurposes = .negated ↔ (sharesAmlInformation = .established ∧ (compliesWithInformationProtectionLaws = .negated ∨ ensuresInformationNotUsedBeyondAmlAndCtfPurposes = .negated)) := by
  cases sharesAmlInformation <;> cases compliesWithInformationProtectionLaws <;> cases ensuresInformationNotUsedBeyondAmlAndCtfPurposes <;> decide

theorem art37_information_protection_and_use_limitation_gate_undetermined_witness :
    art37InformationProtectionAndUseLimitation.expected .undetermined .established .established = .undetermined := by decide

theorem art37_information_protection_and_use_limitation_provision_article : art37InformationProtectionAndUseLimitation.provision.article = .ordinary 37 := by decide

theorem art38_cooperation_with_due_diligence_duty_states :
    art38CooperationWithDueDiligenceDuty.expected .established .established .established .established .established = .established ∧
    art38CooperationWithDueDiligenceDuty.expected .established .established .established .established .negated = .negated ∧
    art38CooperationWithDueDiligenceDuty.expected .established .established .established .established .undetermined = .undetermined := by decide

theorem art38_cooperation_with_due_diligence_duty_gate_undetermined_witness :
    art38CooperationWithDueDiligenceDuty.expected .undetermined .established .established .established .established = .undetermined := by decide

theorem art38_cooperation_with_due_diligence_duty_provision_article : art38CooperationWithDueDiligenceDuty.provision.article = .ordinary 38 := by decide

theorem art38_risk_management_measures_on_refusal_of_cooperation_states :
    art38RiskManagementMeasuresOnRefusalOfCooperation.expected .established .established .established .established = .established ∧
    art38RiskManagementMeasuresOnRefusalOfCooperation.expected .established .established .established .negated = .negated ∧
    art38RiskManagementMeasuresOnRefusalOfCooperation.expected .established .established .established .undetermined = .undetermined := by decide

theorem art38_risk_management_measures_on_refusal_of_cooperation_established_iff (unitOrIndividualRefusesReasonableDueDiligenceMeasures : FactStatus) (financialInstitutionFollowsPrescribedProcedures : FactStatus) (mayAdoptRiskManagementMeasuresSuchAsRestrictionRefusalTermination : FactStatus) (submitsSuspiciousTransactionReportAccordingToCircumstances : FactStatus) :
    art38RiskManagementMeasuresOnRefusalOfCooperation.expected unitOrIndividualRefusesReasonableDueDiligenceMeasures financialInstitutionFollowsPrescribedProcedures mayAdoptRiskManagementMeasuresSuchAsRestrictionRefusalTermination submitsSuspiciousTransactionReportAccordingToCircumstances = .established ↔ ((unitOrIndividualRefusesReasonableDueDiligenceMeasures = .established ∧ financialInstitutionFollowsPrescribedProcedures = .established) ∧ (mayAdoptRiskManagementMeasuresSuchAsRestrictionRefusalTermination = .established ∧ submitsSuspiciousTransactionReportAccordingToCircumstances = .established)) := by
  cases unitOrIndividualRefusesReasonableDueDiligenceMeasures <;> cases financialInstitutionFollowsPrescribedProcedures <;> cases mayAdoptRiskManagementMeasuresSuchAsRestrictionRefusalTermination <;> cases submitsSuspiciousTransactionReportAccordingToCircumstances <;> decide

theorem art38_risk_management_measures_on_refusal_of_cooperation_gate_undetermined_witness :
    art38RiskManagementMeasuresOnRefusalOfCooperation.expected .established .undetermined .established .established = .undetermined ∧
    art38RiskManagementMeasuresOnRefusalOfCooperation.expected .undetermined .established .established .established = .undetermined ∧
    art38RiskManagementMeasuresOnRefusalOfCooperation.expected .undetermined .undetermined .established .established = .undetermined := by decide

theorem art38_risk_management_measures_on_refusal_of_cooperation_provision_article : art38RiskManagementMeasuresOnRefusalOfCooperation.provision.article = .ordinary 38 := by decide

theorem art39_may_raise_objection_to_financial_institution_states :
    art39MayRaiseObjectionToFinancialInstitution.expected .established .established = .established ∧
    art39MayRaiseObjectionToFinancialInstitution.expected .established .negated = .negated ∧
    art39MayRaiseObjectionToFinancialInstitution.expected .established .undetermined = .undetermined := by decide

theorem art39_may_raise_objection_to_financial_institution_established_iff (unitOrIndividualObjectsToRiskManagementMeasures : FactStatus) (mayRaiseObjectionToFinancialInstitution : FactStatus) :
    art39MayRaiseObjectionToFinancialInstitution.expected unitOrIndividualObjectsToRiskManagementMeasures mayRaiseObjectionToFinancialInstitution = .established ↔ (unitOrIndividualObjectsToRiskManagementMeasures = .established ∧ mayRaiseObjectionToFinancialInstitution = .established) := by
  cases unitOrIndividualObjectsToRiskManagementMeasures <;> cases mayRaiseObjectionToFinancialInstitution <;> decide

theorem art39_may_raise_objection_to_financial_institution_negated_iff (unitOrIndividualObjectsToRiskManagementMeasures : FactStatus) (mayRaiseObjectionToFinancialInstitution : FactStatus) :
    art39MayRaiseObjectionToFinancialInstitution.expected unitOrIndividualObjectsToRiskManagementMeasures mayRaiseObjectionToFinancialInstitution = .negated ↔ (unitOrIndividualObjectsToRiskManagementMeasures = .established ∧ mayRaiseObjectionToFinancialInstitution = .negated) := by
  cases unitOrIndividualObjectsToRiskManagementMeasures <;> cases mayRaiseObjectionToFinancialInstitution <;> decide

theorem art39_may_raise_objection_to_financial_institution_gate_undetermined_witness :
    art39MayRaiseObjectionToFinancialInstitution.expected .undetermined .established = .undetermined := by decide

theorem art39_may_raise_objection_to_financial_institution_provision_article : art39MayRaiseObjectionToFinancialInstitution.provision.article = .ordinary 39 := by decide

theorem art39_processing_and_reply_duty_states :
    (art39ProcessingAndReplyDuty.expected .established .established .established .established).1 = .established ∧ (art39ProcessingAndReplyDuty.expected .established .established .established .established).2 = .established ∧
    (art39ProcessingAndReplyDuty.expected .established .negated .established .established).1 = .negated ∧ (art39ProcessingAndReplyDuty.expected .established .negated .established .established).2 = .established ∧
    (art39ProcessingAndReplyDuty.expected .established .undetermined .established .established).1 = .undetermined ∧ (art39ProcessingAndReplyDuty.expected .established .undetermined .established .established).2 = .established ∧
    (art39ProcessingAndReplyDuty.expected .established .established .established .undetermined).1 = .established ∧ (art39ProcessingAndReplyDuty.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art39_processing_and_reply_duty_components_distinct :
    (art39ProcessingAndReplyDuty.expected .established .established .established .negated).1 = .established ∧ (art39ProcessingAndReplyDuty.expected .established .established .established .negated).2 = .negated := by decide

theorem art39_processing_and_reply_duty_gate_undetermined_witness :
    (art39ProcessingAndReplyDuty.expected .undetermined .established .established .established).1 = .undetermined ∧ (art39ProcessingAndReplyDuty.expected .undetermined .established .established .established).2 = .undetermined ∧
    (art39ProcessingAndReplyDuty.expected .established .established .undetermined .established).1 = .established ∧ (art39ProcessingAndReplyDuty.expected .established .established .undetermined .established).2 = .undetermined ∧
    (art39ProcessingAndReplyDuty.expected .undetermined .established .undetermined .established).1 = .undetermined ∧ (art39ProcessingAndReplyDuty.expected .undetermined .established .undetermined .established).2 = .undetermined := by decide

theorem art39_processing_and_reply_duty_provision_article : art39ProcessingAndReplyDuty.provision.article = .ordinary 39 := by decide

theorem art39_complaint_to_aml_authority_states :
    art39ComplaintToAmlAuthority.expected .established .established .established = .established ∧
    art39ComplaintToAmlAuthority.expected .established .established .negated = .negated ∧
    art39ComplaintToAmlAuthority.expected .established .established .undetermined = .undetermined := by decide

theorem art39_complaint_to_aml_authority_established_iff (noReplyAfterDeadline : FactStatus) (dissatisfiedWithProcessingResult : FactStatus) (mayComplainToAmlAdministrativeAuthority : FactStatus) :
    art39ComplaintToAmlAuthority.expected noReplyAfterDeadline dissatisfiedWithProcessingResult mayComplainToAmlAdministrativeAuthority = .established ↔ ((noReplyAfterDeadline = .established ∨ dissatisfiedWithProcessingResult = .established) ∧ mayComplainToAmlAdministrativeAuthority = .established) := by
  cases noReplyAfterDeadline <;> cases dissatisfiedWithProcessingResult <;> cases mayComplainToAmlAdministrativeAuthority <;> decide

theorem art39_complaint_to_aml_authority_negated_iff (noReplyAfterDeadline : FactStatus) (dissatisfiedWithProcessingResult : FactStatus) (mayComplainToAmlAdministrativeAuthority : FactStatus) :
    art39ComplaintToAmlAuthority.expected noReplyAfterDeadline dissatisfiedWithProcessingResult mayComplainToAmlAdministrativeAuthority = .negated ↔ ((noReplyAfterDeadline = .established ∨ dissatisfiedWithProcessingResult = .established) ∧ mayComplainToAmlAdministrativeAuthority = .negated) := by
  cases noReplyAfterDeadline <;> cases dissatisfiedWithProcessingResult <;> cases mayComplainToAmlAdministrativeAuthority <;> decide

theorem art39_complaint_to_aml_authority_gate_undetermined_witness :
    art39ComplaintToAmlAuthority.expected .established .undetermined .established = .established ∧
    art39ComplaintToAmlAuthority.expected .undetermined .established .established = .established ∧
    art39ComplaintToAmlAuthority.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art39_complaint_to_aml_authority_provision_article : art39ComplaintToAmlAuthority.provision.article = .ordinary 39 := by decide

theorem art39_direct_lawsuit_right_states :
    art39DirectLawsuitRight.expected .established .established = .established ∧
    art39DirectLawsuitRight.expected .established .negated = .negated ∧
    art39DirectLawsuitRight.expected .established .undetermined = .undetermined := by decide

theorem art39_direct_lawsuit_right_established_iff (unitOrIndividualWithObjectionUnderPrecedingParagraph : FactStatus) (mayDirectlyFileLawsuitWithPeoplesCourtAccordingToLaw : FactStatus) :
    art39DirectLawsuitRight.expected unitOrIndividualWithObjectionUnderPrecedingParagraph mayDirectlyFileLawsuitWithPeoplesCourtAccordingToLaw = .established ↔ (unitOrIndividualWithObjectionUnderPrecedingParagraph = .established ∧ mayDirectlyFileLawsuitWithPeoplesCourtAccordingToLaw = .established) := by
  cases unitOrIndividualWithObjectionUnderPrecedingParagraph <;> cases mayDirectlyFileLawsuitWithPeoplesCourtAccordingToLaw <;> decide

theorem art39_direct_lawsuit_right_negated_iff (unitOrIndividualWithObjectionUnderPrecedingParagraph : FactStatus) (mayDirectlyFileLawsuitWithPeoplesCourtAccordingToLaw : FactStatus) :
    art39DirectLawsuitRight.expected unitOrIndividualWithObjectionUnderPrecedingParagraph mayDirectlyFileLawsuitWithPeoplesCourtAccordingToLaw = .negated ↔ (unitOrIndividualWithObjectionUnderPrecedingParagraph = .established ∧ mayDirectlyFileLawsuitWithPeoplesCourtAccordingToLaw = .negated) := by
  cases unitOrIndividualWithObjectionUnderPrecedingParagraph <;> cases mayDirectlyFileLawsuitWithPeoplesCourtAccordingToLaw <;> decide

theorem art39_direct_lawsuit_right_gate_undetermined_witness :
    art39DirectLawsuitRight.expected .undetermined .established = .undetermined := by decide

theorem art39_direct_lawsuit_right_provision_article : art39DirectLawsuitRight.provision.article = .ordinary 39 := by decide

theorem art40_special_preventive_measures_duty_states :
    art40SpecialPreventiveMeasuresDuty.expected .established .established .established = .established ∧
    art40SpecialPreventiveMeasuresDuty.expected .established .established .negated = .negated ∧
    art40SpecialPreventiveMeasuresDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art40_special_preventive_measures_duty_established_iff (requirementOfRelevantStateAuthority : FactStatus) (objectsListedUnderParagraphOne : FactStatus) (adoptsAmlSpecialPreventiveMeasures : FactStatus) :
    art40SpecialPreventiveMeasuresDuty.expected requirementOfRelevantStateAuthority objectsListedUnderParagraphOne adoptsAmlSpecialPreventiveMeasures = .established ↔ ((requirementOfRelevantStateAuthority = .established ∧ objectsListedUnderParagraphOne = .established) ∧ adoptsAmlSpecialPreventiveMeasures = .established) := by
  cases requirementOfRelevantStateAuthority <;> cases objectsListedUnderParagraphOne <;> cases adoptsAmlSpecialPreventiveMeasures <;> decide

theorem art40_special_preventive_measures_duty_negated_iff (requirementOfRelevantStateAuthority : FactStatus) (objectsListedUnderParagraphOne : FactStatus) (adoptsAmlSpecialPreventiveMeasures : FactStatus) :
    art40SpecialPreventiveMeasuresDuty.expected requirementOfRelevantStateAuthority objectsListedUnderParagraphOne adoptsAmlSpecialPreventiveMeasures = .negated ↔ ((requirementOfRelevantStateAuthority = .established ∧ objectsListedUnderParagraphOne = .established) ∧ adoptsAmlSpecialPreventiveMeasures = .negated) := by
  cases requirementOfRelevantStateAuthority <;> cases objectsListedUnderParagraphOne <;> cases adoptsAmlSpecialPreventiveMeasures <;> decide

theorem art40_special_preventive_measures_duty_gate_undetermined_witness :
    art40SpecialPreventiveMeasuresDuty.expected .established .undetermined .established = .undetermined ∧
    art40SpecialPreventiveMeasuresDuty.expected .undetermined .established .established = .undetermined ∧
    art40SpecialPreventiveMeasuresDuty.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art40_special_preventive_measures_duty_provision_article : art40SpecialPreventiveMeasuresDuty.provision.article = .ordinary 40 := by decide

theorem art40_review_of_terrorism_list_under_counter_terrorism_law_states :
    art40ReviewOfTerrorismListUnderCounterTerrorismLaw.expected .established .established = .established ∧
    art40ReviewOfTerrorismListUnderCounterTerrorismLaw.expected .established .negated = .negated ∧
    art40ReviewOfTerrorismListUnderCounterTerrorismLaw.expected .established .undetermined = .undetermined := by decide

theorem art40_review_of_terrorism_list_under_counter_terrorism_law_established_iff (objectionToListUnderItemOne : FactStatus) (mayApplyForReviewUnderCounterTerrorismLaw : FactStatus) :
    art40ReviewOfTerrorismListUnderCounterTerrorismLaw.expected objectionToListUnderItemOne mayApplyForReviewUnderCounterTerrorismLaw = .established ↔ (objectionToListUnderItemOne = .established ∧ mayApplyForReviewUnderCounterTerrorismLaw = .established) := by
  cases objectionToListUnderItemOne <;> cases mayApplyForReviewUnderCounterTerrorismLaw <;> decide

theorem art40_review_of_terrorism_list_under_counter_terrorism_law_negated_iff (objectionToListUnderItemOne : FactStatus) (mayApplyForReviewUnderCounterTerrorismLaw : FactStatus) :
    art40ReviewOfTerrorismListUnderCounterTerrorismLaw.expected objectionToListUnderItemOne mayApplyForReviewUnderCounterTerrorismLaw = .negated ↔ (objectionToListUnderItemOne = .established ∧ mayApplyForReviewUnderCounterTerrorismLaw = .negated) := by
  cases objectionToListUnderItemOne <;> cases mayApplyForReviewUnderCounterTerrorismLaw <;> decide

theorem art40_review_of_terrorism_list_under_counter_terrorism_law_gate_undetermined_witness :
    art40ReviewOfTerrorismListUnderCounterTerrorismLaw.expected .undetermined .established = .undetermined := by decide

theorem art40_review_of_terrorism_list_under_counter_terrorism_law_provision_article : art40ReviewOfTerrorismListUnderCounterTerrorismLaw.provision.article = .ordinary 40 := by decide

theorem art40_removal_application_for_un_sanctions_list_states :
    art40RemovalApplicationForUnSanctionsList.expected .established .established = .established ∧
    art40RemovalApplicationForUnSanctionsList.expected .established .negated = .negated ∧
    art40RemovalApplicationForUnSanctionsList.expected .established .undetermined = .undetermined := by decide

theorem art40_removal_application_for_un_sanctions_list_established_iff (objectionToListUnderItemTwo : FactStatus) (mayApplyForRemovalFromListUnderRelevantProcedures : FactStatus) :
    art40RemovalApplicationForUnSanctionsList.expected objectionToListUnderItemTwo mayApplyForRemovalFromListUnderRelevantProcedures = .established ↔ (objectionToListUnderItemTwo = .established ∧ mayApplyForRemovalFromListUnderRelevantProcedures = .established) := by
  cases objectionToListUnderItemTwo <;> cases mayApplyForRemovalFromListUnderRelevantProcedures <;> decide

theorem art40_removal_application_for_un_sanctions_list_negated_iff (objectionToListUnderItemTwo : FactStatus) (mayApplyForRemovalFromListUnderRelevantProcedures : FactStatus) :
    art40RemovalApplicationForUnSanctionsList.expected objectionToListUnderItemTwo mayApplyForRemovalFromListUnderRelevantProcedures = .negated ↔ (objectionToListUnderItemTwo = .established ∧ mayApplyForRemovalFromListUnderRelevantProcedures = .negated) := by
  cases objectionToListUnderItemTwo <;> cases mayApplyForRemovalFromListUnderRelevantProcedures <;> decide

theorem art40_removal_application_for_un_sanctions_list_gate_undetermined_witness :
    art40RemovalApplicationForUnSanctionsList.expected .undetermined .established = .undetermined := by decide

theorem art40_removal_application_for_un_sanctions_list_provision_article : art40RemovalApplicationForUnSanctionsList.provision.article = .ordinary 40 := by decide

theorem art40_reconsideration_and_lawsuit_for_major_risk_list_states :
    (art40ReconsiderationAndLawsuitForMajorRiskList.expected .established .established .established .established).1 = .established ∧ (art40ReconsiderationAndLawsuitForMajorRiskList.expected .established .established .established .established).2 = .established ∧
    (art40ReconsiderationAndLawsuitForMajorRiskList.expected .established .negated .established .established).1 = .negated ∧ (art40ReconsiderationAndLawsuitForMajorRiskList.expected .established .negated .established .established).2 = .established ∧
    (art40ReconsiderationAndLawsuitForMajorRiskList.expected .established .undetermined .established .established).1 = .undetermined ∧ (art40ReconsiderationAndLawsuitForMajorRiskList.expected .established .undetermined .established .established).2 = .established ∧
    (art40ReconsiderationAndLawsuitForMajorRiskList.expected .established .established .established .undetermined).1 = .established ∧ (art40ReconsiderationAndLawsuitForMajorRiskList.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art40_reconsideration_and_lawsuit_for_major_risk_list_components_distinct :
    (art40ReconsiderationAndLawsuitForMajorRiskList.expected .established .established .established .negated).1 = .established ∧ (art40ReconsiderationAndLawsuitForMajorRiskList.expected .established .established .established .negated).2 = .negated := by decide

theorem art40_reconsideration_and_lawsuit_for_major_risk_list_gate_undetermined_witness :
    (art40ReconsiderationAndLawsuitForMajorRiskList.expected .undetermined .established .established .established).1 = .undetermined ∧ (art40ReconsiderationAndLawsuitForMajorRiskList.expected .undetermined .established .established .established).2 = .established ∧
    (art40ReconsiderationAndLawsuitForMajorRiskList.expected .established .established .undetermined .established).1 = .established ∧ (art40ReconsiderationAndLawsuitForMajorRiskList.expected .established .established .undetermined .established).2 = .undetermined := by decide

theorem art40_reconsideration_and_lawsuit_for_major_risk_list_provision_article : art40ReconsiderationAndLawsuitForMajorRiskList.provision.article = .ordinary 40 := by decide

theorem art40_definition_of_special_preventive_measures_states :
    art40DefinitionOfSpecialPreventiveMeasures.expected .established .established = .established ∧
    art40DefinitionOfSpecialPreventiveMeasures.expected .negated .negated = .negated ∧
    art40DefinitionOfSpecialPreventiveMeasures.expected .negated .undetermined = .undetermined ∧
    art40DefinitionOfSpecialPreventiveMeasures.expected .established .undetermined = .established := by decide

theorem art40_definition_of_special_preventive_measures_established_iff (immediatelyStopsProvidingFinancialServicesOrFundsAssetsToListedObjectsAndRelatedParties : FactStatus) (immediatelyRestrictsTransferOfRelatedFundsAssets : FactStatus) :
    art40DefinitionOfSpecialPreventiveMeasures.expected immediatelyStopsProvidingFinancialServicesOrFundsAssetsToListedObjectsAndRelatedParties immediatelyRestrictsTransferOfRelatedFundsAssets = .established ↔ (immediatelyStopsProvidingFinancialServicesOrFundsAssetsToListedObjectsAndRelatedParties = .established ∨ immediatelyRestrictsTransferOfRelatedFundsAssets = .established) := by
  cases immediatelyStopsProvidingFinancialServicesOrFundsAssetsToListedObjectsAndRelatedParties <;> cases immediatelyRestrictsTransferOfRelatedFundsAssets <;> decide

theorem art40_definition_of_special_preventive_measures_negated_iff (immediatelyStopsProvidingFinancialServicesOrFundsAssetsToListedObjectsAndRelatedParties : FactStatus) (immediatelyRestrictsTransferOfRelatedFundsAssets : FactStatus) :
    art40DefinitionOfSpecialPreventiveMeasures.expected immediatelyStopsProvidingFinancialServicesOrFundsAssetsToListedObjectsAndRelatedParties immediatelyRestrictsTransferOfRelatedFundsAssets = .negated ↔ (immediatelyStopsProvidingFinancialServicesOrFundsAssetsToListedObjectsAndRelatedParties = .negated ∧ immediatelyRestrictsTransferOfRelatedFundsAssets = .negated) := by
  cases immediatelyStopsProvidingFinancialServicesOrFundsAssetsToListedObjectsAndRelatedParties <;> cases immediatelyRestrictsTransferOfRelatedFundsAssets <;> decide

theorem art40_definition_of_special_preventive_measures_provision_article : art40DefinitionOfSpecialPreventiveMeasures.provision.article = .ordinary 40 := by decide

theorem art40_application_for_use_of_restricted_funds_states :
    art40ApplicationForUseOfRestrictedFunds.expected .established .established = .established ∧
    art40ApplicationForUseOfRestrictedFunds.expected .established .negated = .negated ∧
    art40ApplicationForUseOfRestrictedFunds.expected .established .undetermined = .undetermined := by decide

theorem art40_application_for_use_of_restricted_funds_established_iff (objectListedUnderParagraphOne : FactStatus) (appliesToStateAuthorityForUseOfRestrictedFundsForBasicAndNecessaryExpensesAsPrescribed : FactStatus) :
    art40ApplicationForUseOfRestrictedFunds.expected objectListedUnderParagraphOne appliesToStateAuthorityForUseOfRestrictedFundsForBasicAndNecessaryExpensesAsPrescribed = .established ↔ (objectListedUnderParagraphOne = .established ∧ appliesToStateAuthorityForUseOfRestrictedFundsForBasicAndNecessaryExpensesAsPrescribed = .established) := by
  cases objectListedUnderParagraphOne <;> cases appliesToStateAuthorityForUseOfRestrictedFundsForBasicAndNecessaryExpensesAsPrescribed <;> decide

theorem art40_application_for_use_of_restricted_funds_negated_iff (objectListedUnderParagraphOne : FactStatus) (appliesToStateAuthorityForUseOfRestrictedFundsForBasicAndNecessaryExpensesAsPrescribed : FactStatus) :
    art40ApplicationForUseOfRestrictedFunds.expected objectListedUnderParagraphOne appliesToStateAuthorityForUseOfRestrictedFundsForBasicAndNecessaryExpensesAsPrescribed = .negated ↔ (objectListedUnderParagraphOne = .established ∧ appliesToStateAuthorityForUseOfRestrictedFundsForBasicAndNecessaryExpensesAsPrescribed = .negated) := by
  cases objectListedUnderParagraphOne <;> cases appliesToStateAuthorityForUseOfRestrictedFundsForBasicAndNecessaryExpensesAsPrescribed <;> decide

theorem art40_application_for_use_of_restricted_funds_gate_undetermined_witness :
    art40ApplicationForUseOfRestrictedFunds.expected .undetermined .established = .undetermined := by decide

theorem art40_application_for_use_of_restricted_funds_provision_article : art40ApplicationForUseOfRestrictedFunds.provision.article = .ordinary 40 := by decide

theorem art40_protection_of_bona_fide_third_parties_states :
    art40ProtectionOfBonaFideThirdParties.expected .established .established = .established ∧
    art40ProtectionOfBonaFideThirdParties.expected .established .negated = .negated ∧
    art40ProtectionOfBonaFideThirdParties.expected .established .undetermined = .undetermined := by decide

theorem art40_protection_of_bona_fide_third_parties_established_iff (adoptsAmlSpecialPreventiveMeasures : FactStatus) (protectsLawfulRightsAndInterestsOfBonaFideThirdParties : FactStatus) :
    art40ProtectionOfBonaFideThirdParties.expected adoptsAmlSpecialPreventiveMeasures protectsLawfulRightsAndInterestsOfBonaFideThirdParties = .established ↔ (adoptsAmlSpecialPreventiveMeasures = .established ∧ protectsLawfulRightsAndInterestsOfBonaFideThirdParties = .established) := by
  cases adoptsAmlSpecialPreventiveMeasures <;> cases protectsLawfulRightsAndInterestsOfBonaFideThirdParties <;> decide

theorem art40_protection_of_bona_fide_third_parties_negated_iff (adoptsAmlSpecialPreventiveMeasures : FactStatus) (protectsLawfulRightsAndInterestsOfBonaFideThirdParties : FactStatus) :
    art40ProtectionOfBonaFideThirdParties.expected adoptsAmlSpecialPreventiveMeasures protectsLawfulRightsAndInterestsOfBonaFideThirdParties = .negated ↔ (adoptsAmlSpecialPreventiveMeasures = .established ∧ protectsLawfulRightsAndInterestsOfBonaFideThirdParties = .negated) := by
  cases adoptsAmlSpecialPreventiveMeasures <;> cases protectsLawfulRightsAndInterestsOfBonaFideThirdParties <;> decide

theorem art40_protection_of_bona_fide_third_parties_gate_undetermined_witness :
    art40ProtectionOfBonaFideThirdParties.expected .undetermined .established = .undetermined := by decide

theorem art40_protection_of_bona_fide_third_parties_provision_article : art40ProtectionOfBonaFideThirdParties.provision.article = .ordinary 40 := by decide

theorem art40_bona_fide_third_party_legal_remedy_states :
    art40BonaFideThirdPartyLegalRemedy.expected .established .established = .established ∧
    art40BonaFideThirdPartyLegalRemedy.expected .established .negated = .negated ∧
    art40BonaFideThirdPartyLegalRemedy.expected .established .undetermined = .undetermined := by decide

theorem art40_bona_fide_third_party_legal_remedy_established_iff (bonaFideThirdParty : FactStatus) (maySeekLegalRemedyAccordingToLaw : FactStatus) :
    art40BonaFideThirdPartyLegalRemedy.expected bonaFideThirdParty maySeekLegalRemedyAccordingToLaw = .established ↔ (bonaFideThirdParty = .established ∧ maySeekLegalRemedyAccordingToLaw = .established) := by
  cases bonaFideThirdParty <;> cases maySeekLegalRemedyAccordingToLaw <;> decide

theorem art40_bona_fide_third_party_legal_remedy_negated_iff (bonaFideThirdParty : FactStatus) (maySeekLegalRemedyAccordingToLaw : FactStatus) :
    art40BonaFideThirdPartyLegalRemedy.expected bonaFideThirdParty maySeekLegalRemedyAccordingToLaw = .negated ↔ (bonaFideThirdParty = .established ∧ maySeekLegalRemedyAccordingToLaw = .negated) := by
  cases bonaFideThirdParty <;> cases maySeekLegalRemedyAccordingToLaw <;> decide

theorem art40_bona_fide_third_party_legal_remedy_gate_undetermined_witness :
    art40BonaFideThirdPartyLegalRemedy.expected .undetermined .established = .undetermined := by decide

theorem art40_bona_fide_third_party_legal_remedy_provision_article : art40BonaFideThirdPartyLegalRemedy.provision.article = .ordinary 40 := by decide

theorem art41_institution_list_checking_and_reporting_duty_states :
    art41InstitutionListCheckingAndReportingDuty.expected .established .established .established .established .established .established = .established ∧
    art41InstitutionListCheckingAndReportingDuty.expected .established .established .established .established .established .negated = .negated ∧
    art41InstitutionListCheckingAndReportingDuty.expected .established .established .established .established .established .undetermined = .undetermined := by decide

theorem art41_institution_list_checking_and_reporting_duty_gate_undetermined_witness :
    art41InstitutionListCheckingAndReportingDuty.expected .undetermined .established .established .established .established .established = .undetermined := by decide

theorem art41_institution_list_checking_and_reporting_duty_provision_article : art41InstitutionListCheckingAndReportingDuty.provision.article = .ordinary 41 := by decide

theorem art42_designated_non_financial_institution_duties_by_reference_states :
    art42DesignatedNonFinancialInstitutionDutiesByReference.expected .established .established .established = .established ∧
    art42DesignatedNonFinancialInstitutionDutiesByReference.expected .established .established .negated = .negated ∧
    art42DesignatedNonFinancialInstitutionDutiesByReference.expected .established .established .undetermined = .undetermined := by decide

theorem art42_designated_non_financial_institution_duties_by_reference_established_iff (designatedNonFinancialInstitutionEngagesInSpecifiedBusiness : FactStatus) (refersToRelevantProvisionsOfThisChapterOnFinancialInstitutionDuties : FactStatus) (performsAmlDutiesAccordingToIndustryFeaturesScaleAndRiskStatus : FactStatus) :
    art42DesignatedNonFinancialInstitutionDutiesByReference.expected designatedNonFinancialInstitutionEngagesInSpecifiedBusiness refersToRelevantProvisionsOfThisChapterOnFinancialInstitutionDuties performsAmlDutiesAccordingToIndustryFeaturesScaleAndRiskStatus = .established ↔ (designatedNonFinancialInstitutionEngagesInSpecifiedBusiness = .established ∧ (refersToRelevantProvisionsOfThisChapterOnFinancialInstitutionDuties = .established ∧ performsAmlDutiesAccordingToIndustryFeaturesScaleAndRiskStatus = .established)) := by
  cases designatedNonFinancialInstitutionEngagesInSpecifiedBusiness <;> cases refersToRelevantProvisionsOfThisChapterOnFinancialInstitutionDuties <;> cases performsAmlDutiesAccordingToIndustryFeaturesScaleAndRiskStatus <;> decide

theorem art42_designated_non_financial_institution_duties_by_reference_negated_iff (designatedNonFinancialInstitutionEngagesInSpecifiedBusiness : FactStatus) (refersToRelevantProvisionsOfThisChapterOnFinancialInstitutionDuties : FactStatus) (performsAmlDutiesAccordingToIndustryFeaturesScaleAndRiskStatus : FactStatus) :
    art42DesignatedNonFinancialInstitutionDutiesByReference.expected designatedNonFinancialInstitutionEngagesInSpecifiedBusiness refersToRelevantProvisionsOfThisChapterOnFinancialInstitutionDuties performsAmlDutiesAccordingToIndustryFeaturesScaleAndRiskStatus = .negated ↔ (designatedNonFinancialInstitutionEngagesInSpecifiedBusiness = .established ∧ (refersToRelevantProvisionsOfThisChapterOnFinancialInstitutionDuties = .negated ∨ performsAmlDutiesAccordingToIndustryFeaturesScaleAndRiskStatus = .negated)) := by
  cases designatedNonFinancialInstitutionEngagesInSpecifiedBusiness <;> cases refersToRelevantProvisionsOfThisChapterOnFinancialInstitutionDuties <;> cases performsAmlDutiesAccordingToIndustryFeaturesScaleAndRiskStatus <;> decide

theorem art42_designated_non_financial_institution_duties_by_reference_gate_undetermined_witness :
    art42DesignatedNonFinancialInstitutionDutiesByReference.expected .undetermined .established .established = .undetermined := by decide

theorem art42_designated_non_financial_institution_duties_by_reference_provision_article : art42DesignatedNonFinancialInstitutionDutiesByReference.provision.article = .ordinary 42 := by decide

end CnLaw.Semantics.Economic.AntiMoneyLaundering.InstitutionObligationsAndPreventiveMeasures
