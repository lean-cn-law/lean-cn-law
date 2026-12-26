import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国疫苗管理法》第1—25条：总则、疫苗研制和注册、疫苗生产和批签发前段

本文件核对 2019-06-29 第十三届全国人民代表大会常务委员会第十一次会议通过、主席令第三十号公布、
自 2019-12-01 施行的《中华人民共和国疫苗管理法》（cn_04_069）第1条至第25条，共11章100条，
施行以来未修正，本区间无条号位移，旧版条号陷阱已排除。版别键 2019-12-01 与同目录
BatchRelease.lean、Vaccination.lean、StorageFines.lean 的版别内绑定一致；
source.json edition 2019-06-29、effective 2019-12-01、kind consolidated_edition、
mirror_commit 8cfb75cf，与 reports/national_300_skeleton_index.json 的 pinned_mirror_commit 一致。

逐字基准三方核对：官方现行全文（中国人大网 npc.gov.cn 公布文本、最高人民法院转载全文、
四川省药品监督管理局与昆明市市场监督管理局官方全文四处逐字一致）、仓库固定镜像
CnLawNational.N.Administrative.S069（200 款规范节点／272 条霍菲尔德规范，i_0—i_48 对应 s_1—s_25，
59 条逐字引文）与 corpus/national/cn_04_069/articles 逐条语料；每条 source.quotation 均为
镜像真实逐字引文且为逐条语料归一化子串，不虚构镜像不存在的字句。纯宣示性、倡导性与鼓励性条款
（第1、3、4条，第6条第1款，第10条第1款，第15条，第16条第3款，第22条第1款等）不立语义模型。

反隐藏冲突铁律：范围外返回未定、不编码为禁止；「可以」裁量授权与「应当」羁束义务分列；
许可、审批、批准与必要条作失败关闭门控，必要条未获确证时返回未定、不越级；
禁止规范以被禁止事实成立为触发作恒等映射、不以 .not 倒置含义；
法定但书、转致与择一授权作独立门控、独立分量或 established 主导择一析取；
开放列举、兜底与开放概念由外部事实核定，不臆断穷尽、不建有限枚举；
术语相对性按法按条按款限定作用域；多分量输出逐分量锁死且互不推导。
三值语义复用 CnLaw.Kernel.Organization 的 FactStatus 强克莱尼（合取 negated 主导、析取 established 主导）。
期限、及时、按时、一定范围和期限等措辞由外部核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核，
不硬编码天数、月数、年数、金额、比例或周期，不以裸 Nat 表达日期。

架构：全部实质定义均标记语义模型属性并直接绑定 LegalModel 与 LawSource.SourceText，
source 用版别内绑定精确指定版别与普通条号；本模块不导入国家语料层、规范核验层或生成层模块；
不含任何未证成的占位声明、公理声明与模块顶层递归上限放宽。
按 article_dedup_index.py --lookup 落入唯一权威目录 CnLaw/Semantics/Administrative/VaccineAdministration，
同法既有登记仅第26、27、28、29、30、39、44、46、49、52、56、68、85、86 条，本区间零覆盖、无同题在审。
-/

namespace CnLaw.Semantics.Administrative.VaccineAdministration.GeneralAndRegistration
open CnLaw CnLaw.Organization

/-- 在中华人民共和国境内从事疫苗研制、生产、流通和预防接种及其监督管理活动，适用本法。本法未作规定的，适用《中华人民共和国药品管理法》、《中华人民共和国传染病防治法》等法律、行政法规的规定 -/
@[legal_model] def art2ScopeAndReferralToOtherLaws : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 2) "1"
       "在中华人民共和国境内从事疫苗研制、生产、流通和预防接种及其监督管理活动，适用本法。本法未作规定的，适用《中华人民共和国药品管理法》、《中华人民共和国传染病防治法》等法律、行政法规的规定。"
     methods := [.literal, .systematic]
     conclusion := "在中华人民共和国境内从事疫苗研制、生产、流通和预防接种及其监督管理活动，适用本法。本法未作规定的，适用《中华人民共和国药品管理法》、《中华人民共和国传染病防治法》等法律、行政法规的规定"
     scopeNote := "第2条第1款以在中华人民共和国境内从事疫苗研制、生产、流通和预防接种及其监督管理活动作失败关闭门控，触发本法的适用与「本法未作规定的」向药品管理法、传染病防治法等法律、行政法规的转致；研制、生产、流通、预防接种与监督管理活动为开放列举由外部核定，转致范围与规范位阶由外部核定，不外推为排除其他法律的并行适用。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["在中华人民共和国境内从事疫苗研制、生产、流通和预防接种及其监督管理活动", "适用本法", "本法未作规定的，适用《中华人民共和国药品管理法》、《中华人民共和国传染病防治法》等法律、行政法规的规定"] },
   fun vaccineActivitiesWithinChina mattersNotProvidedByThisLawReferToDrugAndInfectiousDiseaseLaws => if vaccineActivitiesWithinChina = .established then mattersNotProvidedByThisLawReferToDrugAndInfectiousDiseaseLaws else .undetermined⟩

/-- 本法所称疫苗，是指为预防、控制疾病的发生、流行，用于人体免疫接种的预防性生物制品，包括免疫规划疫苗和非免疫规划疫苗 -/
@[legal_model] def art2VaccineDefinitionAndClassification : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 2) "2"
       "本法所称疫苗，是指为预防、控制疾病的发生、流行，用于人体免疫接种的预防性生物制品，包括免疫规划疫苗和非免疫规划疫苗。"
     methods := [.literal, .systematic]
     conclusion := "本法所称疫苗，是指为预防、控制疾病的发生、流行，用于人体免疫接种的预防性生物制品，包括免疫规划疫苗和非免疫规划疫苗"
     scopeNote := "第2条第2款「本法所称疫苗」为按本条限定的定义性规范，以预防、控制疾病的发生、流行并用于人体免疫接种的预防性生物制品作失败关闭门控，触发免疫规划疫苗与非免疫规划疫苗两类划分；两类划分作 established 主导择一由外部核定，不建有限枚举、不臆断穷尽，术语相对性按本法第2条与第97条限定作用域，不与药品管理法中药品定义合并。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["本法所称疫苗", "为预防、控制疾病的发生、流行，用于人体免疫接种的预防性生物制品", "包括免疫规划疫苗和非免疫规划疫苗"] },
   fun prophylacticBiologicalProductForHumanImmunisation vaccineIncludesImmunisationProgrammeAndNonProgrammeVaccines => if prophylacticBiologicalProductForHumanImmunisation = .established then vaccineIncludesImmunisationProgrammeAndNonProgrammeVaccines else .undetermined⟩

/-- 疫苗上市许可持有人应当加强疫苗全生命周期质量管理，对疫苗的安全性、有效性和质量可控性负责 -/
@[legal_model] def art5HolderWholeLifecycleQualityManagementDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 5) "1"
       "疫苗上市许可持有人应当加强疫苗全生命周期质量管理，对疫苗的安全性、有效性和质量可控性负责。"
     methods := [.literal, .systematic]
     conclusion := "疫苗上市许可持有人应当加强疫苗全生命周期质量管理，对疫苗的安全性、有效性和质量可控性负责"
     scopeNote := "第5条第1款以疫苗上市许可持有人身份作失败关闭门控，触发加强疫苗全生命周期质量管理与对安全性、有效性和质量可控性负责的羁束义务；全生命周期、安全性、有效性与质量可控性为开放概念由外部核定，不外推为具体处罚或赔偿后果，持有人定义按第97条转致由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["疫苗上市许可持有人", "应当加强疫苗全生命周期质量管理", "对疫苗的安全性、有效性和质量可控性负责"] },
   fun vaccineMarketingAuthorisationHolderCase wholeLifecycleQualityManagementAndResponsibilityDuty => if vaccineMarketingAuthorisationHolderCase = .established then wholeLifecycleQualityManagementAndResponsibilityDuty else .undetermined⟩

/-- 从事疫苗研制、生产、流通和预防接种活动的单位和个人，应当遵守法律、法规、规章、标准和规范，保证全过程信息真实、准确、完整和可追溯，依法承担责任，接受社会监督 -/
@[legal_model] def art5ProcessInformationTruthfulnessAndTraceabilityDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 5) "2"
       "从事疫苗研制、生产、流通和预防接种活动的单位和个人，应当遵守法律、法规、规章、标准和规范，保证全过程信息真实、准确、完整和可追溯，依法承担责任，接受社会监督。"
     methods := [.literal, .systematic]
     conclusion := "从事疫苗研制、生产、流通和预防接种活动的单位和个人，应当遵守法律、法规、规章、标准和规范，保证全过程信息真实、准确、完整和可追溯，依法承担责任，接受社会监督"
     scopeNote := "第5条第2款以从事疫苗研制、生产、流通和预防接种活动的单位和个人作失败关闭门控，触发遵守法律法规规章标准和规范、保证全过程信息真实准确完整和可追溯、依法承担责任并接受社会监督的并列羁束义务；规范清单、全过程与责任形式为开放列举与转致由外部核定，不臆造标准内容或责任类型。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["从事疫苗研制、生产、流通和预防接种活动的单位和个人", "应当遵守法律、法规、规章、标准和规范", "保证全过程信息真实、准确、完整和可追溯", "依法承担责任，接受社会监督"] },
   fun entitiesEngagedInVaccineResearchProductionDistributionOrVaccination lawComplianceAndTruthfulAccurateCompleteTraceableInformationDuty => if entitiesEngagedInVaccineResearchProductionDistributionOrVaccination = .established then lawComplianceAndTruthfulAccurateCompleteTraceableInformationDuty else .undetermined⟩

/-- 居住在中国境内的居民，依法享有接种免疫规划疫苗的权利，履行接种免疫规划疫苗的义务 -/
@[legal_model] def art6ResidentRightToImmunisationProgrammeVaccination : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 6) "2"
       "居住在中国境内的居民，依法享有接种免疫规划疫苗的权利，履行接种免疫规划疫苗的义务。"
     methods := [.literal, .systematic]
     conclusion := "居住在中国境内的居民，依法享有接种免疫规划疫苗的权利，履行接种免疫规划疫苗的义务"
     scopeNote := "第6条第2款前段以居住在中国境内的居民作失败关闭门控，触发依法享有接种免疫规划疫苗的权利；该项为权利性规范，不编码为羁束义务，也不与同款后段接种义务互推；免疫规划疫苗范围按第97条与政府规定转致由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["居住在中国境内的居民", "依法享有接种免疫规划疫苗的权利"] },
   fun residentWithinChinaCase rightToReceiveImmunisationProgrammeVaccine => if residentWithinChinaCase = .established then rightToReceiveImmunisationProgrammeVaccine else .undetermined⟩

/-- 居住在中国境内的居民，依法享有接种免疫规划疫苗的权利，履行接种免疫规划疫苗的义务 -/
@[legal_model] def art6ResidentDutyToReceiveImmunisationProgrammeVaccination : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 6) "2"
       "居住在中国境内的居民，依法享有接种免疫规划疫苗的权利，履行接种免疫规划疫苗的义务。"
     methods := [.literal, .systematic]
     conclusion := "居住在中国境内的居民，依法享有接种免疫规划疫苗的权利，履行接种免疫规划疫苗的义务"
     scopeNote := "第6条第2款后段以居住在中国境内的居民作失败关闭门控，触发履行接种免疫规划疫苗义务的羁束规范；与前段权利按同一引文分列、不互推，不臆造不接种的法律后果，免疫规划疫苗范围与政府规定为转致由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["居住在中国境内的居民", "履行接种免疫规划疫苗的义务"] },
   fun residentWithinChinaCase dutyToReceiveImmunisationProgrammeVaccine => if residentWithinChinaCase = .established then dutyToReceiveImmunisationProgrammeVaccine else .undetermined⟩

/-- 政府免费向居民提供免疫规划疫苗 -/
@[legal_model] def art6GovernmentFreeProvisionDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 6) "2"
       "政府免费向居民提供免疫规划疫苗。"
     methods := [.literal, .systematic]
     conclusion := "政府免费向居民提供免疫规划疫苗"
     scopeNote := "第6条第2款末句以政府向居民提供免疫规划疫苗作失败关闭门控，触发免费提供的羁束义务；免费范围、费用承担层级与疫苗品种为开放概念与转致由外部核定，不折算具体金额，不外推为对非免疫规划疫苗的免费提供。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["政府免费向居民提供免疫规划疫苗"] },
   fun governmentProvisionOfImmunisationProgrammeVaccine freeOfChargeProvisionDuty => if governmentProvisionOfImmunisationProgrammeVaccine = .established then freeOfChargeProvisionDuty else .undetermined⟩

/-- 县级以上人民政府及其有关部门应当保障适龄儿童接种免疫规划疫苗 -/
@[legal_model] def art6GovernmentSafeguardForSchoolAgeChildrenVaccination : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 6) "3"
       "县级以上人民政府及其有关部门应当保障适龄儿童接种免疫规划疫苗。"
     methods := [.literal, .systematic]
     conclusion := "县级以上人民政府及其有关部门应当保障适龄儿童接种免疫规划疫苗"
     scopeNote := "第6条第3款前段以县级以上人民政府及其有关部门作失败关闭门控，触发保障适龄儿童接种免疫规划疫苗的羁束义务；适龄儿童与保障措施为开放概念由外部核定，不臆造保障方式，不与监护人义务互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["县级以上人民政府及其有关部门", "应当保障适龄儿童接种免疫规划疫苗"] },
   fun countyLevelGovernmentAndRelevantDepartmentsCase safeguardSchoolAgeChildrenVaccinationDuty => if countyLevelGovernmentAndRelevantDepartmentsCase = .established then safeguardSchoolAgeChildrenVaccinationDuty else .undetermined⟩

/-- 监护人应当依法保证适龄儿童按时接种免疫规划疫苗 -/
@[legal_model] def art6GuardianEnsureTimelyVaccinationDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 6) "3"
       "监护人应当依法保证适龄儿童按时接种免疫规划疫苗。"
     methods := [.literal, .systematic]
     conclusion := "监护人应当依法保证适龄儿童按时接种免疫规划疫苗"
     scopeNote := "第6条第3款后段以监护人身份作失败关闭门控，触发依法保证适龄儿童按时接种免疫规划疫苗的羁束义务；按时为开放概念与期限措辞由外部核定并衔接 CnLaw.Kernel.TimePeriod，不以裸 Nat 表达日期，不臆造违反后果，与政府保障义务按主体分列、不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["监护人", "应当依法保证适龄儿童按时接种免疫规划疫苗"] },
   fun guardianCase ensureSchoolAgeChildTimelyVaccinationDuty => if guardianCase = .established then ensureSchoolAgeChildTimelyVaccinationDuty else .undetermined⟩

/-- 县级以上人民政府应当将疫苗安全工作和预防接种工作纳入本级国民经济和社会发展规划，加强疫苗监督管理能力建设，建立健全疫苗监督管理工作机制 -/
@[legal_model] def art7GovernmentPlanningAndSupervisionCapacityDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 7) "1"
       "县级以上人民政府应当将疫苗安全工作和预防接种工作纳入本级国民经济和社会发展规划，加强疫苗监督管理能力建设，建立健全疫苗监督管理工作机制。"
     methods := [.literal, .systematic]
     conclusion := "县级以上人民政府应当将疫苗安全工作和预防接种工作纳入本级国民经济和社会发展规划，加强疫苗监督管理能力建设，建立健全疫苗监督管理工作机制"
     scopeNote := "第7条第1款以县级以上人民政府作失败关闭门控，触发将疫苗安全工作和预防接种工作纳入本级国民经济和社会发展规划、加强疫苗监督管理能力建设、建立健全疫苗监督管理工作机制的并列羁束义务；规划、能力建设与工作机制内容为开放概念由外部核定，不臆造考核指标。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["县级以上人民政府", "应当将疫苗安全工作和预防接种工作纳入本级国民经济和社会发展规划", "加强疫苗监督管理能力建设，建立健全疫苗监督管理工作机制"] },
   fun countyLevelGovernmentCase planningAndSupervisionCapacityBuildingDuty => if countyLevelGovernmentCase = .established then planningAndSupervisionCapacityBuildingDuty else .undetermined⟩

/-- 县级以上地方人民政府对本行政区域疫苗监督管理工作负责，统一领导、组织、协调本行政区域疫苗监督管理工作 -/
@[legal_model] def art7LocalGovernmentUnifiedLeadershipDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 7) "2"
       "县级以上地方人民政府对本行政区域疫苗监督管理工作负责，统一领导、组织、协调本行政区域疫苗监督管理工作。"
     methods := [.literal, .systematic]
     conclusion := "县级以上地方人民政府对本行政区域疫苗监督管理工作负责，统一领导、组织、协调本行政区域疫苗监督管理工作"
     scopeNote := "第7条第2款以县级以上地方人民政府作失败关闭门控，触发对本行政区域疫苗监督管理工作负责并统一领导、组织、协调本行政区域疫苗监督管理工作的羁束义务；行政区域与负责形式为开放概念由外部核定，与第8条部门职责按层级分列、不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["县级以上地方人民政府", "对本行政区域疫苗监督管理工作负责", "统一领导、组织、协调本行政区域疫苗监督管理工作"] },
   fun localCountyLevelGovernmentCase unifiedLeadershipOrganisationAndCoordinationDuty => if localCountyLevelGovernmentCase = .established then unifiedLeadershipOrganisationAndCoordinationDuty else .undetermined⟩

/-- 国务院药品监督管理部门负责全国疫苗监督管理工作 -/
@[legal_model] def art8StateCouncilDrugAdministrationNationalSupervision : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 8) "1"
       "国务院药品监督管理部门负责全国疫苗监督管理工作。"
     methods := [.literal, .systematic]
     conclusion := "国务院药品监督管理部门负责全国疫苗监督管理工作"
     scopeNote := "第8条第1款第一项以国务院药品监督管理部门主体作失败关闭门控，触发负责全国疫苗监督管理工作的职责规范；与同款卫生健康主管部门、其他有关部门职责按职能分列、不互推，机关清单与职责范围为转致由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国务院药品监督管理部门", "负责全国疫苗监督管理工作"] },
   fun stateCouncilDrugAdministrationCase nationalVaccineSupervisionResponsibility => if stateCouncilDrugAdministrationCase = .established then nationalVaccineSupervisionResponsibility else .undetermined⟩

/-- 国务院卫生健康主管部门负责全国预防接种监督管理工作 -/
@[legal_model] def art8StateCouncilHealthAuthorityNationalVaccinationSupervision : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 8) "1"
       "国务院卫生健康主管部门负责全国预防接种监督管理工作。"
     methods := [.literal, .systematic]
     conclusion := "国务院卫生健康主管部门负责全国预防接种监督管理工作"
     scopeNote := "第8条第1款第二项以国务院卫生健康主管部门主体作失败关闭门控，触发负责全国预防接种监督管理工作的职责规范；疫苗监督管理与预防接种监督管理按职能分列、不互推，术语相对性按本款限定作用域。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国务院卫生健康主管部门", "负责全国预防接种监督管理工作"] },
   fun stateCouncilHealthAuthorityCase nationalVaccinationSupervisionResponsibility => if stateCouncilHealthAuthorityCase = .established then nationalVaccinationSupervisionResponsibility else .undetermined⟩

/-- 国务院其他有关部门在各自职责范围内负责与疫苗有关的监督管理工作 -/
@[legal_model] def art8OtherStateCouncilDepartmentsWithinMandate : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 8) "1"
       "国务院其他有关部门在各自职责范围内负责与疫苗有关的监督管理工作。"
     methods := [.literal, .systematic]
     conclusion := "国务院其他有关部门在各自职责范围内负责与疫苗有关的监督管理工作"
     scopeNote := "第8条第1款第三项以国务院其他有关部门在各自职责范围内作失败关闭门控，触发在各自职责范围内负责与疫苗有关的监督管理工作的职责规范；职责范围与与疫苗有关的范围为开放概念与转致由外部核定，不臆造机关清单，不与前两项专属职责互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国务院其他有关部门", "在各自职责范围内负责与疫苗有关的监督管理工作"] },
   fun otherStateCouncilDepartmentWithinItsMandate vaccineRelatedSupervisionWithinMandate => if otherStateCouncilDepartmentWithinItsMandate = .established then vaccineRelatedSupervisionWithinMandate else .undetermined⟩

/-- 省、自治区、直辖市人民政府药品监督管理部门负责本行政区域疫苗监督管理工作 -/
@[legal_model] def art8ProvincialDrugAdministrationRegionalSupervision : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 8) "2"
       "省、自治区、直辖市人民政府药品监督管理部门负责本行政区域疫苗监督管理工作。"
     methods := [.literal, .systematic]
     conclusion := "省、自治区、直辖市人民政府药品监督管理部门负责本行政区域疫苗监督管理工作"
     scopeNote := "第8条第2款第一项以省、自治区、直辖市人民政府药品监督管理部门主体作失败关闭门控，触发负责本行政区域疫苗监督管理工作的职责规范；与设区的市级、县级药品监督管理部门职责按层级分列、不互推，行政区域为开放概念由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["省、自治区、直辖市人民政府药品监督管理部门", "负责本行政区域疫苗监督管理工作"] },
   fun provincialDrugAdministrationCase regionalVaccineSupervisionResponsibility => if provincialDrugAdministrationCase = .established then regionalVaccineSupervisionResponsibility else .undetermined⟩

/-- 设区的市级、县级人民政府承担药品监督管理职责的部门（以下称药品监督管理部门）负责本行政区域疫苗监督管理工作 -/
@[legal_model] def art8CityCountyDrugAdministrationRegionalSupervision : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 8) "2"
       "设区的市级、县级人民政府承担药品监督管理职责的部门（以下称药品监督管理部门）负责本行政区域疫苗监督管理工作。"
     methods := [.literal, .systematic]
     conclusion := "设区的市级、县级人民政府承担药品监督管理职责的部门（以下称药品监督管理部门）负责本行政区域疫苗监督管理工作"
     scopeNote := "第8条第2款第二项以设区的市级、县级人民政府承担药品监督管理职责的部门作失败关闭门控，触发负责本行政区域疫苗监督管理工作的职责规范；括号内简称「药品监督管理部门」按本款限定作用域，与省级职责按层级分列、不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["设区的市级、县级人民政府承担药品监督管理职责的部门（以下称药品监督管理部门）", "负责本行政区域疫苗监督管理工作"] },
   fun cityOrCountyDrugAdministrationCase regionalVaccineSupervisionResponsibilityAtCityCountyLevel => if cityOrCountyDrugAdministrationCase = .established then regionalVaccineSupervisionResponsibilityAtCityCountyLevel else .undetermined⟩

/-- 县级以上地方人民政府卫生健康主管部门负责本行政区域预防接种监督管理工作 -/
@[legal_model] def art8LocalHealthAuthorityRegionalVaccinationSupervision : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 8) "2"
       "县级以上地方人民政府卫生健康主管部门负责本行政区域预防接种监督管理工作。"
     methods := [.literal, .systematic]
     conclusion := "县级以上地方人民政府卫生健康主管部门负责本行政区域预防接种监督管理工作"
     scopeNote := "第8条第2款第三项以县级以上地方人民政府卫生健康主管部门作失败关闭门控，触发负责本行政区域预防接种监督管理工作的职责规范；与药品监督管理部门疫苗监督管理职责按职能分列、不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["县级以上地方人民政府卫生健康主管部门", "负责本行政区域预防接种监督管理工作"] },
   fun localHealthAuthorityCase regionalVaccinationSupervisionResponsibility => if localHealthAuthorityCase = .established then regionalVaccinationSupervisionResponsibility else .undetermined⟩

/-- 县级以上地方人民政府其他有关部门在各自职责范围内负责与疫苗有关的监督管理工作 -/
@[legal_model] def art8OtherLocalDepartmentsWithinMandate : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 8) "2"
       "县级以上地方人民政府其他有关部门在各自职责范围内负责与疫苗有关的监督管理工作。"
     methods := [.literal, .systematic]
     conclusion := "县级以上地方人民政府其他有关部门在各自职责范围内负责与疫苗有关的监督管理工作"
     scopeNote := "第8条第2款第四项以县级以上地方人民政府其他有关部门在各自职责范围内作失败关闭门控，触发在各自职责范围内负责与疫苗有关的监督管理工作的职责规范；职责范围为开放概念与转致由外部核定，不与同款前三项专属职责互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["县级以上地方人民政府其他有关部门", "在各自职责范围内负责与疫苗有关的监督管理工作"] },
   fun otherLocalDepartmentWithinItsMandate vaccineRelatedSupervisionWithinLocalMandate => if otherLocalDepartmentWithinItsMandate = .established then vaccineRelatedSupervisionWithinLocalMandate else .undetermined⟩

/-- 国务院和省、自治区、直辖市人民政府建立部门协调机制，统筹协调疫苗监督管理有关工作，定期分析疫苗安全形势，加强疫苗监督管理，保障疫苗供应 -/
@[legal_model] def art9DepartmentalCoordinationMechanismDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 9) "1"
       "国务院和省、自治区、直辖市人民政府建立部门协调机制，统筹协调疫苗监督管理有关工作，定期分析疫苗安全形势，加强疫苗监督管理，保障疫苗供应。"
     methods := [.literal, .systematic]
     conclusion := "国务院和省、自治区、直辖市人民政府建立部门协调机制，统筹协调疫苗监督管理有关工作，定期分析疫苗安全形势，加强疫苗监督管理，保障疫苗供应"
     scopeNote := "第9条以国务院和省、自治区、直辖市人民政府作失败关闭门控，触发建立部门协调机制、统筹协调疫苗监督管理有关工作、定期分析疫苗安全形势、加强疫苗监督管理并保障疫苗供应的并列羁束义务；定期与保障供应为开放概念由外部核定，不臆造周期数值或保供指标。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国务院和省、自治区、直辖市人民政府", "建立部门协调机制，统筹协调疫苗监督管理有关工作", "定期分析疫苗安全形势，加强疫苗监督管理，保障疫苗供应"] },
   fun stateCouncilAndProvincialGovernmentCase coordinationMechanismAndSupplySafeguardDuty => if stateCouncilAndProvincialGovernmentCase = .established then coordinationMechanismAndSupplySafeguardDuty else .undetermined⟩

/-- 国务院药品监督管理部门会同国务院卫生健康主管部门制定统一的疫苗追溯标准和规范，建立全国疫苗电子追溯协同平台，整合疫苗生产、流通和预防接种全过程追溯信息，实现疫苗可追溯 -/
@[legal_model] def art10UnifiedTraceabilityStandardsAndPlatformDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 10) "2"
       "国务院药品监督管理部门会同国务院卫生健康主管部门制定统一的疫苗追溯标准和规范，建立全国疫苗电子追溯协同平台，整合疫苗生产、流通和预防接种全过程追溯信息，实现疫苗可追溯。"
     methods := [.literal, .systematic]
     conclusion := "国务院药品监督管理部门会同国务院卫生健康主管部门制定统一的疫苗追溯标准和规范，建立全国疫苗电子追溯协同平台，整合疫苗生产、流通和预防接种全过程追溯信息，实现疫苗可追溯"
     scopeNote := "第10条第2款以国务院药品监督管理部门会同国务院卫生健康主管部门作失败关闭门控，触发制定统一的疫苗追溯标准和规范、建立全国疫苗电子追溯协同平台、整合全过程追溯信息并实现疫苗可追溯的并列羁束义务；追溯标准与整合范围为开放概念与转致由外部核定，不臆造技术规范内容。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国务院药品监督管理部门会同国务院卫生健康主管部门", "制定统一的疫苗追溯标准和规范", "建立全国疫苗电子追溯协同平台", "整合疫苗生产、流通和预防接种全过程追溯信息，实现疫苗可追溯"] },
   fun stateCouncilDrugAdministrationJointlyWithHealthAuthorityCase unifiedStandardsAndNationalTraceabilityPlatformDuty => if stateCouncilDrugAdministrationJointlyWithHealthAuthorityCase = .established then unifiedStandardsAndNationalTraceabilityPlatformDuty else .undetermined⟩

/-- 疫苗上市许可持有人应当建立疫苗电子追溯系统，与全国疫苗电子追溯协同平台相衔接，实现生产、流通和预防接种全过程最小包装单位疫苗可追溯、可核查 -/
@[legal_model] def art10HolderTraceabilitySystemDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 10) "3"
       "疫苗上市许可持有人应当建立疫苗电子追溯系统，与全国疫苗电子追溯协同平台相衔接，实现生产、流通和预防接种全过程最小包装单位疫苗可追溯、可核查。"
     methods := [.literal, .systematic]
     conclusion := "疫苗上市许可持有人应当建立疫苗电子追溯系统，与全国疫苗电子追溯协同平台相衔接，实现生产、流通和预防接种全过程最小包装单位疫苗可追溯、可核查"
     scopeNote := "第10条第3款以疫苗上市许可持有人作失败关闭门控，触发建立疫苗电子追溯系统、与全国疫苗电子追溯协同平台相衔接并实现最小包装单位可追溯可核查的并列羁束义务；最小包装单位与可追溯可核查为开放概念由外部核定，不外推为处罚后果。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["疫苗上市许可持有人", "应当建立疫苗电子追溯系统，与全国疫苗电子追溯协同平台相衔接", "实现生产、流通和预防接种全过程最小包装单位疫苗可追溯、可核查"] },
   fun vaccineMarketingAuthorisationHolderTraceabilityCase holderTraceabilitySystemAndPlatformConnectionDuty => if vaccineMarketingAuthorisationHolderTraceabilityCase = .established then holderTraceabilitySystemAndPlatformConnectionDuty else .undetermined⟩

/-- 疾病预防控制机构、接种单位应当依法如实记录疫苗流通、预防接种等情况，并按照规定向全国疫苗电子追溯协同平台提供追溯信息 -/
@[legal_model] def art10DiseaseControlAndVaccinationUnitRecordAndProvideDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 10) "4"
       "疾病预防控制机构、接种单位应当依法如实记录疫苗流通、预防接种等情况，并按照规定向全国疫苗电子追溯协同平台提供追溯信息。"
     methods := [.literal, .systematic]
     conclusion := "疾病预防控制机构、接种单位应当依法如实记录疫苗流通、预防接种等情况，并按照规定向全国疫苗电子追溯协同平台提供追溯信息"
     scopeNote := "第10条第4款以疾病预防控制机构、接种单位作失败关闭门控，触发依法如实记录疫苗流通、预防接种等情况并按照规定向全国疫苗电子追溯协同平台提供追溯信息的并列羁束义务；记录范围与「按照规定」为转致由外部核定，不臆造记录项目或提供频次。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["疾病预防控制机构、接种单位", "应当依法如实记录疫苗流通、预防接种等情况", "并按照规定向全国疫苗电子追溯协同平台提供追溯信息"] },
   fun diseaseControlInstitutionOrVaccinationUnitCase truthfulRecordAndTraceabilityInformationProvisionDuty => if diseaseControlInstitutionOrVaccinationUnitCase = .established then truthfulRecordAndTraceabilityInformationProvisionDuty else .undetermined⟩

/-- 疫苗研制、生产、检验等过程中应当建立健全生物安全管理制度，严格控制生物安全风险，加强菌毒株等病原微生物的生物安全管理，保护操作人员和公众的健康，保证菌毒株等病原微生物用途合法、正当 -/
@[legal_model] def art11BiosafetyManagementDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 11) "1"
       "疫苗研制、生产、检验等过程中应当建立健全生物安全管理制度，严格控制生物安全风险，加强菌毒株等病原微生物的生物安全管理，保护操作人员和公众的健康，保证菌毒株等病原微生物用途合法、正当。"
     methods := [.literal, .systematic]
     conclusion := "疫苗研制、生产、检验等过程中应当建立健全生物安全管理制度，严格控制生物安全风险，加强菌毒株等病原微生物的生物安全管理，保护操作人员和公众的健康，保证菌毒株等病原微生物用途合法、正当"
     scopeNote := "第11条第1款以疫苗研制、生产、检验等过程作失败关闭门控，触发建立健全生物安全管理制度、严格控制生物安全风险、加强菌毒株等病原微生物的生物安全管理、保护操作人员和公众健康并保证用途合法正当的并列羁束义务；生物安全风险与合法正当为开放概念由外部核定，不臆造管理制度内容。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["疫苗研制、生产、检验等过程中", "应当建立健全生物安全管理制度，严格控制生物安全风险", "加强菌毒株等病原微生物的生物安全管理", "保护操作人员和公众的健康，保证菌毒株等病原微生物用途合法、正当"] },
   fun vaccineResearchProductionOrTestingProcessCase biosafetyManagementAndLawfulUseDuty => if vaccineResearchProductionOrTestingProcessCase = .established then biosafetyManagementAndLawfulUseDuty else .undetermined⟩

/-- 疫苗研制、生产、检验等使用的菌毒株和细胞株，应当明确历史、生物学特征、代次，建立详细档案，保证来源合法、清晰、可追溯；来源不明的，不得使用 -/
@[legal_model] def art11StrainHistoryAndArchiveDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 11) "2"
       "疫苗研制、生产、检验等使用的菌毒株和细胞株，应当明确历史、生物学特征、代次，建立详细档案，保证来源合法、清晰、可追溯；来源不明的，不得使用。"
     methods := [.literal, .systematic]
     conclusion := "疫苗研制、生产、检验等使用的菌毒株和细胞株，应当明确历史、生物学特征、代次，建立详细档案，保证来源合法、清晰、可追溯；来源不明的，不得使用"
     scopeNote := "第11条第2款前段以疫苗研制、生产、检验等使用菌毒株和细胞株作失败关闭门控，触发明确历史、生物学特征、代次、建立详细档案并保证来源合法清晰可追溯的并列羁束义务；同款后段「来源不明的，不得使用」另立独立禁止模型，不以本门控外推为禁止结论，来源合法清晰可追溯为开放概念由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["疫苗研制、生产、检验等使用的菌毒株和细胞株", "应当明确历史、生物学特征、代次，建立详细档案", "保证来源合法、清晰、可追溯"] },
   fun strainAndCellLineUseCase historyBiologyGenerationArchiveAndTraceableSourceDuty => if strainAndCellLineUseCase = .established then historyBiologyGenerationArchiveAndTraceableSourceDuty else .undetermined⟩

/-- 来源不明的，不得使用 -/
@[legal_model] def art11UnknownSourceUseProhibition : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 11) "2"
       "来源不明的，不得使用。"
     methods := [.literal, .systematic]
     conclusion := "来源不明的，不得使用"
     scopeNote := "第11条第2款后段「来源不明的，不得使用」为禁止规范，以来源不明作失败关闭门控、以被禁止事实成立为触发作恒等映射，不以 .not 倒置含义；来源不明的认定为开放概念由外部核定，不外推为处罚或销毁后果，与前段档案义务按规范类型分列、不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["来源不明的", "不得使用"] },
   fun unknownSourceStrainOrCellLineCase prohibitionOnUsingUnknownSourceStrainOrCellLine => if unknownSourceStrainOrCellLineCase = .established then prohibitionOnUsingUnknownSourceStrainOrCellLine else .undetermined⟩

/-- 各级人民政府及其有关部门、疾病预防控制机构、接种单位、疫苗上市许可持有人和疫苗行业协会等应当通过全国儿童预防接种日等活动定期开展疫苗安全法律、法规以及预防接种知识等的宣传教育、普及工作 -/
@[legal_model] def art12PublicEducationAndAwarenessDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 12) "1"
       "各级人民政府及其有关部门、疾病预防控制机构、接种单位、疫苗上市许可持有人和疫苗行业协会等应当通过全国儿童预防接种日等活动定期开展疫苗安全法律、法规以及预防接种知识等的宣传教育、普及工作。"
     methods := [.literal, .systematic]
     conclusion := "各级人民政府及其有关部门、疾病预防控制机构、接种单位、疫苗上市许可持有人和疫苗行业协会等应当通过全国儿童预防接种日等活动定期开展疫苗安全法律、法规以及预防接种知识等的宣传教育、普及工作"
     scopeNote := "第12条第1款以各级人民政府及其有关部门、疾病预防控制机构、接种单位、疫苗上市许可持有人和疫苗行业协会等作失败关闭门控，触发通过全国儿童预防接种日等活动定期开展疫苗安全法律法规与预防接种知识宣传教育普及工作的羁束义务；主体清单与活动形式为开放列举由外部核定，不臆造活动频次。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["各级人民政府及其有关部门、疾病预防控制机构、接种单位、疫苗上市许可持有人和疫苗行业协会等", "应当通过全国儿童预防接种日等活动定期开展疫苗安全法律、法规以及预防接种知识等的宣传教育、普及工作"] },
   fun governmentsDiseaseControlVaccinationUnitsHoldersAndIndustryAssociationsCase regularPublicEducationAndAwarenessDuty => if governmentsDiseaseControlVaccinationUnitsHoldersAndIndustryAssociationsCase = .established then regularPublicEducationAndAwarenessDuty else .undetermined⟩

/-- 新闻媒体应当开展疫苗安全法律、法规以及预防接种知识等的公益宣传，并对疫苗违法行为进行舆论监督 -/
@[legal_model] def art12MediaPublicInterestPublicityAndOversightDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 12) "2"
       "新闻媒体应当开展疫苗安全法律、法规以及预防接种知识等的公益宣传，并对疫苗违法行为进行舆论监督。"
     methods := [.literal, .systematic]
     conclusion := "新闻媒体应当开展疫苗安全法律、法规以及预防接种知识等的公益宣传，并对疫苗违法行为进行舆论监督"
     scopeNote := "第12条第2款前段以新闻媒体作失败关闭门控，触发开展疫苗安全法律法规与预防接种知识公益宣传并对疫苗违法行为进行舆论监督的并列羁束义务；公益宣传形式与舆论监督边界为开放概念由外部核定，不外推为对媒体的行政处罚或责任。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["新闻媒体", "应当开展疫苗安全法律、法规以及预防接种知识等的公益宣传", "并对疫苗违法行为进行舆论监督"] },
   fun newsMediaCase publicInterestPublicityAndOversightOfVaccineViolationsDuty => if newsMediaCase = .established then publicInterestPublicityAndOversightOfVaccineViolationsDuty else .undetermined⟩

/-- 有关疫苗的宣传报道应当全面、科学、客观、公正 -/
@[legal_model] def art12ComprehensiveScientificObjectiveFairReportingDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 12) "2"
       "有关疫苗的宣传报道应当全面、科学、客观、公正。"
     methods := [.literal, .systematic]
     conclusion := "有关疫苗的宣传报道应当全面、科学、客观、公正"
     scopeNote := "第12条第2款后段以有关疫苗的宣传报道作失败关闭门控，触发全面、科学、客观、公正的羁束性报道规范；四项标准为开放概念由外部核定，不臆造认定方法或违反后果，与同款前段公益宣传义务按报道类型分列、不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["有关疫苗的宣传报道", "应当全面、科学、客观、公正"] },
   fun vaccineRelatedNewsReportingCase comprehensiveScientificObjectiveAndFairReportingDuty => if vaccineRelatedNewsReportingCase = .established then comprehensiveScientificObjectiveAndFairReportingDuty else .undetermined⟩

/-- 疫苗行业协会应当加强行业自律，建立健全行业规范，推动行业诚信体系建设，引导和督促会员依法开展生产经营等活动 -/
@[legal_model] def art13IndustryAssociationSelfRegulationDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 13) "1"
       "疫苗行业协会应当加强行业自律，建立健全行业规范，推动行业诚信体系建设，引导和督促会员依法开展生产经营等活动。"
     methods := [.literal, .systematic]
     conclusion := "疫苗行业协会应当加强行业自律，建立健全行业规范，推动行业诚信体系建设，引导和督促会员依法开展生产经营等活动"
     scopeNote := "第13条以疫苗行业协会作失败关闭门控，触发加强行业自律、建立健全行业规范、推动行业诚信体系建设并引导和督促会员依法开展生产经营等活动的并列羁束义务；行业规范、诚信体系与会员活动为开放概念由外部核定，不外推为协会的行政处罚权。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["疫苗行业协会", "应当加强行业自律，建立健全行业规范", "推动行业诚信体系建设", "引导和督促会员依法开展生产经营等活动"] },
   fun vaccineIndustryAssociationCase selfRegulationIndustryNormsAndIntegritySystemDuty => if vaccineIndustryAssociationCase = .established then selfRegulationIndustryNormsAndIntegritySystemDuty else .undetermined⟩

/-- 国家根据疾病流行情况、人群免疫状况等因素，制定相关研制规划，安排必要资金，支持多联多价等新型疫苗的研制 -/
@[legal_model] def art14StateResearchPlanningAndFundingDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 14) "1"
       "国家根据疾病流行情况、人群免疫状况等因素，制定相关研制规划，安排必要资金，支持多联多价等新型疫苗的研制。"
     methods := [.literal, .systematic]
     conclusion := "国家根据疾病流行情况、人群免疫状况等因素，制定相关研制规划，安排必要资金，支持多联多价等新型疫苗的研制"
     scopeNote := "第14条第1款以国家根据疾病流行情况、人群免疫状况等因素作失败关闭门控，触发制定相关研制规划、安排必要资金支持多联多价等新型疫苗研制的并列羁束义务；因素与新型疫苗类型为开放列举由外部核定，必要资金为金额概念由外部核定，不折算具体金额。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国家根据疾病流行情况、人群免疫状况等因素", "制定相关研制规划，安排必要资金", "支持多联多价等新型疫苗的研制"] },
   fun diseasePrevalenceAndPopulationImmunityFactorsCase researchPlanningNecessaryFundingAndNovelVaccineSupportDuty => if diseasePrevalenceAndPopulationImmunityFactorsCase = .established then researchPlanningNecessaryFundingAndNovelVaccineSupportDuty else .undetermined⟩

/-- 国家组织疫苗上市许可持有人、科研单位、医疗卫生机构联合攻关，研制疾病预防、控制急需的疫苗 -/
@[legal_model] def art14JointResearchOnUrgentVaccinesDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 14) "2"
       "国家组织疫苗上市许可持有人、科研单位、医疗卫生机构联合攻关，研制疾病预防、控制急需的疫苗。"
     methods := [.literal, .systematic]
     conclusion := "国家组织疫苗上市许可持有人、科研单位、医疗卫生机构联合攻关，研制疾病预防、控制急需的疫苗"
     scopeNote := "第14条第2款以国家组织疫苗上市许可持有人、科研单位、医疗卫生机构联合攻关作失败关闭门控，触发研制疾病预防、控制急需疫苗的羁束义务；主体清单与急需认定为开放列举与开放概念由外部核定，不臆造攻关项目或成果归属。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国家组织疫苗上市许可持有人、科研单位、医疗卫生机构联合攻关", "研制疾病预防、控制急需的疫苗"] },
   fun stateOrganisesHoldersResearchInstitutionsAndMedicalInstitutionsCase jointResearchOnUrgentVaccinesDuty => if stateOrganisesHoldersResearchInstitutionsAndMedicalInstitutionsCase = .established then jointResearchOnUrgentVaccinesDuty else .undetermined⟩

/-- 开展疫苗临床试验，应当经国务院药品监督管理部门依法批准 -/
@[legal_model] def art16ClinicalTrialApprovalGate : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 16) "1"
       "开展疫苗临床试验，应当经国务院药品监督管理部门依法批准。"
     methods := [.literal, .systematic]
     conclusion := "开展疫苗临床试验，应当经国务院药品监督管理部门依法批准"
     scopeNote := "第16条第1款以开展疫苗临床试验作失败关闭门控，触发应当经国务院药品监督管理部门依法批准的许可审批必要条；批准未获确证（未定或明确否定）时返回未定、不越级，不外推为未经审批的处罚后果，依法批准的条件与程序为转致由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["开展疫苗临床试验", "应当经国务院药品监督管理部门依法批准"] },
   fun vaccineClinicalTrialToBeConducted approvalByStateCouncilDrugAdministrationRequired => if vaccineClinicalTrialToBeConducted = .established then approvalByStateCouncilDrugAdministrationRequired else .undetermined⟩

/-- 疫苗临床试验应当由符合国务院药品监督管理部门和国务院卫生健康主管部门规定条件的三级医疗机构或者省级以上疾病预防控制机构实施或者组织实施 -/
@[legal_model] def art16QualifiedInstitutionImplementationOrOrganisation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 16) "2"
       "疫苗临床试验应当由符合国务院药品监督管理部门和国务院卫生健康主管部门规定条件的三级医疗机构或者省级以上疾病预防控制机构实施或者组织实施。"
     methods := [.literal, .systematic]
     conclusion := "疫苗临床试验应当由符合国务院药品监督管理部门和国务院卫生健康主管部门规定条件的三级医疗机构或者省级以上疾病预防控制机构实施或者组织实施"
     scopeNote := "第16条第2款以疫苗临床试验的实施或者组织实施作失败关闭门控，触发由符合两主管部门规定条件的三级医疗机构或者省级以上疾病预防控制机构实施的 established 主导择一；规定条件为转致由外部核定，择一不建有限枚举、不臆断互斥或穷尽，与第1款批准必要条按要件分列、不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["疫苗临床试验应当由符合国务院药品监督管理部门和国务院卫生健康主管部门规定条件的三级医疗机构", "或者省级以上疾病预防控制机构实施或者组织实施"] },
   fun vaccineClinicalTrialImplementationCase qualifiedTertiaryMedicalInstitutionImplementation provincialOrHigherDiseaseControlInstitutionImplementation => if vaccineClinicalTrialImplementationCase = .established then (qualifiedTertiaryMedicalInstitutionImplementation).or (provincialOrHigherDiseaseControlInstitutionImplementation) else .undetermined⟩

/-- 疫苗临床试验申办者应当制定临床试验方案，建立临床试验安全监测与评价制度，审慎选择受试者，合理设置受试者群体和年龄组，并根据风险程度采取有效措施，保护受试者合法权益 -/
@[legal_model] def art17SponsorProtocolAndSafetyMonitoringDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 17) "1"
       "疫苗临床试验申办者应当制定临床试验方案，建立临床试验安全监测与评价制度，审慎选择受试者，合理设置受试者群体和年龄组，并根据风险程度采取有效措施，保护受试者合法权益。"
     methods := [.literal, .systematic]
     conclusion := "疫苗临床试验申办者应当制定临床试验方案，建立临床试验安全监测与评价制度，审慎选择受试者，合理设置受试者群体和年龄组，并根据风险程度采取有效措施，保护受试者合法权益"
     scopeNote := "第17条以疫苗临床试验申办者与风险程度作失败关闭门控，触发制定临床试验方案、建立临床试验安全监测与评价制度、审慎选择受试者、合理设置受试者群体和年龄组并根据风险程度采取有效措施保护受试者合法权益的并列羁束义务；风险程度、有效措施与合法权益为开放概念由外部核定，不臆造方案内容。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["疫苗临床试验申办者", "应当制定临床试验方案，建立临床试验安全监测与评价制度", "审慎选择受试者，合理设置受试者群体和年龄组", "并根据风险程度采取有效措施，保护受试者合法权益"] },
   fun clinicalTrialSponsorAndRiskDegreeCase protocolSafetyMonitoringSubjectSelectionAndProtectionDuty => if clinicalTrialSponsorAndRiskDegreeCase = .established then protocolSafetyMonitoringSubjectSelectionAndProtectionDuty else .undetermined⟩

/-- 开展疫苗临床试验，应当取得受试者的书面知情同意；受试者为无民事行为能力人的，应当取得其监护人的书面知情同意；受试者为限制民事行为能力人的，应当取得本人及其监护人的书面知情同意 -/
@[legal_model] def art18SubjectWrittenInformedConsentDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 18) "1"
       "开展疫苗临床试验，应当取得受试者的书面知情同意；受试者为无民事行为能力人的，应当取得其监护人的书面知情同意；受试者为限制民事行为能力人的，应当取得本人及其监护人的书面知情同意。"
     methods := [.literal, .systematic]
     conclusion := "开展疫苗临床试验，应当取得受试者的书面知情同意；受试者为无民事行为能力人的，应当取得其监护人的书面知情同意；受试者为限制民事行为能力人的，应当取得本人及其监护人的书面知情同意"
     scopeNote := "第18条第一分支以开展疫苗临床试验且受试者具备完全民事行为能力作失败关闭门控，触发取得受试者书面知情同意的羁束必要条；与无民事行为能力人、限制民事行为能力人两分支按主体类型分列、不互推，民事行为能力认定转致由外部核定，不外推为未取得同意的试验效力或处罚。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["开展疫苗临床试验", "应当取得受试者的书面知情同意"] },
   fun clinicalTrialWithSubjectOfFullCapacityCase writtenInformedConsentOfSubjectRequired => if clinicalTrialWithSubjectOfFullCapacityCase = .established then writtenInformedConsentOfSubjectRequired else .undetermined⟩

/-- 开展疫苗临床试验，应当取得受试者的书面知情同意；受试者为无民事行为能力人的，应当取得其监护人的书面知情同意；受试者为限制民事行为能力人的，应当取得本人及其监护人的书面知情同意 -/
@[legal_model] def art18GuardianConsentForIncapacitatedSubject : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 18) "1"
       "开展疫苗临床试验，应当取得受试者的书面知情同意；受试者为无民事行为能力人的，应当取得其监护人的书面知情同意；受试者为限制民事行为能力人的，应当取得本人及其监护人的书面知情同意。"
     methods := [.literal, .systematic]
     conclusion := "开展疫苗临床试验，应当取得受试者的书面知情同意；受试者为无民事行为能力人的，应当取得其监护人的书面知情同意；受试者为限制民事行为能力人的，应当取得本人及其监护人的书面知情同意"
     scopeNote := "第18条第二分支以受试者为无民事行为能力人作失败关闭门控，触发取得其监护人书面知情同意的羁束必要条；监护人范围与无民事行为能力认定转致由外部核定，不与受试者本人同意分支互推，同意未获确证时返回未定、不越级。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["受试者为无民事行为能力人的", "应当取得其监护人的书面知情同意"] },
   fun clinicalTrialWithSubjectWithoutCapacityCase writtenInformedConsentOfGuardianRequired => if clinicalTrialWithSubjectWithoutCapacityCase = .established then writtenInformedConsentOfGuardianRequired else .undetermined⟩

/-- 开展疫苗临床试验，应当取得受试者的书面知情同意；受试者为无民事行为能力人的，应当取得其监护人的书面知情同意；受试者为限制民事行为能力人的，应当取得本人及其监护人的书面知情同意 -/
@[legal_model] def art18SubjectAndGuardianConsentForLimitedCapacitySubject : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 18) "1"
       "开展疫苗临床试验，应当取得受试者的书面知情同意；受试者为无民事行为能力人的，应当取得其监护人的书面知情同意；受试者为限制民事行为能力人的，应当取得本人及其监护人的书面知情同意。"
     methods := [.literal, .systematic]
     conclusion := "开展疫苗临床试验，应当取得受试者的书面知情同意；受试者为无民事行为能力人的，应当取得其监护人的书面知情同意；受试者为限制民事行为能力人的，应当取得本人及其监护人的书面知情同意"
     scopeNote := "第18条第三分支以受试者为限制民事行为能力人作失败关闭门控，触发取得本人及其监护人书面知情同意两项并列羁束必要条；合取由 negated 主导、任一项未获确证时该分支必要条返回未定、不越级，本人同意与监护人同意按主体分列、不互推，限制民事行为能力认定转致由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["受试者为限制民事行为能力人的", "应当取得本人及其监护人的书面知情同意"] },
   fun clinicalTrialWithSubjectOfLimitedCapacityCase writtenInformedConsentOfSubject writtenInformedConsentOfGuardian => (if clinicalTrialWithSubjectOfLimitedCapacityCase = .established then writtenInformedConsentOfSubject else .undetermined).and (if clinicalTrialWithSubjectOfLimitedCapacityCase = .established then writtenInformedConsentOfGuardian else .undetermined)⟩

/-- 在中国境内上市的疫苗应当经国务院药品监督管理部门批准，取得药品注册证书；申请疫苗注册，应当提供真实、充分、可靠的数据、资料和样品 -/
@[legal_model] def art19MarketingApprovalAndRegistrationCertificateGate : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 19) "1"
       "在中国境内上市的疫苗应当经国务院药品监督管理部门批准，取得药品注册证书；申请疫苗注册，应当提供真实、充分、可靠的数据、资料和样品。"
     methods := [.literal, .systematic]
     conclusion := "在中国境内上市的疫苗应当经国务院药品监督管理部门批准，取得药品注册证书；申请疫苗注册，应当提供真实、充分、可靠的数据、资料和样品"
     scopeNote := "第19条第1款以在中国境内上市的疫苗与申请疫苗注册提供真实充分可靠的数据资料和样品两项合取作失败关闭门控，触发应当经国务院药品监督管理部门批准并取得药品注册证书的许可审批必要条；批准或材料未获确证时返回未定、不越级，数据资料样品范围为开放概念由外部核定，不外推为未获批上市的处罚后果。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["在中国境内上市的疫苗", "应当经国务院药品监督管理部门批准，取得药品注册证书", "申请疫苗注册，应当提供真实、充分、可靠的数据、资料和样品"] },
   fun vaccineToBeMarketedInChina truthfulSufficientReliableDataMaterialsAndSamplesProvided approvalByStateCouncilDrugAdministrationAndRegistrationCertificateRequired => if (vaccineToBeMarketedInChina).and (truthfulSufficientReliableDataMaterialsAndSamplesProvided) = .established then approvalByStateCouncilDrugAdministrationAndRegistrationCertificateRequired else .undetermined⟩

/-- 对疾病预防、控制急需的疫苗和创新疫苗，国务院药品监督管理部门应当予以优先审评审批 -/
@[legal_model] def art19PriorityReviewForUrgentOrInnovativeVaccines : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 19) "2"
       "对疾病预防、控制急需的疫苗和创新疫苗，国务院药品监督管理部门应当予以优先审评审批。"
     methods := [.literal, .systematic]
     conclusion := "对疾病预防、控制急需的疫苗和创新疫苗，国务院药品监督管理部门应当予以优先审评审批"
     scopeNote := "第19条第2款以疾病预防、控制急需的疫苗或者创新疫苗作 established 主导择一门控，触发国务院药品监督管理部门应当予以优先审评审批的羁束义务；急需与创新为开放概念由外部核定，择一不建有限枚举、不臆断互斥，优先审评审批程序为转致由外部核定，不外推为批准结论。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["对疾病预防、控制急需的疫苗和创新疫苗", "国务院药品监督管理部门应当予以优先审评审批"] },
   fun vaccineUrgentForDiseasePreventionOrControl innovativeVaccine priorityReviewAndApprovalDuty => if (vaccineUrgentForDiseasePreventionOrControl).or (innovativeVaccine) = .established then priorityReviewAndApprovalDuty else .undetermined⟩

/-- 应对重大突发公共卫生事件急需的疫苗或者国务院卫生健康主管部门认定急需的其他疫苗，经评估获益大于风险的，国务院药品监督管理部门可以附条件批准疫苗注册申请 -/
@[legal_model] def art20ConditionalApprovalAuthorisation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 20) "1"
       "应对重大突发公共卫生事件急需的疫苗或者国务院卫生健康主管部门认定急需的其他疫苗，经评估获益大于风险的，国务院药品监督管理部门可以附条件批准疫苗注册申请。"
     methods := [.literal, .systematic]
     conclusion := "应对重大突发公共卫生事件急需的疫苗或者国务院卫生健康主管部门认定急需的其他疫苗，经评估获益大于风险的，国务院药品监督管理部门可以附条件批准疫苗注册申请"
     scopeNote := "第20条第1款以应对重大突发公共卫生事件急需的疫苗或者国务院卫生健康主管部门认定急需的其他疫苗（established 主导择一）与经评估获益大于风险两项合取作失败关闭门控，触发国务院药品监督管理部门可以附条件批准疫苗注册申请的裁量授权；授权不编码为羁束义务，获益大于风险评估为开放概念由外部核定，不臆造附条件内容或批准后果。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["应对重大突发公共卫生事件急需的疫苗或者国务院卫生健康主管部门认定急需的其他疫苗", "经评估获益大于风险的", "国务院药品监督管理部门可以附条件批准疫苗注册申请"] },
   fun vaccineUrgentForMajorPublicHealthEmergency otherUrgentVaccineRecognisedByHealthAuthority benefitGreaterThanRiskAssessment mayConditionallyApproveVaccineRegistrationApplication => if ((vaccineUrgentForMajorPublicHealthEmergency).or (otherUrgentVaccineRecognisedByHealthAuthority)).and (benefitGreaterThanRiskAssessment) = .established then mayConditionallyApproveVaccineRegistrationApplication else .undetermined⟩

/-- 出现特别重大突发公共卫生事件或者其他严重威胁公众健康的紧急事件，国务院卫生健康主管部门根据传染病预防、控制需要提出紧急使用疫苗的建议，经国务院药品监督管理部门组织论证同意后可以在一定范围和期限内紧急使用 -/
@[legal_model] def art20EmergencyUseAuthorisation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 20) "2"
       "出现特别重大突发公共卫生事件或者其他严重威胁公众健康的紧急事件，国务院卫生健康主管部门根据传染病预防、控制需要提出紧急使用疫苗的建议，经国务院药品监督管理部门组织论证同意后可以在一定范围和期限内紧急使用。"
     methods := [.literal, .systematic]
     conclusion := "出现特别重大突发公共卫生事件或者其他严重威胁公众健康的紧急事件，国务院卫生健康主管部门根据传染病预防、控制需要提出紧急使用疫苗的建议，经国务院药品监督管理部门组织论证同意后可以在一定范围和期限内紧急使用"
     scopeNote := "第20条第2款以出现特别重大突发公共卫生事件或者其他严重威胁公众健康的紧急事件、国务院卫生健康主管部门提出紧急使用疫苗建议与经国务院药品监督管理部门组织论证同意三项合取作失败关闭门控，触发可以在一定范围和期限内紧急使用的裁量授权；授权不编码为羁束义务，一定范围和期限为外部核定的范围与期限措辞并衔接 CnLaw.Kernel.TimePeriod，不以裸 Nat 表达日期，不臆造具体范围或天数。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["出现特别重大突发公共卫生事件或者其他严重威胁公众健康的紧急事件", "国务院卫生健康主管部门根据传染病预防、控制需要提出紧急使用疫苗的建议", "经国务院药品监督管理部门组织论证同意后", "可以在一定范围和期限内紧急使用"] },
   fun extraordinaryPublicHealthEmergencyOrSeriousThreatToPublicHealth healthAuthorityEmergencyUseRecommendationBasedOnInfectiousDiseaseControlNeeds drugAdministrationOrganisedDemonstrationConsent mayEmergencyUseWithinScopeAndPeriod => if ((extraordinaryPublicHealthEmergencyOrSeriousThreatToPublicHealth).and (healthAuthorityEmergencyUseRecommendationBasedOnInfectiousDiseaseControlNeeds)).and (drugAdministrationOrganisedDemonstrationConsent) = .established then mayEmergencyUseWithinScopeAndPeriod else .undetermined⟩

/-- 国务院药品监督管理部门在批准疫苗注册申请时，对疫苗的生产工艺、质量控制标准和说明书、标签予以核准 -/
@[legal_model] def art21ApprovalOfProcessQualityStandardAndLabel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 21) "1"
       "国务院药品监督管理部门在批准疫苗注册申请时，对疫苗的生产工艺、质量控制标准和说明书、标签予以核准。"
     methods := [.literal, .systematic]
     conclusion := "国务院药品监督管理部门在批准疫苗注册申请时，对疫苗的生产工艺、质量控制标准和说明书、标签予以核准"
     scopeNote := "第21条第1款以国务院药品监督管理部门批准疫苗注册申请作失败关闭门控，触发对疫苗的生产工艺、质量控制标准和说明书、标签予以核准的羁束义务；核准内容与范围为开放概念由外部核定，不外推为批准或不予批准的结论。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国务院药品监督管理部门在批准疫苗注册申请时", "对疫苗的生产工艺、质量控制标准和说明书、标签予以核准"] },
   fun approvalOfVaccineRegistrationApplicationCase approvalOfManufacturingProcessQualityStandardAndLabelDuty => if approvalOfVaccineRegistrationApplicationCase = .established then approvalOfManufacturingProcessQualityStandardAndLabelDuty else .undetermined⟩

/-- 国务院药品监督管理部门应当在其网站上及时公布疫苗说明书、标签内容 -/
@[legal_model] def art21WebsitePublicationOfLabelDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 21) "2"
       "国务院药品监督管理部门应当在其网站上及时公布疫苗说明书、标签内容。"
     methods := [.literal, .systematic]
     conclusion := "国务院药品监督管理部门应当在其网站上及时公布疫苗说明书、标签内容"
     scopeNote := "第21条第2款以批准疫苗注册申请作失败关闭门控，触发国务院药品监督管理部门应当在其网站上及时公布疫苗说明书、标签内容的羁束义务；及时为开放概念与期限措辞由外部核定并衔接 CnLaw.Kernel.TimePeriod，不以裸 Nat 表达日期，不臆造公布形式或频次。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国务院药品监督管理部门", "应当在其网站上及时公布疫苗说明书、标签内容"] },
   fun approvalOfVaccineRegistrationApplicationCase timelyWebsitePublicationOfInstructionsAndLabelDuty => if approvalOfVaccineRegistrationApplicationCase = .established then timelyWebsitePublicationOfInstructionsAndLabelDuty else .undetermined⟩

/-- 从事疫苗生产活动，应当经省级以上人民政府药品监督管理部门批准，取得药品生产许可证 -/
@[legal_model] def art22ProductionLicenceApprovalGate : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 22) "2"
       "从事疫苗生产活动，应当经省级以上人民政府药品监督管理部门批准，取得药品生产许可证。"
     methods := [.literal, .systematic]
     conclusion := "从事疫苗生产活动，应当经省级以上人民政府药品监督管理部门批准，取得药品生产许可证"
     scopeNote := "第22条第2款以从事疫苗生产活动与经省级以上人民政府药品监督管理部门批准两项合取作失败关闭门控，触发取得药品生产许可证的许可审批必要条；批准未获确证时返回未定、不越级，不外推为无证生产的处罚后果，审批层级与条件为转致由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["从事疫苗生产活动", "应当经省级以上人民政府药品监督管理部门批准，取得药品生产许可证"] },
   fun engagingInVaccineProduction approvalByProvincialOrHigherDrugAdministration drugProductionLicenceRequired => if (engagingInVaccineProduction).and (approvalByProvincialOrHigherDrugAdministration) = .established then drugProductionLicenceRequired else .undetermined⟩

/-- 从事疫苗生产活动，除符合《中华人民共和国药品管理法》规定的从事药品生产活动的条件外，还应当具备下列条件：（一）具备适度规模和足够的产能储备；（二）具有保证生物安全的制度和设施、设备；（三）符合疾病预防、控制需要 -/
@[legal_model] def art22AdditionalProductionConditions : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 22) "3"
       "从事疫苗生产活动，除符合《中华人民共和国药品管理法》规定的从事药品生产活动的条件外，还应当具备下列条件：（一）具备适度规模和足够的产能储备；（二）具有保证生物安全的制度和设施、设备；（三）符合疾病预防、控制需要。"
     methods := [.literal, .systematic]
     conclusion := "从事疫苗生产活动，除符合《中华人民共和国药品管理法》规定的从事药品生产活动的条件外，还应当具备下列条件：（一）具备适度规模和足够的产能储备；（二）具有保证生物安全的制度和设施、设备；（三）符合疾病预防、控制需要"
     scopeNote := "第22条第3款以从事疫苗生产活动与符合药品管理法规定的从事药品生产活动的条件两项合取作失败关闭门控，触发还应当具备适度规模和足够的产能储备、具有保证生物安全的制度和设施设备、符合疾病预防控制需要三项法定条件的羁束必要条；药品管理法规定的条件为转致由外部核定，三项条件作开放列举由外部核定、不建有限枚举、不臆断穷尽，产能储备与疾病预防控制需要为开放概念由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["从事疫苗生产活动", "除符合《中华人民共和国药品管理法》规定的从事药品生产活动的条件外", "还应当具备下列条件：（一）具备适度规模和足够的产能储备；（二）具有保证生物安全的制度和设施、设备；（三）符合疾病预防、控制需要"] },
   fun engagingInVaccineProduction drugLawProductionConditionsSatisfied additionalThreeStatutoryConditionsRequired => if (engagingInVaccineProduction).and (drugLawProductionConditionsSatisfied) = .established then additionalThreeStatutoryConditionsRequired else .undetermined⟩

/-- 疫苗上市许可持有人应当具备疫苗生产能力；超出疫苗生产能力确需委托生产的，应当经国务院药品监督管理部门批准。接受委托生产的，应当遵守本法规定和国家有关规定，保证疫苗质量 -/
@[legal_model] def art22EntrustedProductionApprovalAndCompliance : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 22) "4"
       "疫苗上市许可持有人应当具备疫苗生产能力；超出疫苗生产能力确需委托生产的，应当经国务院药品监督管理部门批准。接受委托生产的，应当遵守本法规定和国家有关规定，保证疫苗质量。"
     methods := [.literal, .systematic]
     conclusion := "疫苗上市许可持有人应当具备疫苗生产能力；超出疫苗生产能力确需委托生产的，应当经国务院药品监督管理部门批准。接受委托生产的，应当遵守本法规定和国家有关规定，保证疫苗质量"
     scopeNote := "第22条第4款按二分量逐分量锁死：持有人超出疫苗生产能力确需委托生产门控独立触发应当经国务院药品监督管理部门批准的许可审批必要条；接受委托生产门控独立触发应当遵守本法规定和国家有关规定并保证疫苗质量的羁束义务。批准未获确证时第一分量返回未定、不越级，国家有关规定为转致由外部核定，二分量不互推，不外推为委托生产的效力或处罚。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["疫苗上市许可持有人应当具备疫苗生产能力", "超出疫苗生产能力确需委托生产的", "应当经国务院药品监督管理部门批准", "接受委托生产的，应当遵守本法规定和国家有关规定，保证疫苗质量"] },
   fun holderProductionCapacityExceededAndEntrustedProductionNecessaryCase acceptingEntrustedProductionCase approvalByStateCouncilDrugAdministrationRequired acceptingPartyComplianceAndQualityAssuranceDuty => (if holderProductionCapacityExceededAndEntrustedProductionNecessaryCase = .established then approvalByStateCouncilDrugAdministrationRequired else .undetermined, if acceptingEntrustedProductionCase = .established then acceptingPartyComplianceAndQualityAssuranceDuty else .undetermined)⟩

/-- 疫苗上市许可持有人的法定代表人、主要负责人应当具有良好的信用记录，生产管理负责人、质量管理负责人、质量受权人等关键岗位人员应当具有相关专业背景和从业经历 -/
@[legal_model] def art23KeyPersonnelQualificationDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 23) "1"
       "疫苗上市许可持有人的法定代表人、主要负责人应当具有良好的信用记录，生产管理负责人、质量管理负责人、质量受权人等关键岗位人员应当具有相关专业背景和从业经历。"
     methods := [.literal, .systematic]
     conclusion := "疫苗上市许可持有人的法定代表人、主要负责人应当具有良好的信用记录，生产管理负责人、质量管理负责人、质量受权人等关键岗位人员应当具有相关专业背景和从业经历"
     scopeNote := "第23条第1款以疫苗上市许可持有人的法定代表人、主要负责人与生产管理负责人、质量管理负责人、质量受权人等关键岗位人员作失败关闭门控，触发良好信用记录与相关专业背景和从业经历的羁束性任职要求；关键岗位人员清单、良好信用记录与专业背景为开放概念由外部核定，不臆造资格标准或审查程序。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["疫苗上市许可持有人的法定代表人、主要负责人", "应当具有良好的信用记录", "生产管理负责人、质量管理负责人、质量受权人等关键岗位人员", "应当具有相关专业背景和从业经历"] },
   fun holderKeyPersonnelCase creditRecordAndProfessionalBackgroundDuty => if holderKeyPersonnelCase = .established then creditRecordAndProfessionalBackgroundDuty else .undetermined⟩

/-- 疫苗上市许可持有人应当加强对前款规定人员的培训和考核，及时将其任职和变更情况向省、自治区、直辖市人民政府药品监督管理部门报告 -/
@[legal_model] def art23TrainingAssessmentAndChangeReportingDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 23) "2"
       "疫苗上市许可持有人应当加强对前款规定人员的培训和考核，及时将其任职和变更情况向省、自治区、直辖市人民政府药品监督管理部门报告。"
     methods := [.literal, .systematic]
     conclusion := "疫苗上市许可持有人应当加强对前款规定人员的培训和考核，及时将其任职和变更情况向省、自治区、直辖市人民政府药品监督管理部门报告"
     scopeNote := "第23条第2款以疫苗上市许可持有人对前款规定人员作失败关闭门控，触发加强培训和考核并及时将任职和变更情况向省、自治区、直辖市人民政府药品监督管理部门报告的并列羁束义务；及时为开放概念与期限措辞由外部核定并衔接 CnLaw.Kernel.TimePeriod，不以裸 Nat 表达日期，报告形式与内容为转致由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["疫苗上市许可持有人", "应当加强对前款规定人员的培训和考核", "及时将其任职和变更情况向省、自治区、直辖市人民政府药品监督管理部门报告"] },
   fun holderKeyPersonnelTrainingAndChangeCase trainingAssessmentAndChangeReportingDuty => if holderKeyPersonnelTrainingAndChangeCase = .established then trainingAssessmentAndChangeReportingDuty else .undetermined⟩

/-- 疫苗应当按照经核准的生产工艺和质量控制标准进行生产和检验，生产全过程应当符合药品生产质量管理规范的要求 -/
@[legal_model] def art24ProductionAndInspectionAccordingToApprovedProcessDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 24) "1"
       "疫苗应当按照经核准的生产工艺和质量控制标准进行生产和检验，生产全过程应当符合药品生产质量管理规范的要求。"
     methods := [.literal, .systematic]
     conclusion := "疫苗应当按照经核准的生产工艺和质量控制标准进行生产和检验，生产全过程应当符合药品生产质量管理规范的要求"
     scopeNote := "第24条第1款以疫苗生产和检验作失败关闭门控，触发按照经核准的生产工艺和质量控制标准进行生产检验、生产全过程符合药品生产质量管理规范要求的并列羁束义务；经核准的生产工艺、质量控制标准与药品生产质量管理规范为转致与开放概念由外部核定，不臆造规范内容。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["疫苗应当按照经核准的生产工艺和质量控制标准进行生产和检验", "生产全过程应当符合药品生产质量管理规范的要求"] },
   fun vaccineProductionAndInspectionCase approvedProcessQualityStandardAndGmpComplianceDuty => if vaccineProductionAndInspectionCase = .established then approvedProcessQualityStandardAndGmpComplianceDuty else .undetermined⟩

/-- 疫苗上市许可持有人应当按照规定对疫苗生产全过程和疫苗质量进行审核、检验 -/
@[legal_model] def art24HolderReviewAndInspectionDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 24) "2"
       "疫苗上市许可持有人应当按照规定对疫苗生产全过程和疫苗质量进行审核、检验。"
     methods := [.literal, .systematic]
     conclusion := "疫苗上市许可持有人应当按照规定对疫苗生产全过程和疫苗质量进行审核、检验"
     scopeNote := "第24条第2款以疫苗上市许可持有人对疫苗生产全过程和疫苗质量作失败关闭门控，触发按照规定进行审核、检验的羁束义务；「按照规定」为转致由外部核定，审核检验的项目与频次为开放概念由外部核定，不外推为批签发结论。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["疫苗上市许可持有人", "应当按照规定对疫苗生产全过程和疫苗质量进行审核、检验"] },
   fun holderProductionProcessAndVaccineQualityCase reviewAndInspectionAccordingToRulesDuty => if holderProductionProcessAndVaccineQualityCase = .established then reviewAndInspectionAccordingToRulesDuty else .undetermined⟩

/-- 疫苗上市许可持有人应当建立完整的生产质量管理体系，持续加强偏差管理，采用信息化手段如实记录生产、检验过程中形成的所有数据，确保生产全过程持续符合法定要求 -/
@[legal_model] def art25ProductionQualityManagementSystemAndDataRecordDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_069", "2019-12-01"⟩ (.ordinary 25) "1"
       "疫苗上市许可持有人应当建立完整的生产质量管理体系，持续加强偏差管理，采用信息化手段如实记录生产、检验过程中形成的所有数据，确保生产全过程持续符合法定要求。"
     methods := [.literal, .systematic]
     conclusion := "疫苗上市许可持有人应当建立完整的生产质量管理体系，持续加强偏差管理，采用信息化手段如实记录生产、检验过程中形成的所有数据，确保生产全过程持续符合法定要求"
     scopeNote := "第25条以疫苗上市许可持有人生产质量管理体系作失败关闭门控，触发建立完整的生产质量管理体系、持续加强偏差管理、采用信息化手段如实记录生产检验过程中形成的所有数据并确保生产全过程持续符合法定要求的并列羁束义务；偏差管理、信息化手段与法定要求为开放概念与转致由外部核定，不臆造数据项目或保存期限。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["疫苗上市许可持有人", "应当建立完整的生产质量管理体系，持续加强偏差管理", "采用信息化手段如实记录生产、检验过程中形成的所有数据", "确保生产全过程持续符合法定要求"] },
   fun holderProductionQualityManagementCase completeQualitySystemDeviationManagementAndTruthfulDataRecordDuty => if holderProductionQualityManagementCase = .established then completeQualitySystemDeviationManagementAndTruthfulDataRecordDuty else .undetermined⟩

theorem art2_scope_and_referral_to_other_laws_states :
    art2ScopeAndReferralToOtherLaws.expected .established .established = .established ∧
    art2ScopeAndReferralToOtherLaws.expected .established .negated = .negated ∧
    art2ScopeAndReferralToOtherLaws.expected .established .undetermined = .undetermined := by decide

theorem art2_scope_and_referral_to_other_laws_established_iff (vaccineActivitiesWithinChina : FactStatus) (mattersNotProvidedByThisLawReferToDrugAndInfectiousDiseaseLaws : FactStatus) :
    art2ScopeAndReferralToOtherLaws.expected vaccineActivitiesWithinChina mattersNotProvidedByThisLawReferToDrugAndInfectiousDiseaseLaws = .established ↔ (vaccineActivitiesWithinChina = .established ∧ mattersNotProvidedByThisLawReferToDrugAndInfectiousDiseaseLaws = .established) := by
  cases vaccineActivitiesWithinChina <;> cases mattersNotProvidedByThisLawReferToDrugAndInfectiousDiseaseLaws <;> decide

theorem art2_scope_and_referral_to_other_laws_negated_iff (vaccineActivitiesWithinChina : FactStatus) (mattersNotProvidedByThisLawReferToDrugAndInfectiousDiseaseLaws : FactStatus) :
    art2ScopeAndReferralToOtherLaws.expected vaccineActivitiesWithinChina mattersNotProvidedByThisLawReferToDrugAndInfectiousDiseaseLaws = .negated ↔ (vaccineActivitiesWithinChina = .established ∧ mattersNotProvidedByThisLawReferToDrugAndInfectiousDiseaseLaws = .negated) := by
  cases vaccineActivitiesWithinChina <;> cases mattersNotProvidedByThisLawReferToDrugAndInfectiousDiseaseLaws <;> decide

theorem art2_scope_and_referral_to_other_laws_gate_undetermined_witness :
    art2ScopeAndReferralToOtherLaws.expected .undetermined .established = .undetermined := by decide

theorem art2_scope_and_referral_to_other_laws_provision_article : art2ScopeAndReferralToOtherLaws.provision.article = .ordinary 2 := by decide

theorem art2_vaccine_definition_and_classification_states :
    art2VaccineDefinitionAndClassification.expected .established .established = .established ∧
    art2VaccineDefinitionAndClassification.expected .established .negated = .negated ∧
    art2VaccineDefinitionAndClassification.expected .established .undetermined = .undetermined := by decide

theorem art2_vaccine_definition_and_classification_established_iff (prophylacticBiologicalProductForHumanImmunisation : FactStatus) (vaccineIncludesImmunisationProgrammeAndNonProgrammeVaccines : FactStatus) :
    art2VaccineDefinitionAndClassification.expected prophylacticBiologicalProductForHumanImmunisation vaccineIncludesImmunisationProgrammeAndNonProgrammeVaccines = .established ↔ (prophylacticBiologicalProductForHumanImmunisation = .established ∧ vaccineIncludesImmunisationProgrammeAndNonProgrammeVaccines = .established) := by
  cases prophylacticBiologicalProductForHumanImmunisation <;> cases vaccineIncludesImmunisationProgrammeAndNonProgrammeVaccines <;> decide

theorem art2_vaccine_definition_and_classification_negated_iff (prophylacticBiologicalProductForHumanImmunisation : FactStatus) (vaccineIncludesImmunisationProgrammeAndNonProgrammeVaccines : FactStatus) :
    art2VaccineDefinitionAndClassification.expected prophylacticBiologicalProductForHumanImmunisation vaccineIncludesImmunisationProgrammeAndNonProgrammeVaccines = .negated ↔ (prophylacticBiologicalProductForHumanImmunisation = .established ∧ vaccineIncludesImmunisationProgrammeAndNonProgrammeVaccines = .negated) := by
  cases prophylacticBiologicalProductForHumanImmunisation <;> cases vaccineIncludesImmunisationProgrammeAndNonProgrammeVaccines <;> decide

theorem art2_vaccine_definition_and_classification_gate_undetermined_witness :
    art2VaccineDefinitionAndClassification.expected .undetermined .established = .undetermined := by decide

theorem art2_vaccine_definition_and_classification_provision_article : art2VaccineDefinitionAndClassification.provision.article = .ordinary 2 := by decide

theorem art5_holder_whole_lifecycle_quality_management_duty_states :
    art5HolderWholeLifecycleQualityManagementDuty.expected .established .established = .established ∧
    art5HolderWholeLifecycleQualityManagementDuty.expected .established .negated = .negated ∧
    art5HolderWholeLifecycleQualityManagementDuty.expected .established .undetermined = .undetermined := by decide

theorem art5_holder_whole_lifecycle_quality_management_duty_established_iff (vaccineMarketingAuthorisationHolderCase : FactStatus) (wholeLifecycleQualityManagementAndResponsibilityDuty : FactStatus) :
    art5HolderWholeLifecycleQualityManagementDuty.expected vaccineMarketingAuthorisationHolderCase wholeLifecycleQualityManagementAndResponsibilityDuty = .established ↔ (vaccineMarketingAuthorisationHolderCase = .established ∧ wholeLifecycleQualityManagementAndResponsibilityDuty = .established) := by
  cases vaccineMarketingAuthorisationHolderCase <;> cases wholeLifecycleQualityManagementAndResponsibilityDuty <;> decide

theorem art5_holder_whole_lifecycle_quality_management_duty_negated_iff (vaccineMarketingAuthorisationHolderCase : FactStatus) (wholeLifecycleQualityManagementAndResponsibilityDuty : FactStatus) :
    art5HolderWholeLifecycleQualityManagementDuty.expected vaccineMarketingAuthorisationHolderCase wholeLifecycleQualityManagementAndResponsibilityDuty = .negated ↔ (vaccineMarketingAuthorisationHolderCase = .established ∧ wholeLifecycleQualityManagementAndResponsibilityDuty = .negated) := by
  cases vaccineMarketingAuthorisationHolderCase <;> cases wholeLifecycleQualityManagementAndResponsibilityDuty <;> decide

theorem art5_holder_whole_lifecycle_quality_management_duty_gate_undetermined_witness :
    art5HolderWholeLifecycleQualityManagementDuty.expected .undetermined .established = .undetermined := by decide

theorem art5_holder_whole_lifecycle_quality_management_duty_provision_article : art5HolderWholeLifecycleQualityManagementDuty.provision.article = .ordinary 5 := by decide

theorem art5_process_information_truthfulness_and_traceability_duty_states :
    art5ProcessInformationTruthfulnessAndTraceabilityDuty.expected .established .established = .established ∧
    art5ProcessInformationTruthfulnessAndTraceabilityDuty.expected .established .negated = .negated ∧
    art5ProcessInformationTruthfulnessAndTraceabilityDuty.expected .established .undetermined = .undetermined := by decide

theorem art5_process_information_truthfulness_and_traceability_duty_established_iff (entitiesEngagedInVaccineResearchProductionDistributionOrVaccination : FactStatus) (lawComplianceAndTruthfulAccurateCompleteTraceableInformationDuty : FactStatus) :
    art5ProcessInformationTruthfulnessAndTraceabilityDuty.expected entitiesEngagedInVaccineResearchProductionDistributionOrVaccination lawComplianceAndTruthfulAccurateCompleteTraceableInformationDuty = .established ↔ (entitiesEngagedInVaccineResearchProductionDistributionOrVaccination = .established ∧ lawComplianceAndTruthfulAccurateCompleteTraceableInformationDuty = .established) := by
  cases entitiesEngagedInVaccineResearchProductionDistributionOrVaccination <;> cases lawComplianceAndTruthfulAccurateCompleteTraceableInformationDuty <;> decide

theorem art5_process_information_truthfulness_and_traceability_duty_negated_iff (entitiesEngagedInVaccineResearchProductionDistributionOrVaccination : FactStatus) (lawComplianceAndTruthfulAccurateCompleteTraceableInformationDuty : FactStatus) :
    art5ProcessInformationTruthfulnessAndTraceabilityDuty.expected entitiesEngagedInVaccineResearchProductionDistributionOrVaccination lawComplianceAndTruthfulAccurateCompleteTraceableInformationDuty = .negated ↔ (entitiesEngagedInVaccineResearchProductionDistributionOrVaccination = .established ∧ lawComplianceAndTruthfulAccurateCompleteTraceableInformationDuty = .negated) := by
  cases entitiesEngagedInVaccineResearchProductionDistributionOrVaccination <;> cases lawComplianceAndTruthfulAccurateCompleteTraceableInformationDuty <;> decide

theorem art5_process_information_truthfulness_and_traceability_duty_gate_undetermined_witness :
    art5ProcessInformationTruthfulnessAndTraceabilityDuty.expected .undetermined .established = .undetermined := by decide

theorem art5_process_information_truthfulness_and_traceability_duty_provision_article : art5ProcessInformationTruthfulnessAndTraceabilityDuty.provision.article = .ordinary 5 := by decide

theorem art6_resident_right_to_immunisation_programme_vaccination_states :
    art6ResidentRightToImmunisationProgrammeVaccination.expected .established .established = .established ∧
    art6ResidentRightToImmunisationProgrammeVaccination.expected .established .negated = .negated ∧
    art6ResidentRightToImmunisationProgrammeVaccination.expected .established .undetermined = .undetermined := by decide

theorem art6_resident_right_to_immunisation_programme_vaccination_established_iff (residentWithinChinaCase : FactStatus) (rightToReceiveImmunisationProgrammeVaccine : FactStatus) :
    art6ResidentRightToImmunisationProgrammeVaccination.expected residentWithinChinaCase rightToReceiveImmunisationProgrammeVaccine = .established ↔ (residentWithinChinaCase = .established ∧ rightToReceiveImmunisationProgrammeVaccine = .established) := by
  cases residentWithinChinaCase <;> cases rightToReceiveImmunisationProgrammeVaccine <;> decide

theorem art6_resident_right_to_immunisation_programme_vaccination_negated_iff (residentWithinChinaCase : FactStatus) (rightToReceiveImmunisationProgrammeVaccine : FactStatus) :
    art6ResidentRightToImmunisationProgrammeVaccination.expected residentWithinChinaCase rightToReceiveImmunisationProgrammeVaccine = .negated ↔ (residentWithinChinaCase = .established ∧ rightToReceiveImmunisationProgrammeVaccine = .negated) := by
  cases residentWithinChinaCase <;> cases rightToReceiveImmunisationProgrammeVaccine <;> decide

theorem art6_resident_right_to_immunisation_programme_vaccination_gate_undetermined_witness :
    art6ResidentRightToImmunisationProgrammeVaccination.expected .undetermined .established = .undetermined := by decide

theorem art6_resident_right_to_immunisation_programme_vaccination_provision_article : art6ResidentRightToImmunisationProgrammeVaccination.provision.article = .ordinary 6 := by decide

theorem art6_resident_duty_to_receive_immunisation_programme_vaccination_states :
    art6ResidentDutyToReceiveImmunisationProgrammeVaccination.expected .established .established = .established ∧
    art6ResidentDutyToReceiveImmunisationProgrammeVaccination.expected .established .negated = .negated ∧
    art6ResidentDutyToReceiveImmunisationProgrammeVaccination.expected .established .undetermined = .undetermined := by decide

theorem art6_resident_duty_to_receive_immunisation_programme_vaccination_established_iff (residentWithinChinaCase : FactStatus) (dutyToReceiveImmunisationProgrammeVaccine : FactStatus) :
    art6ResidentDutyToReceiveImmunisationProgrammeVaccination.expected residentWithinChinaCase dutyToReceiveImmunisationProgrammeVaccine = .established ↔ (residentWithinChinaCase = .established ∧ dutyToReceiveImmunisationProgrammeVaccine = .established) := by
  cases residentWithinChinaCase <;> cases dutyToReceiveImmunisationProgrammeVaccine <;> decide

theorem art6_resident_duty_to_receive_immunisation_programme_vaccination_negated_iff (residentWithinChinaCase : FactStatus) (dutyToReceiveImmunisationProgrammeVaccine : FactStatus) :
    art6ResidentDutyToReceiveImmunisationProgrammeVaccination.expected residentWithinChinaCase dutyToReceiveImmunisationProgrammeVaccine = .negated ↔ (residentWithinChinaCase = .established ∧ dutyToReceiveImmunisationProgrammeVaccine = .negated) := by
  cases residentWithinChinaCase <;> cases dutyToReceiveImmunisationProgrammeVaccine <;> decide

theorem art6_resident_duty_to_receive_immunisation_programme_vaccination_gate_undetermined_witness :
    art6ResidentDutyToReceiveImmunisationProgrammeVaccination.expected .undetermined .established = .undetermined := by decide

theorem art6_resident_duty_to_receive_immunisation_programme_vaccination_provision_article : art6ResidentDutyToReceiveImmunisationProgrammeVaccination.provision.article = .ordinary 6 := by decide

theorem art6_government_free_provision_duty_states :
    art6GovernmentFreeProvisionDuty.expected .established .established = .established ∧
    art6GovernmentFreeProvisionDuty.expected .established .negated = .negated ∧
    art6GovernmentFreeProvisionDuty.expected .established .undetermined = .undetermined := by decide

theorem art6_government_free_provision_duty_established_iff (governmentProvisionOfImmunisationProgrammeVaccine : FactStatus) (freeOfChargeProvisionDuty : FactStatus) :
    art6GovernmentFreeProvisionDuty.expected governmentProvisionOfImmunisationProgrammeVaccine freeOfChargeProvisionDuty = .established ↔ (governmentProvisionOfImmunisationProgrammeVaccine = .established ∧ freeOfChargeProvisionDuty = .established) := by
  cases governmentProvisionOfImmunisationProgrammeVaccine <;> cases freeOfChargeProvisionDuty <;> decide

theorem art6_government_free_provision_duty_negated_iff (governmentProvisionOfImmunisationProgrammeVaccine : FactStatus) (freeOfChargeProvisionDuty : FactStatus) :
    art6GovernmentFreeProvisionDuty.expected governmentProvisionOfImmunisationProgrammeVaccine freeOfChargeProvisionDuty = .negated ↔ (governmentProvisionOfImmunisationProgrammeVaccine = .established ∧ freeOfChargeProvisionDuty = .negated) := by
  cases governmentProvisionOfImmunisationProgrammeVaccine <;> cases freeOfChargeProvisionDuty <;> decide

theorem art6_government_free_provision_duty_gate_undetermined_witness :
    art6GovernmentFreeProvisionDuty.expected .undetermined .established = .undetermined := by decide

theorem art6_government_free_provision_duty_provision_article : art6GovernmentFreeProvisionDuty.provision.article = .ordinary 6 := by decide

theorem art6_government_safeguard_for_school_age_children_vaccination_states :
    art6GovernmentSafeguardForSchoolAgeChildrenVaccination.expected .established .established = .established ∧
    art6GovernmentSafeguardForSchoolAgeChildrenVaccination.expected .established .negated = .negated ∧
    art6GovernmentSafeguardForSchoolAgeChildrenVaccination.expected .established .undetermined = .undetermined := by decide

theorem art6_government_safeguard_for_school_age_children_vaccination_established_iff (countyLevelGovernmentAndRelevantDepartmentsCase : FactStatus) (safeguardSchoolAgeChildrenVaccinationDuty : FactStatus) :
    art6GovernmentSafeguardForSchoolAgeChildrenVaccination.expected countyLevelGovernmentAndRelevantDepartmentsCase safeguardSchoolAgeChildrenVaccinationDuty = .established ↔ (countyLevelGovernmentAndRelevantDepartmentsCase = .established ∧ safeguardSchoolAgeChildrenVaccinationDuty = .established) := by
  cases countyLevelGovernmentAndRelevantDepartmentsCase <;> cases safeguardSchoolAgeChildrenVaccinationDuty <;> decide

theorem art6_government_safeguard_for_school_age_children_vaccination_negated_iff (countyLevelGovernmentAndRelevantDepartmentsCase : FactStatus) (safeguardSchoolAgeChildrenVaccinationDuty : FactStatus) :
    art6GovernmentSafeguardForSchoolAgeChildrenVaccination.expected countyLevelGovernmentAndRelevantDepartmentsCase safeguardSchoolAgeChildrenVaccinationDuty = .negated ↔ (countyLevelGovernmentAndRelevantDepartmentsCase = .established ∧ safeguardSchoolAgeChildrenVaccinationDuty = .negated) := by
  cases countyLevelGovernmentAndRelevantDepartmentsCase <;> cases safeguardSchoolAgeChildrenVaccinationDuty <;> decide

theorem art6_government_safeguard_for_school_age_children_vaccination_gate_undetermined_witness :
    art6GovernmentSafeguardForSchoolAgeChildrenVaccination.expected .undetermined .established = .undetermined := by decide

theorem art6_government_safeguard_for_school_age_children_vaccination_provision_article : art6GovernmentSafeguardForSchoolAgeChildrenVaccination.provision.article = .ordinary 6 := by decide

theorem art6_guardian_ensure_timely_vaccination_duty_states :
    art6GuardianEnsureTimelyVaccinationDuty.expected .established .established = .established ∧
    art6GuardianEnsureTimelyVaccinationDuty.expected .established .negated = .negated ∧
    art6GuardianEnsureTimelyVaccinationDuty.expected .established .undetermined = .undetermined := by decide

theorem art6_guardian_ensure_timely_vaccination_duty_established_iff (guardianCase : FactStatus) (ensureSchoolAgeChildTimelyVaccinationDuty : FactStatus) :
    art6GuardianEnsureTimelyVaccinationDuty.expected guardianCase ensureSchoolAgeChildTimelyVaccinationDuty = .established ↔ (guardianCase = .established ∧ ensureSchoolAgeChildTimelyVaccinationDuty = .established) := by
  cases guardianCase <;> cases ensureSchoolAgeChildTimelyVaccinationDuty <;> decide

theorem art6_guardian_ensure_timely_vaccination_duty_negated_iff (guardianCase : FactStatus) (ensureSchoolAgeChildTimelyVaccinationDuty : FactStatus) :
    art6GuardianEnsureTimelyVaccinationDuty.expected guardianCase ensureSchoolAgeChildTimelyVaccinationDuty = .negated ↔ (guardianCase = .established ∧ ensureSchoolAgeChildTimelyVaccinationDuty = .negated) := by
  cases guardianCase <;> cases ensureSchoolAgeChildTimelyVaccinationDuty <;> decide

theorem art6_guardian_ensure_timely_vaccination_duty_gate_undetermined_witness :
    art6GuardianEnsureTimelyVaccinationDuty.expected .undetermined .established = .undetermined := by decide

theorem art6_guardian_ensure_timely_vaccination_duty_provision_article : art6GuardianEnsureTimelyVaccinationDuty.provision.article = .ordinary 6 := by decide

theorem art7_government_planning_and_supervision_capacity_duty_states :
    art7GovernmentPlanningAndSupervisionCapacityDuty.expected .established .established = .established ∧
    art7GovernmentPlanningAndSupervisionCapacityDuty.expected .established .negated = .negated ∧
    art7GovernmentPlanningAndSupervisionCapacityDuty.expected .established .undetermined = .undetermined := by decide

theorem art7_government_planning_and_supervision_capacity_duty_established_iff (countyLevelGovernmentCase : FactStatus) (planningAndSupervisionCapacityBuildingDuty : FactStatus) :
    art7GovernmentPlanningAndSupervisionCapacityDuty.expected countyLevelGovernmentCase planningAndSupervisionCapacityBuildingDuty = .established ↔ (countyLevelGovernmentCase = .established ∧ planningAndSupervisionCapacityBuildingDuty = .established) := by
  cases countyLevelGovernmentCase <;> cases planningAndSupervisionCapacityBuildingDuty <;> decide

theorem art7_government_planning_and_supervision_capacity_duty_negated_iff (countyLevelGovernmentCase : FactStatus) (planningAndSupervisionCapacityBuildingDuty : FactStatus) :
    art7GovernmentPlanningAndSupervisionCapacityDuty.expected countyLevelGovernmentCase planningAndSupervisionCapacityBuildingDuty = .negated ↔ (countyLevelGovernmentCase = .established ∧ planningAndSupervisionCapacityBuildingDuty = .negated) := by
  cases countyLevelGovernmentCase <;> cases planningAndSupervisionCapacityBuildingDuty <;> decide

theorem art7_government_planning_and_supervision_capacity_duty_gate_undetermined_witness :
    art7GovernmentPlanningAndSupervisionCapacityDuty.expected .undetermined .established = .undetermined := by decide

theorem art7_government_planning_and_supervision_capacity_duty_provision_article : art7GovernmentPlanningAndSupervisionCapacityDuty.provision.article = .ordinary 7 := by decide

theorem art7_local_government_unified_leadership_duty_states :
    art7LocalGovernmentUnifiedLeadershipDuty.expected .established .established = .established ∧
    art7LocalGovernmentUnifiedLeadershipDuty.expected .established .negated = .negated ∧
    art7LocalGovernmentUnifiedLeadershipDuty.expected .established .undetermined = .undetermined := by decide

theorem art7_local_government_unified_leadership_duty_established_iff (localCountyLevelGovernmentCase : FactStatus) (unifiedLeadershipOrganisationAndCoordinationDuty : FactStatus) :
    art7LocalGovernmentUnifiedLeadershipDuty.expected localCountyLevelGovernmentCase unifiedLeadershipOrganisationAndCoordinationDuty = .established ↔ (localCountyLevelGovernmentCase = .established ∧ unifiedLeadershipOrganisationAndCoordinationDuty = .established) := by
  cases localCountyLevelGovernmentCase <;> cases unifiedLeadershipOrganisationAndCoordinationDuty <;> decide

theorem art7_local_government_unified_leadership_duty_negated_iff (localCountyLevelGovernmentCase : FactStatus) (unifiedLeadershipOrganisationAndCoordinationDuty : FactStatus) :
    art7LocalGovernmentUnifiedLeadershipDuty.expected localCountyLevelGovernmentCase unifiedLeadershipOrganisationAndCoordinationDuty = .negated ↔ (localCountyLevelGovernmentCase = .established ∧ unifiedLeadershipOrganisationAndCoordinationDuty = .negated) := by
  cases localCountyLevelGovernmentCase <;> cases unifiedLeadershipOrganisationAndCoordinationDuty <;> decide

theorem art7_local_government_unified_leadership_duty_gate_undetermined_witness :
    art7LocalGovernmentUnifiedLeadershipDuty.expected .undetermined .established = .undetermined := by decide

theorem art7_local_government_unified_leadership_duty_provision_article : art7LocalGovernmentUnifiedLeadershipDuty.provision.article = .ordinary 7 := by decide

theorem art8_state_council_drug_administration_national_supervision_states :
    art8StateCouncilDrugAdministrationNationalSupervision.expected .established .established = .established ∧
    art8StateCouncilDrugAdministrationNationalSupervision.expected .established .negated = .negated ∧
    art8StateCouncilDrugAdministrationNationalSupervision.expected .established .undetermined = .undetermined := by decide

theorem art8_state_council_drug_administration_national_supervision_established_iff (stateCouncilDrugAdministrationCase : FactStatus) (nationalVaccineSupervisionResponsibility : FactStatus) :
    art8StateCouncilDrugAdministrationNationalSupervision.expected stateCouncilDrugAdministrationCase nationalVaccineSupervisionResponsibility = .established ↔ (stateCouncilDrugAdministrationCase = .established ∧ nationalVaccineSupervisionResponsibility = .established) := by
  cases stateCouncilDrugAdministrationCase <;> cases nationalVaccineSupervisionResponsibility <;> decide

theorem art8_state_council_drug_administration_national_supervision_negated_iff (stateCouncilDrugAdministrationCase : FactStatus) (nationalVaccineSupervisionResponsibility : FactStatus) :
    art8StateCouncilDrugAdministrationNationalSupervision.expected stateCouncilDrugAdministrationCase nationalVaccineSupervisionResponsibility = .negated ↔ (stateCouncilDrugAdministrationCase = .established ∧ nationalVaccineSupervisionResponsibility = .negated) := by
  cases stateCouncilDrugAdministrationCase <;> cases nationalVaccineSupervisionResponsibility <;> decide

theorem art8_state_council_drug_administration_national_supervision_gate_undetermined_witness :
    art8StateCouncilDrugAdministrationNationalSupervision.expected .undetermined .established = .undetermined := by decide

theorem art8_state_council_drug_administration_national_supervision_provision_article : art8StateCouncilDrugAdministrationNationalSupervision.provision.article = .ordinary 8 := by decide

theorem art8_state_council_health_authority_national_vaccination_supervision_states :
    art8StateCouncilHealthAuthorityNationalVaccinationSupervision.expected .established .established = .established ∧
    art8StateCouncilHealthAuthorityNationalVaccinationSupervision.expected .established .negated = .negated ∧
    art8StateCouncilHealthAuthorityNationalVaccinationSupervision.expected .established .undetermined = .undetermined := by decide

theorem art8_state_council_health_authority_national_vaccination_supervision_established_iff (stateCouncilHealthAuthorityCase : FactStatus) (nationalVaccinationSupervisionResponsibility : FactStatus) :
    art8StateCouncilHealthAuthorityNationalVaccinationSupervision.expected stateCouncilHealthAuthorityCase nationalVaccinationSupervisionResponsibility = .established ↔ (stateCouncilHealthAuthorityCase = .established ∧ nationalVaccinationSupervisionResponsibility = .established) := by
  cases stateCouncilHealthAuthorityCase <;> cases nationalVaccinationSupervisionResponsibility <;> decide

theorem art8_state_council_health_authority_national_vaccination_supervision_negated_iff (stateCouncilHealthAuthorityCase : FactStatus) (nationalVaccinationSupervisionResponsibility : FactStatus) :
    art8StateCouncilHealthAuthorityNationalVaccinationSupervision.expected stateCouncilHealthAuthorityCase nationalVaccinationSupervisionResponsibility = .negated ↔ (stateCouncilHealthAuthorityCase = .established ∧ nationalVaccinationSupervisionResponsibility = .negated) := by
  cases stateCouncilHealthAuthorityCase <;> cases nationalVaccinationSupervisionResponsibility <;> decide

theorem art8_state_council_health_authority_national_vaccination_supervision_gate_undetermined_witness :
    art8StateCouncilHealthAuthorityNationalVaccinationSupervision.expected .undetermined .established = .undetermined := by decide

theorem art8_state_council_health_authority_national_vaccination_supervision_provision_article : art8StateCouncilHealthAuthorityNationalVaccinationSupervision.provision.article = .ordinary 8 := by decide

theorem art8_other_state_council_departments_within_mandate_states :
    art8OtherStateCouncilDepartmentsWithinMandate.expected .established .established = .established ∧
    art8OtherStateCouncilDepartmentsWithinMandate.expected .established .negated = .negated ∧
    art8OtherStateCouncilDepartmentsWithinMandate.expected .established .undetermined = .undetermined := by decide

theorem art8_other_state_council_departments_within_mandate_established_iff (otherStateCouncilDepartmentWithinItsMandate : FactStatus) (vaccineRelatedSupervisionWithinMandate : FactStatus) :
    art8OtherStateCouncilDepartmentsWithinMandate.expected otherStateCouncilDepartmentWithinItsMandate vaccineRelatedSupervisionWithinMandate = .established ↔ (otherStateCouncilDepartmentWithinItsMandate = .established ∧ vaccineRelatedSupervisionWithinMandate = .established) := by
  cases otherStateCouncilDepartmentWithinItsMandate <;> cases vaccineRelatedSupervisionWithinMandate <;> decide

theorem art8_other_state_council_departments_within_mandate_negated_iff (otherStateCouncilDepartmentWithinItsMandate : FactStatus) (vaccineRelatedSupervisionWithinMandate : FactStatus) :
    art8OtherStateCouncilDepartmentsWithinMandate.expected otherStateCouncilDepartmentWithinItsMandate vaccineRelatedSupervisionWithinMandate = .negated ↔ (otherStateCouncilDepartmentWithinItsMandate = .established ∧ vaccineRelatedSupervisionWithinMandate = .negated) := by
  cases otherStateCouncilDepartmentWithinItsMandate <;> cases vaccineRelatedSupervisionWithinMandate <;> decide

theorem art8_other_state_council_departments_within_mandate_gate_undetermined_witness :
    art8OtherStateCouncilDepartmentsWithinMandate.expected .undetermined .established = .undetermined := by decide

theorem art8_other_state_council_departments_within_mandate_provision_article : art8OtherStateCouncilDepartmentsWithinMandate.provision.article = .ordinary 8 := by decide

theorem art8_provincial_drug_administration_regional_supervision_states :
    art8ProvincialDrugAdministrationRegionalSupervision.expected .established .established = .established ∧
    art8ProvincialDrugAdministrationRegionalSupervision.expected .established .negated = .negated ∧
    art8ProvincialDrugAdministrationRegionalSupervision.expected .established .undetermined = .undetermined := by decide

theorem art8_provincial_drug_administration_regional_supervision_established_iff (provincialDrugAdministrationCase : FactStatus) (regionalVaccineSupervisionResponsibility : FactStatus) :
    art8ProvincialDrugAdministrationRegionalSupervision.expected provincialDrugAdministrationCase regionalVaccineSupervisionResponsibility = .established ↔ (provincialDrugAdministrationCase = .established ∧ regionalVaccineSupervisionResponsibility = .established) := by
  cases provincialDrugAdministrationCase <;> cases regionalVaccineSupervisionResponsibility <;> decide

theorem art8_provincial_drug_administration_regional_supervision_negated_iff (provincialDrugAdministrationCase : FactStatus) (regionalVaccineSupervisionResponsibility : FactStatus) :
    art8ProvincialDrugAdministrationRegionalSupervision.expected provincialDrugAdministrationCase regionalVaccineSupervisionResponsibility = .negated ↔ (provincialDrugAdministrationCase = .established ∧ regionalVaccineSupervisionResponsibility = .negated) := by
  cases provincialDrugAdministrationCase <;> cases regionalVaccineSupervisionResponsibility <;> decide

theorem art8_provincial_drug_administration_regional_supervision_gate_undetermined_witness :
    art8ProvincialDrugAdministrationRegionalSupervision.expected .undetermined .established = .undetermined := by decide

theorem art8_provincial_drug_administration_regional_supervision_provision_article : art8ProvincialDrugAdministrationRegionalSupervision.provision.article = .ordinary 8 := by decide

theorem art8_city_county_drug_administration_regional_supervision_states :
    art8CityCountyDrugAdministrationRegionalSupervision.expected .established .established = .established ∧
    art8CityCountyDrugAdministrationRegionalSupervision.expected .established .negated = .negated ∧
    art8CityCountyDrugAdministrationRegionalSupervision.expected .established .undetermined = .undetermined := by decide

theorem art8_city_county_drug_administration_regional_supervision_established_iff (cityOrCountyDrugAdministrationCase : FactStatus) (regionalVaccineSupervisionResponsibilityAtCityCountyLevel : FactStatus) :
    art8CityCountyDrugAdministrationRegionalSupervision.expected cityOrCountyDrugAdministrationCase regionalVaccineSupervisionResponsibilityAtCityCountyLevel = .established ↔ (cityOrCountyDrugAdministrationCase = .established ∧ regionalVaccineSupervisionResponsibilityAtCityCountyLevel = .established) := by
  cases cityOrCountyDrugAdministrationCase <;> cases regionalVaccineSupervisionResponsibilityAtCityCountyLevel <;> decide

theorem art8_city_county_drug_administration_regional_supervision_negated_iff (cityOrCountyDrugAdministrationCase : FactStatus) (regionalVaccineSupervisionResponsibilityAtCityCountyLevel : FactStatus) :
    art8CityCountyDrugAdministrationRegionalSupervision.expected cityOrCountyDrugAdministrationCase regionalVaccineSupervisionResponsibilityAtCityCountyLevel = .negated ↔ (cityOrCountyDrugAdministrationCase = .established ∧ regionalVaccineSupervisionResponsibilityAtCityCountyLevel = .negated) := by
  cases cityOrCountyDrugAdministrationCase <;> cases regionalVaccineSupervisionResponsibilityAtCityCountyLevel <;> decide

theorem art8_city_county_drug_administration_regional_supervision_gate_undetermined_witness :
    art8CityCountyDrugAdministrationRegionalSupervision.expected .undetermined .established = .undetermined := by decide

theorem art8_city_county_drug_administration_regional_supervision_provision_article : art8CityCountyDrugAdministrationRegionalSupervision.provision.article = .ordinary 8 := by decide

theorem art8_local_health_authority_regional_vaccination_supervision_states :
    art8LocalHealthAuthorityRegionalVaccinationSupervision.expected .established .established = .established ∧
    art8LocalHealthAuthorityRegionalVaccinationSupervision.expected .established .negated = .negated ∧
    art8LocalHealthAuthorityRegionalVaccinationSupervision.expected .established .undetermined = .undetermined := by decide

theorem art8_local_health_authority_regional_vaccination_supervision_established_iff (localHealthAuthorityCase : FactStatus) (regionalVaccinationSupervisionResponsibility : FactStatus) :
    art8LocalHealthAuthorityRegionalVaccinationSupervision.expected localHealthAuthorityCase regionalVaccinationSupervisionResponsibility = .established ↔ (localHealthAuthorityCase = .established ∧ regionalVaccinationSupervisionResponsibility = .established) := by
  cases localHealthAuthorityCase <;> cases regionalVaccinationSupervisionResponsibility <;> decide

theorem art8_local_health_authority_regional_vaccination_supervision_negated_iff (localHealthAuthorityCase : FactStatus) (regionalVaccinationSupervisionResponsibility : FactStatus) :
    art8LocalHealthAuthorityRegionalVaccinationSupervision.expected localHealthAuthorityCase regionalVaccinationSupervisionResponsibility = .negated ↔ (localHealthAuthorityCase = .established ∧ regionalVaccinationSupervisionResponsibility = .negated) := by
  cases localHealthAuthorityCase <;> cases regionalVaccinationSupervisionResponsibility <;> decide

theorem art8_local_health_authority_regional_vaccination_supervision_gate_undetermined_witness :
    art8LocalHealthAuthorityRegionalVaccinationSupervision.expected .undetermined .established = .undetermined := by decide

theorem art8_local_health_authority_regional_vaccination_supervision_provision_article : art8LocalHealthAuthorityRegionalVaccinationSupervision.provision.article = .ordinary 8 := by decide

theorem art8_other_local_departments_within_mandate_states :
    art8OtherLocalDepartmentsWithinMandate.expected .established .established = .established ∧
    art8OtherLocalDepartmentsWithinMandate.expected .established .negated = .negated ∧
    art8OtherLocalDepartmentsWithinMandate.expected .established .undetermined = .undetermined := by decide

theorem art8_other_local_departments_within_mandate_established_iff (otherLocalDepartmentWithinItsMandate : FactStatus) (vaccineRelatedSupervisionWithinLocalMandate : FactStatus) :
    art8OtherLocalDepartmentsWithinMandate.expected otherLocalDepartmentWithinItsMandate vaccineRelatedSupervisionWithinLocalMandate = .established ↔ (otherLocalDepartmentWithinItsMandate = .established ∧ vaccineRelatedSupervisionWithinLocalMandate = .established) := by
  cases otherLocalDepartmentWithinItsMandate <;> cases vaccineRelatedSupervisionWithinLocalMandate <;> decide

theorem art8_other_local_departments_within_mandate_negated_iff (otherLocalDepartmentWithinItsMandate : FactStatus) (vaccineRelatedSupervisionWithinLocalMandate : FactStatus) :
    art8OtherLocalDepartmentsWithinMandate.expected otherLocalDepartmentWithinItsMandate vaccineRelatedSupervisionWithinLocalMandate = .negated ↔ (otherLocalDepartmentWithinItsMandate = .established ∧ vaccineRelatedSupervisionWithinLocalMandate = .negated) := by
  cases otherLocalDepartmentWithinItsMandate <;> cases vaccineRelatedSupervisionWithinLocalMandate <;> decide

theorem art8_other_local_departments_within_mandate_gate_undetermined_witness :
    art8OtherLocalDepartmentsWithinMandate.expected .undetermined .established = .undetermined := by decide

theorem art8_other_local_departments_within_mandate_provision_article : art8OtherLocalDepartmentsWithinMandate.provision.article = .ordinary 8 := by decide

theorem art9_departmental_coordination_mechanism_duty_states :
    art9DepartmentalCoordinationMechanismDuty.expected .established .established = .established ∧
    art9DepartmentalCoordinationMechanismDuty.expected .established .negated = .negated ∧
    art9DepartmentalCoordinationMechanismDuty.expected .established .undetermined = .undetermined := by decide

theorem art9_departmental_coordination_mechanism_duty_established_iff (stateCouncilAndProvincialGovernmentCase : FactStatus) (coordinationMechanismAndSupplySafeguardDuty : FactStatus) :
    art9DepartmentalCoordinationMechanismDuty.expected stateCouncilAndProvincialGovernmentCase coordinationMechanismAndSupplySafeguardDuty = .established ↔ (stateCouncilAndProvincialGovernmentCase = .established ∧ coordinationMechanismAndSupplySafeguardDuty = .established) := by
  cases stateCouncilAndProvincialGovernmentCase <;> cases coordinationMechanismAndSupplySafeguardDuty <;> decide

theorem art9_departmental_coordination_mechanism_duty_negated_iff (stateCouncilAndProvincialGovernmentCase : FactStatus) (coordinationMechanismAndSupplySafeguardDuty : FactStatus) :
    art9DepartmentalCoordinationMechanismDuty.expected stateCouncilAndProvincialGovernmentCase coordinationMechanismAndSupplySafeguardDuty = .negated ↔ (stateCouncilAndProvincialGovernmentCase = .established ∧ coordinationMechanismAndSupplySafeguardDuty = .negated) := by
  cases stateCouncilAndProvincialGovernmentCase <;> cases coordinationMechanismAndSupplySafeguardDuty <;> decide

theorem art9_departmental_coordination_mechanism_duty_gate_undetermined_witness :
    art9DepartmentalCoordinationMechanismDuty.expected .undetermined .established = .undetermined := by decide

theorem art9_departmental_coordination_mechanism_duty_provision_article : art9DepartmentalCoordinationMechanismDuty.provision.article = .ordinary 9 := by decide

theorem art10_unified_traceability_standards_and_platform_duty_states :
    art10UnifiedTraceabilityStandardsAndPlatformDuty.expected .established .established = .established ∧
    art10UnifiedTraceabilityStandardsAndPlatformDuty.expected .established .negated = .negated ∧
    art10UnifiedTraceabilityStandardsAndPlatformDuty.expected .established .undetermined = .undetermined := by decide

theorem art10_unified_traceability_standards_and_platform_duty_established_iff (stateCouncilDrugAdministrationJointlyWithHealthAuthorityCase : FactStatus) (unifiedStandardsAndNationalTraceabilityPlatformDuty : FactStatus) :
    art10UnifiedTraceabilityStandardsAndPlatformDuty.expected stateCouncilDrugAdministrationJointlyWithHealthAuthorityCase unifiedStandardsAndNationalTraceabilityPlatformDuty = .established ↔ (stateCouncilDrugAdministrationJointlyWithHealthAuthorityCase = .established ∧ unifiedStandardsAndNationalTraceabilityPlatformDuty = .established) := by
  cases stateCouncilDrugAdministrationJointlyWithHealthAuthorityCase <;> cases unifiedStandardsAndNationalTraceabilityPlatformDuty <;> decide

theorem art10_unified_traceability_standards_and_platform_duty_negated_iff (stateCouncilDrugAdministrationJointlyWithHealthAuthorityCase : FactStatus) (unifiedStandardsAndNationalTraceabilityPlatformDuty : FactStatus) :
    art10UnifiedTraceabilityStandardsAndPlatformDuty.expected stateCouncilDrugAdministrationJointlyWithHealthAuthorityCase unifiedStandardsAndNationalTraceabilityPlatformDuty = .negated ↔ (stateCouncilDrugAdministrationJointlyWithHealthAuthorityCase = .established ∧ unifiedStandardsAndNationalTraceabilityPlatformDuty = .negated) := by
  cases stateCouncilDrugAdministrationJointlyWithHealthAuthorityCase <;> cases unifiedStandardsAndNationalTraceabilityPlatformDuty <;> decide

theorem art10_unified_traceability_standards_and_platform_duty_gate_undetermined_witness :
    art10UnifiedTraceabilityStandardsAndPlatformDuty.expected .undetermined .established = .undetermined := by decide

theorem art10_unified_traceability_standards_and_platform_duty_provision_article : art10UnifiedTraceabilityStandardsAndPlatformDuty.provision.article = .ordinary 10 := by decide

theorem art10_holder_traceability_system_duty_states :
    art10HolderTraceabilitySystemDuty.expected .established .established = .established ∧
    art10HolderTraceabilitySystemDuty.expected .established .negated = .negated ∧
    art10HolderTraceabilitySystemDuty.expected .established .undetermined = .undetermined := by decide

theorem art10_holder_traceability_system_duty_established_iff (vaccineMarketingAuthorisationHolderTraceabilityCase : FactStatus) (holderTraceabilitySystemAndPlatformConnectionDuty : FactStatus) :
    art10HolderTraceabilitySystemDuty.expected vaccineMarketingAuthorisationHolderTraceabilityCase holderTraceabilitySystemAndPlatformConnectionDuty = .established ↔ (vaccineMarketingAuthorisationHolderTraceabilityCase = .established ∧ holderTraceabilitySystemAndPlatformConnectionDuty = .established) := by
  cases vaccineMarketingAuthorisationHolderTraceabilityCase <;> cases holderTraceabilitySystemAndPlatformConnectionDuty <;> decide

theorem art10_holder_traceability_system_duty_negated_iff (vaccineMarketingAuthorisationHolderTraceabilityCase : FactStatus) (holderTraceabilitySystemAndPlatformConnectionDuty : FactStatus) :
    art10HolderTraceabilitySystemDuty.expected vaccineMarketingAuthorisationHolderTraceabilityCase holderTraceabilitySystemAndPlatformConnectionDuty = .negated ↔ (vaccineMarketingAuthorisationHolderTraceabilityCase = .established ∧ holderTraceabilitySystemAndPlatformConnectionDuty = .negated) := by
  cases vaccineMarketingAuthorisationHolderTraceabilityCase <;> cases holderTraceabilitySystemAndPlatformConnectionDuty <;> decide

theorem art10_holder_traceability_system_duty_gate_undetermined_witness :
    art10HolderTraceabilitySystemDuty.expected .undetermined .established = .undetermined := by decide

theorem art10_holder_traceability_system_duty_provision_article : art10HolderTraceabilitySystemDuty.provision.article = .ordinary 10 := by decide

theorem art10_disease_control_and_vaccination_unit_record_and_provide_duty_states :
    art10DiseaseControlAndVaccinationUnitRecordAndProvideDuty.expected .established .established = .established ∧
    art10DiseaseControlAndVaccinationUnitRecordAndProvideDuty.expected .established .negated = .negated ∧
    art10DiseaseControlAndVaccinationUnitRecordAndProvideDuty.expected .established .undetermined = .undetermined := by decide

theorem art10_disease_control_and_vaccination_unit_record_and_provide_duty_established_iff (diseaseControlInstitutionOrVaccinationUnitCase : FactStatus) (truthfulRecordAndTraceabilityInformationProvisionDuty : FactStatus) :
    art10DiseaseControlAndVaccinationUnitRecordAndProvideDuty.expected diseaseControlInstitutionOrVaccinationUnitCase truthfulRecordAndTraceabilityInformationProvisionDuty = .established ↔ (diseaseControlInstitutionOrVaccinationUnitCase = .established ∧ truthfulRecordAndTraceabilityInformationProvisionDuty = .established) := by
  cases diseaseControlInstitutionOrVaccinationUnitCase <;> cases truthfulRecordAndTraceabilityInformationProvisionDuty <;> decide

theorem art10_disease_control_and_vaccination_unit_record_and_provide_duty_negated_iff (diseaseControlInstitutionOrVaccinationUnitCase : FactStatus) (truthfulRecordAndTraceabilityInformationProvisionDuty : FactStatus) :
    art10DiseaseControlAndVaccinationUnitRecordAndProvideDuty.expected diseaseControlInstitutionOrVaccinationUnitCase truthfulRecordAndTraceabilityInformationProvisionDuty = .negated ↔ (diseaseControlInstitutionOrVaccinationUnitCase = .established ∧ truthfulRecordAndTraceabilityInformationProvisionDuty = .negated) := by
  cases diseaseControlInstitutionOrVaccinationUnitCase <;> cases truthfulRecordAndTraceabilityInformationProvisionDuty <;> decide

theorem art10_disease_control_and_vaccination_unit_record_and_provide_duty_gate_undetermined_witness :
    art10DiseaseControlAndVaccinationUnitRecordAndProvideDuty.expected .undetermined .established = .undetermined := by decide

theorem art10_disease_control_and_vaccination_unit_record_and_provide_duty_provision_article : art10DiseaseControlAndVaccinationUnitRecordAndProvideDuty.provision.article = .ordinary 10 := by decide

theorem art11_biosafety_management_duty_states :
    art11BiosafetyManagementDuty.expected .established .established = .established ∧
    art11BiosafetyManagementDuty.expected .established .negated = .negated ∧
    art11BiosafetyManagementDuty.expected .established .undetermined = .undetermined := by decide

theorem art11_biosafety_management_duty_established_iff (vaccineResearchProductionOrTestingProcessCase : FactStatus) (biosafetyManagementAndLawfulUseDuty : FactStatus) :
    art11BiosafetyManagementDuty.expected vaccineResearchProductionOrTestingProcessCase biosafetyManagementAndLawfulUseDuty = .established ↔ (vaccineResearchProductionOrTestingProcessCase = .established ∧ biosafetyManagementAndLawfulUseDuty = .established) := by
  cases vaccineResearchProductionOrTestingProcessCase <;> cases biosafetyManagementAndLawfulUseDuty <;> decide

theorem art11_biosafety_management_duty_negated_iff (vaccineResearchProductionOrTestingProcessCase : FactStatus) (biosafetyManagementAndLawfulUseDuty : FactStatus) :
    art11BiosafetyManagementDuty.expected vaccineResearchProductionOrTestingProcessCase biosafetyManagementAndLawfulUseDuty = .negated ↔ (vaccineResearchProductionOrTestingProcessCase = .established ∧ biosafetyManagementAndLawfulUseDuty = .negated) := by
  cases vaccineResearchProductionOrTestingProcessCase <;> cases biosafetyManagementAndLawfulUseDuty <;> decide

theorem art11_biosafety_management_duty_gate_undetermined_witness :
    art11BiosafetyManagementDuty.expected .undetermined .established = .undetermined := by decide

theorem art11_biosafety_management_duty_provision_article : art11BiosafetyManagementDuty.provision.article = .ordinary 11 := by decide

theorem art11_strain_history_and_archive_duty_states :
    art11StrainHistoryAndArchiveDuty.expected .established .established = .established ∧
    art11StrainHistoryAndArchiveDuty.expected .established .negated = .negated ∧
    art11StrainHistoryAndArchiveDuty.expected .established .undetermined = .undetermined := by decide

theorem art11_strain_history_and_archive_duty_established_iff (strainAndCellLineUseCase : FactStatus) (historyBiologyGenerationArchiveAndTraceableSourceDuty : FactStatus) :
    art11StrainHistoryAndArchiveDuty.expected strainAndCellLineUseCase historyBiologyGenerationArchiveAndTraceableSourceDuty = .established ↔ (strainAndCellLineUseCase = .established ∧ historyBiologyGenerationArchiveAndTraceableSourceDuty = .established) := by
  cases strainAndCellLineUseCase <;> cases historyBiologyGenerationArchiveAndTraceableSourceDuty <;> decide

theorem art11_strain_history_and_archive_duty_negated_iff (strainAndCellLineUseCase : FactStatus) (historyBiologyGenerationArchiveAndTraceableSourceDuty : FactStatus) :
    art11StrainHistoryAndArchiveDuty.expected strainAndCellLineUseCase historyBiologyGenerationArchiveAndTraceableSourceDuty = .negated ↔ (strainAndCellLineUseCase = .established ∧ historyBiologyGenerationArchiveAndTraceableSourceDuty = .negated) := by
  cases strainAndCellLineUseCase <;> cases historyBiologyGenerationArchiveAndTraceableSourceDuty <;> decide

theorem art11_strain_history_and_archive_duty_gate_undetermined_witness :
    art11StrainHistoryAndArchiveDuty.expected .undetermined .established = .undetermined := by decide

theorem art11_strain_history_and_archive_duty_provision_article : art11StrainHistoryAndArchiveDuty.provision.article = .ordinary 11 := by decide

theorem art11_unknown_source_use_prohibition_states :
    art11UnknownSourceUseProhibition.expected .established .established = .established ∧
    art11UnknownSourceUseProhibition.expected .established .negated = .negated ∧
    art11UnknownSourceUseProhibition.expected .established .undetermined = .undetermined := by decide

theorem art11_unknown_source_use_prohibition_established_iff (unknownSourceStrainOrCellLineCase : FactStatus) (prohibitionOnUsingUnknownSourceStrainOrCellLine : FactStatus) :
    art11UnknownSourceUseProhibition.expected unknownSourceStrainOrCellLineCase prohibitionOnUsingUnknownSourceStrainOrCellLine = .established ↔ (unknownSourceStrainOrCellLineCase = .established ∧ prohibitionOnUsingUnknownSourceStrainOrCellLine = .established) := by
  cases unknownSourceStrainOrCellLineCase <;> cases prohibitionOnUsingUnknownSourceStrainOrCellLine <;> decide

theorem art11_unknown_source_use_prohibition_negated_iff (unknownSourceStrainOrCellLineCase : FactStatus) (prohibitionOnUsingUnknownSourceStrainOrCellLine : FactStatus) :
    art11UnknownSourceUseProhibition.expected unknownSourceStrainOrCellLineCase prohibitionOnUsingUnknownSourceStrainOrCellLine = .negated ↔ (unknownSourceStrainOrCellLineCase = .established ∧ prohibitionOnUsingUnknownSourceStrainOrCellLine = .negated) := by
  cases unknownSourceStrainOrCellLineCase <;> cases prohibitionOnUsingUnknownSourceStrainOrCellLine <;> decide

theorem art11_unknown_source_use_prohibition_gate_undetermined_witness :
    art11UnknownSourceUseProhibition.expected .undetermined .established = .undetermined := by decide

theorem art11_unknown_source_use_prohibition_provision_article : art11UnknownSourceUseProhibition.provision.article = .ordinary 11 := by decide

theorem art12_public_education_and_awareness_duty_states :
    art12PublicEducationAndAwarenessDuty.expected .established .established = .established ∧
    art12PublicEducationAndAwarenessDuty.expected .established .negated = .negated ∧
    art12PublicEducationAndAwarenessDuty.expected .established .undetermined = .undetermined := by decide

theorem art12_public_education_and_awareness_duty_established_iff (governmentsDiseaseControlVaccinationUnitsHoldersAndIndustryAssociationsCase : FactStatus) (regularPublicEducationAndAwarenessDuty : FactStatus) :
    art12PublicEducationAndAwarenessDuty.expected governmentsDiseaseControlVaccinationUnitsHoldersAndIndustryAssociationsCase regularPublicEducationAndAwarenessDuty = .established ↔ (governmentsDiseaseControlVaccinationUnitsHoldersAndIndustryAssociationsCase = .established ∧ regularPublicEducationAndAwarenessDuty = .established) := by
  cases governmentsDiseaseControlVaccinationUnitsHoldersAndIndustryAssociationsCase <;> cases regularPublicEducationAndAwarenessDuty <;> decide

theorem art12_public_education_and_awareness_duty_negated_iff (governmentsDiseaseControlVaccinationUnitsHoldersAndIndustryAssociationsCase : FactStatus) (regularPublicEducationAndAwarenessDuty : FactStatus) :
    art12PublicEducationAndAwarenessDuty.expected governmentsDiseaseControlVaccinationUnitsHoldersAndIndustryAssociationsCase regularPublicEducationAndAwarenessDuty = .negated ↔ (governmentsDiseaseControlVaccinationUnitsHoldersAndIndustryAssociationsCase = .established ∧ regularPublicEducationAndAwarenessDuty = .negated) := by
  cases governmentsDiseaseControlVaccinationUnitsHoldersAndIndustryAssociationsCase <;> cases regularPublicEducationAndAwarenessDuty <;> decide

theorem art12_public_education_and_awareness_duty_gate_undetermined_witness :
    art12PublicEducationAndAwarenessDuty.expected .undetermined .established = .undetermined := by decide

theorem art12_public_education_and_awareness_duty_provision_article : art12PublicEducationAndAwarenessDuty.provision.article = .ordinary 12 := by decide

theorem art12_media_public_interest_publicity_and_oversight_duty_states :
    art12MediaPublicInterestPublicityAndOversightDuty.expected .established .established = .established ∧
    art12MediaPublicInterestPublicityAndOversightDuty.expected .established .negated = .negated ∧
    art12MediaPublicInterestPublicityAndOversightDuty.expected .established .undetermined = .undetermined := by decide

theorem art12_media_public_interest_publicity_and_oversight_duty_established_iff (newsMediaCase : FactStatus) (publicInterestPublicityAndOversightOfVaccineViolationsDuty : FactStatus) :
    art12MediaPublicInterestPublicityAndOversightDuty.expected newsMediaCase publicInterestPublicityAndOversightOfVaccineViolationsDuty = .established ↔ (newsMediaCase = .established ∧ publicInterestPublicityAndOversightOfVaccineViolationsDuty = .established) := by
  cases newsMediaCase <;> cases publicInterestPublicityAndOversightOfVaccineViolationsDuty <;> decide

theorem art12_media_public_interest_publicity_and_oversight_duty_negated_iff (newsMediaCase : FactStatus) (publicInterestPublicityAndOversightOfVaccineViolationsDuty : FactStatus) :
    art12MediaPublicInterestPublicityAndOversightDuty.expected newsMediaCase publicInterestPublicityAndOversightOfVaccineViolationsDuty = .negated ↔ (newsMediaCase = .established ∧ publicInterestPublicityAndOversightOfVaccineViolationsDuty = .negated) := by
  cases newsMediaCase <;> cases publicInterestPublicityAndOversightOfVaccineViolationsDuty <;> decide

theorem art12_media_public_interest_publicity_and_oversight_duty_gate_undetermined_witness :
    art12MediaPublicInterestPublicityAndOversightDuty.expected .undetermined .established = .undetermined := by decide

theorem art12_media_public_interest_publicity_and_oversight_duty_provision_article : art12MediaPublicInterestPublicityAndOversightDuty.provision.article = .ordinary 12 := by decide

theorem art12_comprehensive_scientific_objective_fair_reporting_duty_states :
    art12ComprehensiveScientificObjectiveFairReportingDuty.expected .established .established = .established ∧
    art12ComprehensiveScientificObjectiveFairReportingDuty.expected .established .negated = .negated ∧
    art12ComprehensiveScientificObjectiveFairReportingDuty.expected .established .undetermined = .undetermined := by decide

theorem art12_comprehensive_scientific_objective_fair_reporting_duty_established_iff (vaccineRelatedNewsReportingCase : FactStatus) (comprehensiveScientificObjectiveAndFairReportingDuty : FactStatus) :
    art12ComprehensiveScientificObjectiveFairReportingDuty.expected vaccineRelatedNewsReportingCase comprehensiveScientificObjectiveAndFairReportingDuty = .established ↔ (vaccineRelatedNewsReportingCase = .established ∧ comprehensiveScientificObjectiveAndFairReportingDuty = .established) := by
  cases vaccineRelatedNewsReportingCase <;> cases comprehensiveScientificObjectiveAndFairReportingDuty <;> decide

theorem art12_comprehensive_scientific_objective_fair_reporting_duty_negated_iff (vaccineRelatedNewsReportingCase : FactStatus) (comprehensiveScientificObjectiveAndFairReportingDuty : FactStatus) :
    art12ComprehensiveScientificObjectiveFairReportingDuty.expected vaccineRelatedNewsReportingCase comprehensiveScientificObjectiveAndFairReportingDuty = .negated ↔ (vaccineRelatedNewsReportingCase = .established ∧ comprehensiveScientificObjectiveAndFairReportingDuty = .negated) := by
  cases vaccineRelatedNewsReportingCase <;> cases comprehensiveScientificObjectiveAndFairReportingDuty <;> decide

theorem art12_comprehensive_scientific_objective_fair_reporting_duty_gate_undetermined_witness :
    art12ComprehensiveScientificObjectiveFairReportingDuty.expected .undetermined .established = .undetermined := by decide

theorem art12_comprehensive_scientific_objective_fair_reporting_duty_provision_article : art12ComprehensiveScientificObjectiveFairReportingDuty.provision.article = .ordinary 12 := by decide

theorem art13_industry_association_self_regulation_duty_states :
    art13IndustryAssociationSelfRegulationDuty.expected .established .established = .established ∧
    art13IndustryAssociationSelfRegulationDuty.expected .established .negated = .negated ∧
    art13IndustryAssociationSelfRegulationDuty.expected .established .undetermined = .undetermined := by decide

theorem art13_industry_association_self_regulation_duty_established_iff (vaccineIndustryAssociationCase : FactStatus) (selfRegulationIndustryNormsAndIntegritySystemDuty : FactStatus) :
    art13IndustryAssociationSelfRegulationDuty.expected vaccineIndustryAssociationCase selfRegulationIndustryNormsAndIntegritySystemDuty = .established ↔ (vaccineIndustryAssociationCase = .established ∧ selfRegulationIndustryNormsAndIntegritySystemDuty = .established) := by
  cases vaccineIndustryAssociationCase <;> cases selfRegulationIndustryNormsAndIntegritySystemDuty <;> decide

theorem art13_industry_association_self_regulation_duty_negated_iff (vaccineIndustryAssociationCase : FactStatus) (selfRegulationIndustryNormsAndIntegritySystemDuty : FactStatus) :
    art13IndustryAssociationSelfRegulationDuty.expected vaccineIndustryAssociationCase selfRegulationIndustryNormsAndIntegritySystemDuty = .negated ↔ (vaccineIndustryAssociationCase = .established ∧ selfRegulationIndustryNormsAndIntegritySystemDuty = .negated) := by
  cases vaccineIndustryAssociationCase <;> cases selfRegulationIndustryNormsAndIntegritySystemDuty <;> decide

theorem art13_industry_association_self_regulation_duty_gate_undetermined_witness :
    art13IndustryAssociationSelfRegulationDuty.expected .undetermined .established = .undetermined := by decide

theorem art13_industry_association_self_regulation_duty_provision_article : art13IndustryAssociationSelfRegulationDuty.provision.article = .ordinary 13 := by decide

theorem art14_state_research_planning_and_funding_duty_states :
    art14StateResearchPlanningAndFundingDuty.expected .established .established = .established ∧
    art14StateResearchPlanningAndFundingDuty.expected .established .negated = .negated ∧
    art14StateResearchPlanningAndFundingDuty.expected .established .undetermined = .undetermined := by decide

theorem art14_state_research_planning_and_funding_duty_established_iff (diseasePrevalenceAndPopulationImmunityFactorsCase : FactStatus) (researchPlanningNecessaryFundingAndNovelVaccineSupportDuty : FactStatus) :
    art14StateResearchPlanningAndFundingDuty.expected diseasePrevalenceAndPopulationImmunityFactorsCase researchPlanningNecessaryFundingAndNovelVaccineSupportDuty = .established ↔ (diseasePrevalenceAndPopulationImmunityFactorsCase = .established ∧ researchPlanningNecessaryFundingAndNovelVaccineSupportDuty = .established) := by
  cases diseasePrevalenceAndPopulationImmunityFactorsCase <;> cases researchPlanningNecessaryFundingAndNovelVaccineSupportDuty <;> decide

theorem art14_state_research_planning_and_funding_duty_negated_iff (diseasePrevalenceAndPopulationImmunityFactorsCase : FactStatus) (researchPlanningNecessaryFundingAndNovelVaccineSupportDuty : FactStatus) :
    art14StateResearchPlanningAndFundingDuty.expected diseasePrevalenceAndPopulationImmunityFactorsCase researchPlanningNecessaryFundingAndNovelVaccineSupportDuty = .negated ↔ (diseasePrevalenceAndPopulationImmunityFactorsCase = .established ∧ researchPlanningNecessaryFundingAndNovelVaccineSupportDuty = .negated) := by
  cases diseasePrevalenceAndPopulationImmunityFactorsCase <;> cases researchPlanningNecessaryFundingAndNovelVaccineSupportDuty <;> decide

theorem art14_state_research_planning_and_funding_duty_gate_undetermined_witness :
    art14StateResearchPlanningAndFundingDuty.expected .undetermined .established = .undetermined := by decide

theorem art14_state_research_planning_and_funding_duty_provision_article : art14StateResearchPlanningAndFundingDuty.provision.article = .ordinary 14 := by decide

theorem art14_joint_research_on_urgent_vaccines_duty_states :
    art14JointResearchOnUrgentVaccinesDuty.expected .established .established = .established ∧
    art14JointResearchOnUrgentVaccinesDuty.expected .established .negated = .negated ∧
    art14JointResearchOnUrgentVaccinesDuty.expected .established .undetermined = .undetermined := by decide

theorem art14_joint_research_on_urgent_vaccines_duty_established_iff (stateOrganisesHoldersResearchInstitutionsAndMedicalInstitutionsCase : FactStatus) (jointResearchOnUrgentVaccinesDuty : FactStatus) :
    art14JointResearchOnUrgentVaccinesDuty.expected stateOrganisesHoldersResearchInstitutionsAndMedicalInstitutionsCase jointResearchOnUrgentVaccinesDuty = .established ↔ (stateOrganisesHoldersResearchInstitutionsAndMedicalInstitutionsCase = .established ∧ jointResearchOnUrgentVaccinesDuty = .established) := by
  cases stateOrganisesHoldersResearchInstitutionsAndMedicalInstitutionsCase <;> cases jointResearchOnUrgentVaccinesDuty <;> decide

theorem art14_joint_research_on_urgent_vaccines_duty_negated_iff (stateOrganisesHoldersResearchInstitutionsAndMedicalInstitutionsCase : FactStatus) (jointResearchOnUrgentVaccinesDuty : FactStatus) :
    art14JointResearchOnUrgentVaccinesDuty.expected stateOrganisesHoldersResearchInstitutionsAndMedicalInstitutionsCase jointResearchOnUrgentVaccinesDuty = .negated ↔ (stateOrganisesHoldersResearchInstitutionsAndMedicalInstitutionsCase = .established ∧ jointResearchOnUrgentVaccinesDuty = .negated) := by
  cases stateOrganisesHoldersResearchInstitutionsAndMedicalInstitutionsCase <;> cases jointResearchOnUrgentVaccinesDuty <;> decide

theorem art14_joint_research_on_urgent_vaccines_duty_gate_undetermined_witness :
    art14JointResearchOnUrgentVaccinesDuty.expected .undetermined .established = .undetermined := by decide

theorem art14_joint_research_on_urgent_vaccines_duty_provision_article : art14JointResearchOnUrgentVaccinesDuty.provision.article = .ordinary 14 := by decide

theorem art16_clinical_trial_approval_gate_states :
    art16ClinicalTrialApprovalGate.expected .established .established = .established ∧
    art16ClinicalTrialApprovalGate.expected .established .negated = .negated ∧
    art16ClinicalTrialApprovalGate.expected .established .undetermined = .undetermined := by decide

theorem art16_clinical_trial_approval_gate_established_iff (vaccineClinicalTrialToBeConducted : FactStatus) (approvalByStateCouncilDrugAdministrationRequired : FactStatus) :
    art16ClinicalTrialApprovalGate.expected vaccineClinicalTrialToBeConducted approvalByStateCouncilDrugAdministrationRequired = .established ↔ (vaccineClinicalTrialToBeConducted = .established ∧ approvalByStateCouncilDrugAdministrationRequired = .established) := by
  cases vaccineClinicalTrialToBeConducted <;> cases approvalByStateCouncilDrugAdministrationRequired <;> decide

theorem art16_clinical_trial_approval_gate_negated_iff (vaccineClinicalTrialToBeConducted : FactStatus) (approvalByStateCouncilDrugAdministrationRequired : FactStatus) :
    art16ClinicalTrialApprovalGate.expected vaccineClinicalTrialToBeConducted approvalByStateCouncilDrugAdministrationRequired = .negated ↔ (vaccineClinicalTrialToBeConducted = .established ∧ approvalByStateCouncilDrugAdministrationRequired = .negated) := by
  cases vaccineClinicalTrialToBeConducted <;> cases approvalByStateCouncilDrugAdministrationRequired <;> decide

theorem art16_clinical_trial_approval_gate_gate_undetermined_witness :
    art16ClinicalTrialApprovalGate.expected .undetermined .established = .undetermined := by decide

theorem art16_clinical_trial_approval_gate_provision_article : art16ClinicalTrialApprovalGate.provision.article = .ordinary 16 := by decide

theorem art16_qualified_institution_implementation_or_organisation_states :
    art16QualifiedInstitutionImplementationOrOrganisation.expected .established .established .established = .established ∧
    art16QualifiedInstitutionImplementationOrOrganisation.expected .established .negated .negated = .negated ∧
    art16QualifiedInstitutionImplementationOrOrganisation.expected .established .negated .undetermined = .undetermined ∧
    art16QualifiedInstitutionImplementationOrOrganisation.expected .established .established .undetermined = .established := by decide

theorem art16_qualified_institution_implementation_or_organisation_established_iff (vaccineClinicalTrialImplementationCase : FactStatus) (qualifiedTertiaryMedicalInstitutionImplementation : FactStatus) (provincialOrHigherDiseaseControlInstitutionImplementation : FactStatus) :
    art16QualifiedInstitutionImplementationOrOrganisation.expected vaccineClinicalTrialImplementationCase qualifiedTertiaryMedicalInstitutionImplementation provincialOrHigherDiseaseControlInstitutionImplementation = .established ↔ (vaccineClinicalTrialImplementationCase = .established ∧ (qualifiedTertiaryMedicalInstitutionImplementation = .established ∨ provincialOrHigherDiseaseControlInstitutionImplementation = .established)) := by
  cases vaccineClinicalTrialImplementationCase <;> cases qualifiedTertiaryMedicalInstitutionImplementation <;> cases provincialOrHigherDiseaseControlInstitutionImplementation <;> decide

theorem art16_qualified_institution_implementation_or_organisation_negated_iff (vaccineClinicalTrialImplementationCase : FactStatus) (qualifiedTertiaryMedicalInstitutionImplementation : FactStatus) (provincialOrHigherDiseaseControlInstitutionImplementation : FactStatus) :
    art16QualifiedInstitutionImplementationOrOrganisation.expected vaccineClinicalTrialImplementationCase qualifiedTertiaryMedicalInstitutionImplementation provincialOrHigherDiseaseControlInstitutionImplementation = .negated ↔ (vaccineClinicalTrialImplementationCase = .established ∧ (qualifiedTertiaryMedicalInstitutionImplementation = .negated ∧ provincialOrHigherDiseaseControlInstitutionImplementation = .negated)) := by
  cases vaccineClinicalTrialImplementationCase <;> cases qualifiedTertiaryMedicalInstitutionImplementation <;> cases provincialOrHigherDiseaseControlInstitutionImplementation <;> decide

theorem art16_qualified_institution_implementation_or_organisation_gate_undetermined_witness :
    art16QualifiedInstitutionImplementationOrOrganisation.expected .undetermined .established .established = .undetermined := by decide

theorem art16_qualified_institution_implementation_or_organisation_provision_article : art16QualifiedInstitutionImplementationOrOrganisation.provision.article = .ordinary 16 := by decide

theorem art17_sponsor_protocol_and_safety_monitoring_duty_states :
    art17SponsorProtocolAndSafetyMonitoringDuty.expected .established .established = .established ∧
    art17SponsorProtocolAndSafetyMonitoringDuty.expected .established .negated = .negated ∧
    art17SponsorProtocolAndSafetyMonitoringDuty.expected .established .undetermined = .undetermined := by decide

theorem art17_sponsor_protocol_and_safety_monitoring_duty_established_iff (clinicalTrialSponsorAndRiskDegreeCase : FactStatus) (protocolSafetyMonitoringSubjectSelectionAndProtectionDuty : FactStatus) :
    art17SponsorProtocolAndSafetyMonitoringDuty.expected clinicalTrialSponsorAndRiskDegreeCase protocolSafetyMonitoringSubjectSelectionAndProtectionDuty = .established ↔ (clinicalTrialSponsorAndRiskDegreeCase = .established ∧ protocolSafetyMonitoringSubjectSelectionAndProtectionDuty = .established) := by
  cases clinicalTrialSponsorAndRiskDegreeCase <;> cases protocolSafetyMonitoringSubjectSelectionAndProtectionDuty <;> decide

theorem art17_sponsor_protocol_and_safety_monitoring_duty_negated_iff (clinicalTrialSponsorAndRiskDegreeCase : FactStatus) (protocolSafetyMonitoringSubjectSelectionAndProtectionDuty : FactStatus) :
    art17SponsorProtocolAndSafetyMonitoringDuty.expected clinicalTrialSponsorAndRiskDegreeCase protocolSafetyMonitoringSubjectSelectionAndProtectionDuty = .negated ↔ (clinicalTrialSponsorAndRiskDegreeCase = .established ∧ protocolSafetyMonitoringSubjectSelectionAndProtectionDuty = .negated) := by
  cases clinicalTrialSponsorAndRiskDegreeCase <;> cases protocolSafetyMonitoringSubjectSelectionAndProtectionDuty <;> decide

theorem art17_sponsor_protocol_and_safety_monitoring_duty_gate_undetermined_witness :
    art17SponsorProtocolAndSafetyMonitoringDuty.expected .undetermined .established = .undetermined := by decide

theorem art17_sponsor_protocol_and_safety_monitoring_duty_provision_article : art17SponsorProtocolAndSafetyMonitoringDuty.provision.article = .ordinary 17 := by decide

theorem art18_subject_written_informed_consent_duty_states :
    art18SubjectWrittenInformedConsentDuty.expected .established .established = .established ∧
    art18SubjectWrittenInformedConsentDuty.expected .established .negated = .negated ∧
    art18SubjectWrittenInformedConsentDuty.expected .established .undetermined = .undetermined := by decide

theorem art18_subject_written_informed_consent_duty_established_iff (clinicalTrialWithSubjectOfFullCapacityCase : FactStatus) (writtenInformedConsentOfSubjectRequired : FactStatus) :
    art18SubjectWrittenInformedConsentDuty.expected clinicalTrialWithSubjectOfFullCapacityCase writtenInformedConsentOfSubjectRequired = .established ↔ (clinicalTrialWithSubjectOfFullCapacityCase = .established ∧ writtenInformedConsentOfSubjectRequired = .established) := by
  cases clinicalTrialWithSubjectOfFullCapacityCase <;> cases writtenInformedConsentOfSubjectRequired <;> decide

theorem art18_subject_written_informed_consent_duty_negated_iff (clinicalTrialWithSubjectOfFullCapacityCase : FactStatus) (writtenInformedConsentOfSubjectRequired : FactStatus) :
    art18SubjectWrittenInformedConsentDuty.expected clinicalTrialWithSubjectOfFullCapacityCase writtenInformedConsentOfSubjectRequired = .negated ↔ (clinicalTrialWithSubjectOfFullCapacityCase = .established ∧ writtenInformedConsentOfSubjectRequired = .negated) := by
  cases clinicalTrialWithSubjectOfFullCapacityCase <;> cases writtenInformedConsentOfSubjectRequired <;> decide

theorem art18_subject_written_informed_consent_duty_gate_undetermined_witness :
    art18SubjectWrittenInformedConsentDuty.expected .undetermined .established = .undetermined := by decide

theorem art18_subject_written_informed_consent_duty_provision_article : art18SubjectWrittenInformedConsentDuty.provision.article = .ordinary 18 := by decide

theorem art18_guardian_consent_for_incapacitated_subject_states :
    art18GuardianConsentForIncapacitatedSubject.expected .established .established = .established ∧
    art18GuardianConsentForIncapacitatedSubject.expected .established .negated = .negated ∧
    art18GuardianConsentForIncapacitatedSubject.expected .established .undetermined = .undetermined := by decide

theorem art18_guardian_consent_for_incapacitated_subject_established_iff (clinicalTrialWithSubjectWithoutCapacityCase : FactStatus) (writtenInformedConsentOfGuardianRequired : FactStatus) :
    art18GuardianConsentForIncapacitatedSubject.expected clinicalTrialWithSubjectWithoutCapacityCase writtenInformedConsentOfGuardianRequired = .established ↔ (clinicalTrialWithSubjectWithoutCapacityCase = .established ∧ writtenInformedConsentOfGuardianRequired = .established) := by
  cases clinicalTrialWithSubjectWithoutCapacityCase <;> cases writtenInformedConsentOfGuardianRequired <;> decide

theorem art18_guardian_consent_for_incapacitated_subject_negated_iff (clinicalTrialWithSubjectWithoutCapacityCase : FactStatus) (writtenInformedConsentOfGuardianRequired : FactStatus) :
    art18GuardianConsentForIncapacitatedSubject.expected clinicalTrialWithSubjectWithoutCapacityCase writtenInformedConsentOfGuardianRequired = .negated ↔ (clinicalTrialWithSubjectWithoutCapacityCase = .established ∧ writtenInformedConsentOfGuardianRequired = .negated) := by
  cases clinicalTrialWithSubjectWithoutCapacityCase <;> cases writtenInformedConsentOfGuardianRequired <;> decide

theorem art18_guardian_consent_for_incapacitated_subject_gate_undetermined_witness :
    art18GuardianConsentForIncapacitatedSubject.expected .undetermined .established = .undetermined := by decide

theorem art18_guardian_consent_for_incapacitated_subject_provision_article : art18GuardianConsentForIncapacitatedSubject.provision.article = .ordinary 18 := by decide

theorem art18_subject_and_guardian_consent_for_limited_capacity_subject_states :
    art18SubjectAndGuardianConsentForLimitedCapacitySubject.expected .established .established .established = .established ∧
    art18SubjectAndGuardianConsentForLimitedCapacitySubject.expected .established .established .negated = .negated ∧
    art18SubjectAndGuardianConsentForLimitedCapacitySubject.expected .established .established .undetermined = .undetermined := by decide

theorem art18_subject_and_guardian_consent_for_limited_capacity_subject_established_iff (clinicalTrialWithSubjectOfLimitedCapacityCase : FactStatus) (writtenInformedConsentOfSubject : FactStatus) (writtenInformedConsentOfGuardian : FactStatus) :
    art18SubjectAndGuardianConsentForLimitedCapacitySubject.expected clinicalTrialWithSubjectOfLimitedCapacityCase writtenInformedConsentOfSubject writtenInformedConsentOfGuardian = .established ↔ ((clinicalTrialWithSubjectOfLimitedCapacityCase = .established ∧ writtenInformedConsentOfSubject = .established) ∧ (clinicalTrialWithSubjectOfLimitedCapacityCase = .established ∧ writtenInformedConsentOfGuardian = .established)) := by
  cases clinicalTrialWithSubjectOfLimitedCapacityCase <;> cases writtenInformedConsentOfSubject <;> cases writtenInformedConsentOfGuardian <;> decide

theorem art18_subject_and_guardian_consent_for_limited_capacity_subject_negated_iff (clinicalTrialWithSubjectOfLimitedCapacityCase : FactStatus) (writtenInformedConsentOfSubject : FactStatus) (writtenInformedConsentOfGuardian : FactStatus) :
    art18SubjectAndGuardianConsentForLimitedCapacitySubject.expected clinicalTrialWithSubjectOfLimitedCapacityCase writtenInformedConsentOfSubject writtenInformedConsentOfGuardian = .negated ↔ ((clinicalTrialWithSubjectOfLimitedCapacityCase = .established ∧ writtenInformedConsentOfSubject = .negated) ∨ (clinicalTrialWithSubjectOfLimitedCapacityCase = .established ∧ writtenInformedConsentOfGuardian = .negated)) := by
  cases clinicalTrialWithSubjectOfLimitedCapacityCase <;> cases writtenInformedConsentOfSubject <;> cases writtenInformedConsentOfGuardian <;> decide

theorem art18_subject_and_guardian_consent_for_limited_capacity_subject_gate_undetermined_witness :
    art18SubjectAndGuardianConsentForLimitedCapacitySubject.expected .undetermined .established .established = .undetermined := by decide

theorem art18_subject_and_guardian_consent_for_limited_capacity_subject_provision_article : art18SubjectAndGuardianConsentForLimitedCapacitySubject.provision.article = .ordinary 18 := by decide

theorem art19_marketing_approval_and_registration_certificate_gate_states :
    art19MarketingApprovalAndRegistrationCertificateGate.expected .established .established .established = .established ∧
    art19MarketingApprovalAndRegistrationCertificateGate.expected .established .established .negated = .negated ∧
    art19MarketingApprovalAndRegistrationCertificateGate.expected .established .established .undetermined = .undetermined := by decide

theorem art19_marketing_approval_and_registration_certificate_gate_established_iff (vaccineToBeMarketedInChina : FactStatus) (truthfulSufficientReliableDataMaterialsAndSamplesProvided : FactStatus) (approvalByStateCouncilDrugAdministrationAndRegistrationCertificateRequired : FactStatus) :
    art19MarketingApprovalAndRegistrationCertificateGate.expected vaccineToBeMarketedInChina truthfulSufficientReliableDataMaterialsAndSamplesProvided approvalByStateCouncilDrugAdministrationAndRegistrationCertificateRequired = .established ↔ ((vaccineToBeMarketedInChina = .established ∧ truthfulSufficientReliableDataMaterialsAndSamplesProvided = .established) ∧ approvalByStateCouncilDrugAdministrationAndRegistrationCertificateRequired = .established) := by
  cases vaccineToBeMarketedInChina <;> cases truthfulSufficientReliableDataMaterialsAndSamplesProvided <;> cases approvalByStateCouncilDrugAdministrationAndRegistrationCertificateRequired <;> decide

theorem art19_marketing_approval_and_registration_certificate_gate_negated_iff (vaccineToBeMarketedInChina : FactStatus) (truthfulSufficientReliableDataMaterialsAndSamplesProvided : FactStatus) (approvalByStateCouncilDrugAdministrationAndRegistrationCertificateRequired : FactStatus) :
    art19MarketingApprovalAndRegistrationCertificateGate.expected vaccineToBeMarketedInChina truthfulSufficientReliableDataMaterialsAndSamplesProvided approvalByStateCouncilDrugAdministrationAndRegistrationCertificateRequired = .negated ↔ ((vaccineToBeMarketedInChina = .established ∧ truthfulSufficientReliableDataMaterialsAndSamplesProvided = .established) ∧ approvalByStateCouncilDrugAdministrationAndRegistrationCertificateRequired = .negated) := by
  cases vaccineToBeMarketedInChina <;> cases truthfulSufficientReliableDataMaterialsAndSamplesProvided <;> cases approvalByStateCouncilDrugAdministrationAndRegistrationCertificateRequired <;> decide

theorem art19_marketing_approval_and_registration_certificate_gate_gate_undetermined_witness :
    art19MarketingApprovalAndRegistrationCertificateGate.expected .established .undetermined .established = .undetermined ∧
    art19MarketingApprovalAndRegistrationCertificateGate.expected .undetermined .established .established = .undetermined ∧
    art19MarketingApprovalAndRegistrationCertificateGate.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art19_marketing_approval_and_registration_certificate_gate_provision_article : art19MarketingApprovalAndRegistrationCertificateGate.provision.article = .ordinary 19 := by decide

theorem art19_priority_review_for_urgent_or_innovative_vaccines_states :
    art19PriorityReviewForUrgentOrInnovativeVaccines.expected .established .established .established = .established ∧
    art19PriorityReviewForUrgentOrInnovativeVaccines.expected .established .established .negated = .negated ∧
    art19PriorityReviewForUrgentOrInnovativeVaccines.expected .established .established .undetermined = .undetermined := by decide

theorem art19_priority_review_for_urgent_or_innovative_vaccines_established_iff (vaccineUrgentForDiseasePreventionOrControl : FactStatus) (innovativeVaccine : FactStatus) (priorityReviewAndApprovalDuty : FactStatus) :
    art19PriorityReviewForUrgentOrInnovativeVaccines.expected vaccineUrgentForDiseasePreventionOrControl innovativeVaccine priorityReviewAndApprovalDuty = .established ↔ ((vaccineUrgentForDiseasePreventionOrControl = .established ∨ innovativeVaccine = .established) ∧ priorityReviewAndApprovalDuty = .established) := by
  cases vaccineUrgentForDiseasePreventionOrControl <;> cases innovativeVaccine <;> cases priorityReviewAndApprovalDuty <;> decide

theorem art19_priority_review_for_urgent_or_innovative_vaccines_negated_iff (vaccineUrgentForDiseasePreventionOrControl : FactStatus) (innovativeVaccine : FactStatus) (priorityReviewAndApprovalDuty : FactStatus) :
    art19PriorityReviewForUrgentOrInnovativeVaccines.expected vaccineUrgentForDiseasePreventionOrControl innovativeVaccine priorityReviewAndApprovalDuty = .negated ↔ ((vaccineUrgentForDiseasePreventionOrControl = .established ∨ innovativeVaccine = .established) ∧ priorityReviewAndApprovalDuty = .negated) := by
  cases vaccineUrgentForDiseasePreventionOrControl <;> cases innovativeVaccine <;> cases priorityReviewAndApprovalDuty <;> decide

theorem art19_priority_review_for_urgent_or_innovative_vaccines_gate_undetermined_witness :
    art19PriorityReviewForUrgentOrInnovativeVaccines.expected .established .undetermined .established = .established ∧
    art19PriorityReviewForUrgentOrInnovativeVaccines.expected .undetermined .established .established = .established ∧
    art19PriorityReviewForUrgentOrInnovativeVaccines.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art19_priority_review_for_urgent_or_innovative_vaccines_provision_article : art19PriorityReviewForUrgentOrInnovativeVaccines.provision.article = .ordinary 19 := by decide

theorem art20_conditional_approval_authorisation_states :
    art20ConditionalApprovalAuthorisation.expected .established .established .established .established = .established ∧
    art20ConditionalApprovalAuthorisation.expected .established .established .established .negated = .negated ∧
    art20ConditionalApprovalAuthorisation.expected .established .established .established .undetermined = .undetermined := by decide

theorem art20_conditional_approval_authorisation_established_iff (vaccineUrgentForMajorPublicHealthEmergency : FactStatus) (otherUrgentVaccineRecognisedByHealthAuthority : FactStatus) (benefitGreaterThanRiskAssessment : FactStatus) (mayConditionallyApproveVaccineRegistrationApplication : FactStatus) :
    art20ConditionalApprovalAuthorisation.expected vaccineUrgentForMajorPublicHealthEmergency otherUrgentVaccineRecognisedByHealthAuthority benefitGreaterThanRiskAssessment mayConditionallyApproveVaccineRegistrationApplication = .established ↔ (((vaccineUrgentForMajorPublicHealthEmergency = .established ∨ otherUrgentVaccineRecognisedByHealthAuthority = .established) ∧ benefitGreaterThanRiskAssessment = .established) ∧ mayConditionallyApproveVaccineRegistrationApplication = .established) := by
  cases vaccineUrgentForMajorPublicHealthEmergency <;> cases otherUrgentVaccineRecognisedByHealthAuthority <;> cases benefitGreaterThanRiskAssessment <;> cases mayConditionallyApproveVaccineRegistrationApplication <;> decide

theorem art20_conditional_approval_authorisation_gate_undetermined_witness :
    art20ConditionalApprovalAuthorisation.expected .established .established .undetermined .established = .undetermined ∧
    art20ConditionalApprovalAuthorisation.expected .established .undetermined .established .established = .established ∧
    art20ConditionalApprovalAuthorisation.expected .undetermined .established .established .established = .established ∧
    art20ConditionalApprovalAuthorisation.expected .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art20_conditional_approval_authorisation_provision_article : art20ConditionalApprovalAuthorisation.provision.article = .ordinary 20 := by decide

theorem art20_emergency_use_authorisation_states :
    art20EmergencyUseAuthorisation.expected .established .established .established .established = .established ∧
    art20EmergencyUseAuthorisation.expected .established .established .established .negated = .negated ∧
    art20EmergencyUseAuthorisation.expected .established .established .established .undetermined = .undetermined := by decide

theorem art20_emergency_use_authorisation_established_iff (extraordinaryPublicHealthEmergencyOrSeriousThreatToPublicHealth : FactStatus) (healthAuthorityEmergencyUseRecommendationBasedOnInfectiousDiseaseControlNeeds : FactStatus) (drugAdministrationOrganisedDemonstrationConsent : FactStatus) (mayEmergencyUseWithinScopeAndPeriod : FactStatus) :
    art20EmergencyUseAuthorisation.expected extraordinaryPublicHealthEmergencyOrSeriousThreatToPublicHealth healthAuthorityEmergencyUseRecommendationBasedOnInfectiousDiseaseControlNeeds drugAdministrationOrganisedDemonstrationConsent mayEmergencyUseWithinScopeAndPeriod = .established ↔ (((extraordinaryPublicHealthEmergencyOrSeriousThreatToPublicHealth = .established ∧ healthAuthorityEmergencyUseRecommendationBasedOnInfectiousDiseaseControlNeeds = .established) ∧ drugAdministrationOrganisedDemonstrationConsent = .established) ∧ mayEmergencyUseWithinScopeAndPeriod = .established) := by
  cases extraordinaryPublicHealthEmergencyOrSeriousThreatToPublicHealth <;> cases healthAuthorityEmergencyUseRecommendationBasedOnInfectiousDiseaseControlNeeds <;> cases drugAdministrationOrganisedDemonstrationConsent <;> cases mayEmergencyUseWithinScopeAndPeriod <;> decide

theorem art20_emergency_use_authorisation_gate_undetermined_witness :
    art20EmergencyUseAuthorisation.expected .established .established .undetermined .established = .undetermined ∧
    art20EmergencyUseAuthorisation.expected .undetermined .established .established .established = .undetermined ∧
    art20EmergencyUseAuthorisation.expected .established .undetermined .established .established = .undetermined ∧
    art20EmergencyUseAuthorisation.expected .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art20_emergency_use_authorisation_provision_article : art20EmergencyUseAuthorisation.provision.article = .ordinary 20 := by decide

theorem art21_approval_of_process_quality_standard_and_label_states :
    art21ApprovalOfProcessQualityStandardAndLabel.expected .established .established = .established ∧
    art21ApprovalOfProcessQualityStandardAndLabel.expected .established .negated = .negated ∧
    art21ApprovalOfProcessQualityStandardAndLabel.expected .established .undetermined = .undetermined := by decide

theorem art21_approval_of_process_quality_standard_and_label_established_iff (approvalOfVaccineRegistrationApplicationCase : FactStatus) (approvalOfManufacturingProcessQualityStandardAndLabelDuty : FactStatus) :
    art21ApprovalOfProcessQualityStandardAndLabel.expected approvalOfVaccineRegistrationApplicationCase approvalOfManufacturingProcessQualityStandardAndLabelDuty = .established ↔ (approvalOfVaccineRegistrationApplicationCase = .established ∧ approvalOfManufacturingProcessQualityStandardAndLabelDuty = .established) := by
  cases approvalOfVaccineRegistrationApplicationCase <;> cases approvalOfManufacturingProcessQualityStandardAndLabelDuty <;> decide

theorem art21_approval_of_process_quality_standard_and_label_negated_iff (approvalOfVaccineRegistrationApplicationCase : FactStatus) (approvalOfManufacturingProcessQualityStandardAndLabelDuty : FactStatus) :
    art21ApprovalOfProcessQualityStandardAndLabel.expected approvalOfVaccineRegistrationApplicationCase approvalOfManufacturingProcessQualityStandardAndLabelDuty = .negated ↔ (approvalOfVaccineRegistrationApplicationCase = .established ∧ approvalOfManufacturingProcessQualityStandardAndLabelDuty = .negated) := by
  cases approvalOfVaccineRegistrationApplicationCase <;> cases approvalOfManufacturingProcessQualityStandardAndLabelDuty <;> decide

theorem art21_approval_of_process_quality_standard_and_label_gate_undetermined_witness :
    art21ApprovalOfProcessQualityStandardAndLabel.expected .undetermined .established = .undetermined := by decide

theorem art21_approval_of_process_quality_standard_and_label_provision_article : art21ApprovalOfProcessQualityStandardAndLabel.provision.article = .ordinary 21 := by decide

theorem art21_website_publication_of_label_duty_states :
    art21WebsitePublicationOfLabelDuty.expected .established .established = .established ∧
    art21WebsitePublicationOfLabelDuty.expected .established .negated = .negated ∧
    art21WebsitePublicationOfLabelDuty.expected .established .undetermined = .undetermined := by decide

theorem art21_website_publication_of_label_duty_established_iff (approvalOfVaccineRegistrationApplicationCase : FactStatus) (timelyWebsitePublicationOfInstructionsAndLabelDuty : FactStatus) :
    art21WebsitePublicationOfLabelDuty.expected approvalOfVaccineRegistrationApplicationCase timelyWebsitePublicationOfInstructionsAndLabelDuty = .established ↔ (approvalOfVaccineRegistrationApplicationCase = .established ∧ timelyWebsitePublicationOfInstructionsAndLabelDuty = .established) := by
  cases approvalOfVaccineRegistrationApplicationCase <;> cases timelyWebsitePublicationOfInstructionsAndLabelDuty <;> decide

theorem art21_website_publication_of_label_duty_negated_iff (approvalOfVaccineRegistrationApplicationCase : FactStatus) (timelyWebsitePublicationOfInstructionsAndLabelDuty : FactStatus) :
    art21WebsitePublicationOfLabelDuty.expected approvalOfVaccineRegistrationApplicationCase timelyWebsitePublicationOfInstructionsAndLabelDuty = .negated ↔ (approvalOfVaccineRegistrationApplicationCase = .established ∧ timelyWebsitePublicationOfInstructionsAndLabelDuty = .negated) := by
  cases approvalOfVaccineRegistrationApplicationCase <;> cases timelyWebsitePublicationOfInstructionsAndLabelDuty <;> decide

theorem art21_website_publication_of_label_duty_gate_undetermined_witness :
    art21WebsitePublicationOfLabelDuty.expected .undetermined .established = .undetermined := by decide

theorem art21_website_publication_of_label_duty_provision_article : art21WebsitePublicationOfLabelDuty.provision.article = .ordinary 21 := by decide

theorem art22_production_licence_approval_gate_states :
    art22ProductionLicenceApprovalGate.expected .established .established .established = .established ∧
    art22ProductionLicenceApprovalGate.expected .established .established .negated = .negated ∧
    art22ProductionLicenceApprovalGate.expected .established .established .undetermined = .undetermined := by decide

theorem art22_production_licence_approval_gate_established_iff (engagingInVaccineProduction : FactStatus) (approvalByProvincialOrHigherDrugAdministration : FactStatus) (drugProductionLicenceRequired : FactStatus) :
    art22ProductionLicenceApprovalGate.expected engagingInVaccineProduction approvalByProvincialOrHigherDrugAdministration drugProductionLicenceRequired = .established ↔ ((engagingInVaccineProduction = .established ∧ approvalByProvincialOrHigherDrugAdministration = .established) ∧ drugProductionLicenceRequired = .established) := by
  cases engagingInVaccineProduction <;> cases approvalByProvincialOrHigherDrugAdministration <;> cases drugProductionLicenceRequired <;> decide

theorem art22_production_licence_approval_gate_negated_iff (engagingInVaccineProduction : FactStatus) (approvalByProvincialOrHigherDrugAdministration : FactStatus) (drugProductionLicenceRequired : FactStatus) :
    art22ProductionLicenceApprovalGate.expected engagingInVaccineProduction approvalByProvincialOrHigherDrugAdministration drugProductionLicenceRequired = .negated ↔ ((engagingInVaccineProduction = .established ∧ approvalByProvincialOrHigherDrugAdministration = .established) ∧ drugProductionLicenceRequired = .negated) := by
  cases engagingInVaccineProduction <;> cases approvalByProvincialOrHigherDrugAdministration <;> cases drugProductionLicenceRequired <;> decide

theorem art22_production_licence_approval_gate_gate_undetermined_witness :
    art22ProductionLicenceApprovalGate.expected .established .undetermined .established = .undetermined ∧
    art22ProductionLicenceApprovalGate.expected .undetermined .established .established = .undetermined ∧
    art22ProductionLicenceApprovalGate.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art22_production_licence_approval_gate_provision_article : art22ProductionLicenceApprovalGate.provision.article = .ordinary 22 := by decide

theorem art22_additional_production_conditions_states :
    art22AdditionalProductionConditions.expected .established .established .established = .established ∧
    art22AdditionalProductionConditions.expected .established .established .negated = .negated ∧
    art22AdditionalProductionConditions.expected .established .established .undetermined = .undetermined := by decide

theorem art22_additional_production_conditions_established_iff (engagingInVaccineProduction : FactStatus) (drugLawProductionConditionsSatisfied : FactStatus) (additionalThreeStatutoryConditionsRequired : FactStatus) :
    art22AdditionalProductionConditions.expected engagingInVaccineProduction drugLawProductionConditionsSatisfied additionalThreeStatutoryConditionsRequired = .established ↔ ((engagingInVaccineProduction = .established ∧ drugLawProductionConditionsSatisfied = .established) ∧ additionalThreeStatutoryConditionsRequired = .established) := by
  cases engagingInVaccineProduction <;> cases drugLawProductionConditionsSatisfied <;> cases additionalThreeStatutoryConditionsRequired <;> decide

theorem art22_additional_production_conditions_negated_iff (engagingInVaccineProduction : FactStatus) (drugLawProductionConditionsSatisfied : FactStatus) (additionalThreeStatutoryConditionsRequired : FactStatus) :
    art22AdditionalProductionConditions.expected engagingInVaccineProduction drugLawProductionConditionsSatisfied additionalThreeStatutoryConditionsRequired = .negated ↔ ((engagingInVaccineProduction = .established ∧ drugLawProductionConditionsSatisfied = .established) ∧ additionalThreeStatutoryConditionsRequired = .negated) := by
  cases engagingInVaccineProduction <;> cases drugLawProductionConditionsSatisfied <;> cases additionalThreeStatutoryConditionsRequired <;> decide

theorem art22_additional_production_conditions_gate_undetermined_witness :
    art22AdditionalProductionConditions.expected .established .undetermined .established = .undetermined ∧
    art22AdditionalProductionConditions.expected .undetermined .established .established = .undetermined ∧
    art22AdditionalProductionConditions.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art22_additional_production_conditions_provision_article : art22AdditionalProductionConditions.provision.article = .ordinary 22 := by decide

theorem art22_entrusted_production_approval_and_compliance_states :
    (art22EntrustedProductionApprovalAndCompliance.expected .established .established .established .established).1 = .established ∧ (art22EntrustedProductionApprovalAndCompliance.expected .established .established .established .established).2 = .established ∧
    (art22EntrustedProductionApprovalAndCompliance.expected .established .established .negated .established).1 = .negated ∧ (art22EntrustedProductionApprovalAndCompliance.expected .established .established .negated .established).2 = .established ∧
    (art22EntrustedProductionApprovalAndCompliance.expected .established .established .undetermined .established).1 = .undetermined ∧ (art22EntrustedProductionApprovalAndCompliance.expected .established .established .undetermined .established).2 = .established ∧
    (art22EntrustedProductionApprovalAndCompliance.expected .established .established .established .undetermined).1 = .established ∧ (art22EntrustedProductionApprovalAndCompliance.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art22_entrusted_production_approval_and_compliance_components_distinct :
    (art22EntrustedProductionApprovalAndCompliance.expected .established .established .established .negated).1 = .established ∧ (art22EntrustedProductionApprovalAndCompliance.expected .established .established .established .negated).2 = .negated := by decide

theorem art22_entrusted_production_approval_and_compliance_gate_undetermined_witness :
    (art22EntrustedProductionApprovalAndCompliance.expected .undetermined .established .established .established).1 = .undetermined ∧ (art22EntrustedProductionApprovalAndCompliance.expected .undetermined .established .established .established).2 = .established ∧
    (art22EntrustedProductionApprovalAndCompliance.expected .established .undetermined .established .established).1 = .established ∧ (art22EntrustedProductionApprovalAndCompliance.expected .established .undetermined .established .established).2 = .undetermined := by decide

theorem art22_entrusted_production_approval_and_compliance_provision_article : art22EntrustedProductionApprovalAndCompliance.provision.article = .ordinary 22 := by decide

theorem art23_key_personnel_qualification_duty_states :
    art23KeyPersonnelQualificationDuty.expected .established .established = .established ∧
    art23KeyPersonnelQualificationDuty.expected .established .negated = .negated ∧
    art23KeyPersonnelQualificationDuty.expected .established .undetermined = .undetermined := by decide

theorem art23_key_personnel_qualification_duty_established_iff (holderKeyPersonnelCase : FactStatus) (creditRecordAndProfessionalBackgroundDuty : FactStatus) :
    art23KeyPersonnelQualificationDuty.expected holderKeyPersonnelCase creditRecordAndProfessionalBackgroundDuty = .established ↔ (holderKeyPersonnelCase = .established ∧ creditRecordAndProfessionalBackgroundDuty = .established) := by
  cases holderKeyPersonnelCase <;> cases creditRecordAndProfessionalBackgroundDuty <;> decide

theorem art23_key_personnel_qualification_duty_negated_iff (holderKeyPersonnelCase : FactStatus) (creditRecordAndProfessionalBackgroundDuty : FactStatus) :
    art23KeyPersonnelQualificationDuty.expected holderKeyPersonnelCase creditRecordAndProfessionalBackgroundDuty = .negated ↔ (holderKeyPersonnelCase = .established ∧ creditRecordAndProfessionalBackgroundDuty = .negated) := by
  cases holderKeyPersonnelCase <;> cases creditRecordAndProfessionalBackgroundDuty <;> decide

theorem art23_key_personnel_qualification_duty_gate_undetermined_witness :
    art23KeyPersonnelQualificationDuty.expected .undetermined .established = .undetermined := by decide

theorem art23_key_personnel_qualification_duty_provision_article : art23KeyPersonnelQualificationDuty.provision.article = .ordinary 23 := by decide

theorem art23_training_assessment_and_change_reporting_duty_states :
    art23TrainingAssessmentAndChangeReportingDuty.expected .established .established = .established ∧
    art23TrainingAssessmentAndChangeReportingDuty.expected .established .negated = .negated ∧
    art23TrainingAssessmentAndChangeReportingDuty.expected .established .undetermined = .undetermined := by decide

theorem art23_training_assessment_and_change_reporting_duty_established_iff (holderKeyPersonnelTrainingAndChangeCase : FactStatus) (trainingAssessmentAndChangeReportingDuty : FactStatus) :
    art23TrainingAssessmentAndChangeReportingDuty.expected holderKeyPersonnelTrainingAndChangeCase trainingAssessmentAndChangeReportingDuty = .established ↔ (holderKeyPersonnelTrainingAndChangeCase = .established ∧ trainingAssessmentAndChangeReportingDuty = .established) := by
  cases holderKeyPersonnelTrainingAndChangeCase <;> cases trainingAssessmentAndChangeReportingDuty <;> decide

theorem art23_training_assessment_and_change_reporting_duty_negated_iff (holderKeyPersonnelTrainingAndChangeCase : FactStatus) (trainingAssessmentAndChangeReportingDuty : FactStatus) :
    art23TrainingAssessmentAndChangeReportingDuty.expected holderKeyPersonnelTrainingAndChangeCase trainingAssessmentAndChangeReportingDuty = .negated ↔ (holderKeyPersonnelTrainingAndChangeCase = .established ∧ trainingAssessmentAndChangeReportingDuty = .negated) := by
  cases holderKeyPersonnelTrainingAndChangeCase <;> cases trainingAssessmentAndChangeReportingDuty <;> decide

theorem art23_training_assessment_and_change_reporting_duty_gate_undetermined_witness :
    art23TrainingAssessmentAndChangeReportingDuty.expected .undetermined .established = .undetermined := by decide

theorem art23_training_assessment_and_change_reporting_duty_provision_article : art23TrainingAssessmentAndChangeReportingDuty.provision.article = .ordinary 23 := by decide

theorem art24_production_and_inspection_according_to_approved_process_duty_states :
    art24ProductionAndInspectionAccordingToApprovedProcessDuty.expected .established .established = .established ∧
    art24ProductionAndInspectionAccordingToApprovedProcessDuty.expected .established .negated = .negated ∧
    art24ProductionAndInspectionAccordingToApprovedProcessDuty.expected .established .undetermined = .undetermined := by decide

theorem art24_production_and_inspection_according_to_approved_process_duty_established_iff (vaccineProductionAndInspectionCase : FactStatus) (approvedProcessQualityStandardAndGmpComplianceDuty : FactStatus) :
    art24ProductionAndInspectionAccordingToApprovedProcessDuty.expected vaccineProductionAndInspectionCase approvedProcessQualityStandardAndGmpComplianceDuty = .established ↔ (vaccineProductionAndInspectionCase = .established ∧ approvedProcessQualityStandardAndGmpComplianceDuty = .established) := by
  cases vaccineProductionAndInspectionCase <;> cases approvedProcessQualityStandardAndGmpComplianceDuty <;> decide

theorem art24_production_and_inspection_according_to_approved_process_duty_negated_iff (vaccineProductionAndInspectionCase : FactStatus) (approvedProcessQualityStandardAndGmpComplianceDuty : FactStatus) :
    art24ProductionAndInspectionAccordingToApprovedProcessDuty.expected vaccineProductionAndInspectionCase approvedProcessQualityStandardAndGmpComplianceDuty = .negated ↔ (vaccineProductionAndInspectionCase = .established ∧ approvedProcessQualityStandardAndGmpComplianceDuty = .negated) := by
  cases vaccineProductionAndInspectionCase <;> cases approvedProcessQualityStandardAndGmpComplianceDuty <;> decide

theorem art24_production_and_inspection_according_to_approved_process_duty_gate_undetermined_witness :
    art24ProductionAndInspectionAccordingToApprovedProcessDuty.expected .undetermined .established = .undetermined := by decide

theorem art24_production_and_inspection_according_to_approved_process_duty_provision_article : art24ProductionAndInspectionAccordingToApprovedProcessDuty.provision.article = .ordinary 24 := by decide

theorem art24_holder_review_and_inspection_duty_states :
    art24HolderReviewAndInspectionDuty.expected .established .established = .established ∧
    art24HolderReviewAndInspectionDuty.expected .established .negated = .negated ∧
    art24HolderReviewAndInspectionDuty.expected .established .undetermined = .undetermined := by decide

theorem art24_holder_review_and_inspection_duty_established_iff (holderProductionProcessAndVaccineQualityCase : FactStatus) (reviewAndInspectionAccordingToRulesDuty : FactStatus) :
    art24HolderReviewAndInspectionDuty.expected holderProductionProcessAndVaccineQualityCase reviewAndInspectionAccordingToRulesDuty = .established ↔ (holderProductionProcessAndVaccineQualityCase = .established ∧ reviewAndInspectionAccordingToRulesDuty = .established) := by
  cases holderProductionProcessAndVaccineQualityCase <;> cases reviewAndInspectionAccordingToRulesDuty <;> decide

theorem art24_holder_review_and_inspection_duty_negated_iff (holderProductionProcessAndVaccineQualityCase : FactStatus) (reviewAndInspectionAccordingToRulesDuty : FactStatus) :
    art24HolderReviewAndInspectionDuty.expected holderProductionProcessAndVaccineQualityCase reviewAndInspectionAccordingToRulesDuty = .negated ↔ (holderProductionProcessAndVaccineQualityCase = .established ∧ reviewAndInspectionAccordingToRulesDuty = .negated) := by
  cases holderProductionProcessAndVaccineQualityCase <;> cases reviewAndInspectionAccordingToRulesDuty <;> decide

theorem art24_holder_review_and_inspection_duty_gate_undetermined_witness :
    art24HolderReviewAndInspectionDuty.expected .undetermined .established = .undetermined := by decide

theorem art24_holder_review_and_inspection_duty_provision_article : art24HolderReviewAndInspectionDuty.provision.article = .ordinary 24 := by decide

theorem art25_production_quality_management_system_and_data_record_duty_states :
    art25ProductionQualityManagementSystemAndDataRecordDuty.expected .established .established = .established ∧
    art25ProductionQualityManagementSystemAndDataRecordDuty.expected .established .negated = .negated ∧
    art25ProductionQualityManagementSystemAndDataRecordDuty.expected .established .undetermined = .undetermined := by decide

theorem art25_production_quality_management_system_and_data_record_duty_established_iff (holderProductionQualityManagementCase : FactStatus) (completeQualitySystemDeviationManagementAndTruthfulDataRecordDuty : FactStatus) :
    art25ProductionQualityManagementSystemAndDataRecordDuty.expected holderProductionQualityManagementCase completeQualitySystemDeviationManagementAndTruthfulDataRecordDuty = .established ↔ (holderProductionQualityManagementCase = .established ∧ completeQualitySystemDeviationManagementAndTruthfulDataRecordDuty = .established) := by
  cases holderProductionQualityManagementCase <;> cases completeQualitySystemDeviationManagementAndTruthfulDataRecordDuty <;> decide

theorem art25_production_quality_management_system_and_data_record_duty_negated_iff (holderProductionQualityManagementCase : FactStatus) (completeQualitySystemDeviationManagementAndTruthfulDataRecordDuty : FactStatus) :
    art25ProductionQualityManagementSystemAndDataRecordDuty.expected holderProductionQualityManagementCase completeQualitySystemDeviationManagementAndTruthfulDataRecordDuty = .negated ↔ (holderProductionQualityManagementCase = .established ∧ completeQualitySystemDeviationManagementAndTruthfulDataRecordDuty = .negated) := by
  cases holderProductionQualityManagementCase <;> cases completeQualitySystemDeviationManagementAndTruthfulDataRecordDuty <;> decide

theorem art25_production_quality_management_system_and_data_record_duty_gate_undetermined_witness :
    art25ProductionQualityManagementSystemAndDataRecordDuty.expected .undetermined .established = .undetermined := by decide

theorem art25_production_quality_management_system_and_data_record_duty_provision_article : art25ProductionQualityManagementSystemAndDataRecordDuty.provision.article = .ordinary 25 := by decide

end CnLaw.Semantics.Administrative.VaccineAdministration.GeneralAndRegistration
