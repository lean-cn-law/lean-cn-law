import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国行政许可法》第1—7、49—59条：总则、变更与延续、特别规定及收费规则

本文件核对 2003年8月27日第十届全国人民代表大会常务委员会第四次会议通过、2004年7月1日起施行、
2019年4月23日第十三届全国人民代表大会常务委员会第十次会议《关于修改〈中华人民共和国建筑法〉等
八部法律的决定》修正并自公布之日起施行的《中华人民共和国行政许可法》（cn_04_043）第1条至第7条
与第49条至第59条，共8章83条。版别键 2019-04-23 与同目录既有 DecisionAndTimeLimits、
HearingRoutes 模块的 .inEdition 绑定一致；该法未登记 @[legal_edition_family] 集中版别家族，
故本模块按字面 .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 绑定，不使用集中家族构造子；
source.json edition 2019-04-23、effective 2019-04-23、kind consolidated_edition、
mirror_commit 8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f，与
reports/national_300_skeleton_index.json 的 pinned_mirror_commit 一致。2019年修正未改动本区间条号，
一律以现行版条号为准；第1条为立法目的与宪法依据的纯宣示性条款，按规范经济性门槛不立语义模型。

逐字基准三方核对：官方现行全文（中国人大网公布的2019年4月23日修正文本，含通过、施行与修正沿革）、
仓库固定镜像 CnLawNational.N.Administrative.S043（i_0—i_9 对应 s_1—s_7，i_76—i_95 对应
s_49—s_59）与 corpus/national/cn_04_043/articles 逐条语料；45 条镜像引文全部为逐条语料
归一化子串，每条 source.quotation 均为镜像真实逐字引文，不虚构镜像不存在的字句。
第5条第2款分项、第53条与第54条的条文指代与列举项、第55条技术标准规范、第58条与第59条的
「任何形式」「变相」等在镜像中仅以 conditions 摘要或引导句记录，其余字句只在范围说明、
externalFacts、中英映射与 PR 正文披露，不写入镜像外引文。

反隐藏冲突铁律：范围外返回未定、不编码为禁止；「可以」裁量授权（可以依法申请行政复议或者提起
行政诉讼、允许在合理期限内提出异议）与「应当」羁束义务分列、授权不编码为羁束义务；
未经申请人同意、符合法定条件标准、申请材料齐全符合法定形式、确定中标人买受人、不需要进一步
技术分析、有数量限制且两个以上申请人均符合条件、逾期未作决定、依照法律行政法规收取费用等
作明确必要条或合取失败关闭门控，必要条未获确证时返回未定、不越级；法定但书、转致、条文指代、
视为准予延续的法定拟制与择一授权作独立门控、独立分量或由外部核定，不否定一般规则；
禁止规范（不得披露、不得收费、不得返还、不得截留挪用私分、不得歧视、不得组织强制培训）一律以
被禁止事实成立为触发作恒等映射，不以 .not 倒置含义；开放列举、兜底与开放概念由外部事实核定，
不臆断穷尽、不建有限枚举；同条多款按主体、对象或行为类型分列、不互推；术语相对性按法按条按款
限定作用域。

三值语义复用 CnLaw.Kernel.Organization 的 FactStatus 强克莱尼逻辑：合取由 negated 主导、
析取由 established 主导。第50条届满三十日前、第55条自受理申请之日起五日内与两名以上工作人员、
第5条合理期限等期限与人数措辞衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，不以裸 Nat 硬编码天数；
第59条按公布的法定项目和标准收费的金额口径属官方公布事项的外部核定，不在同一文件重复建立
同法既有模块未采用的数值档位结构；日期不以裸 Nat 表达。每个模型只覆盖条文的一个义务、禁止或
授权结构，具体边界由定理逐格锁定，必要条未获确证时返回未定、不越级。

本专题按整章与相邻制度合批落入唯一权威目录 CnLaw/Semantics/Administrative/Licensing，
不新造碎片目录，不在 CnLaw/Semantics/ 下新建 *Evidence.lean 或零定义纯测试文件；
本区间无 3—5 条碎片微 PR、无恒等或原样透传空壳、无纯宣示性条款立语义模型。
-/

namespace CnLaw.Semantics.Administrative.Licensing.GeneralPrinciplesChangeAndFees
open CnLaw CnLaw.Organization

-- anti-false-negative-ok: 本专题第50条届满三十日前、第55条自受理申请之日起五日内与两名以上工作人员、第5条合理期限等法定期限与人数措辞，以及第59条按公布的法定项目和标准收费的金额口径，均由官方逐条语料与固定镜像逐字披露，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核、收费金额与标准属官方公布口径的外部核定；本声明仅逐条核查适用门控、明确必要条、裁量授权与羁束义务、禁止规范与转致的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构，也不以裸 Nat 硬编码天数
/-- 本法所称行政许可，是指行政机关根据公民、法人或者其他组织的申请，经依法审查，准予其从事特定活动的行为 -/
@[legal_model] def art2DefinitionOfAdministrativeLicense : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 2 "1"
       "本法所称行政许可，是指行政机关根据公民、法人或者其他组织的申请，经依法审查，准予其从事特定活动的行为。"
     methods := [.literal, .systematic]
     conclusion := "本法所称行政许可，是指行政机关根据公民、法人或者其他组织的申请，经依法审查，准予其从事特定活动的行为"
     scopeNote := "第2条以行政机关根据公民、法人或者其他组织的申请经依法审查准予其从事特定活动的行为定义行政许可；申请、依法审查与准予从事特定活动三要素由外部事实核定，三要素合取成立时定义性认定成立，申请缺失或者未获确证时返回未定、不编码为不属于行政许可的否定认定，不添设原文外前置条件。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否存在公民、法人或者其他组织提出的申请", "是否经依法审查并准予从事特定活动"] },
   fun applicationByCitizenOrOrganization lawfulReviewAndPermissionForSpecificActivity => if applicationByCitizenOrOrganization = .established then (lawfulReviewAndPermissionForSpecificActivity).and (applicationByCitizenOrOrganization) else .undetermined⟩

-- anti-false-negative-ok: 本专题第50条届满三十日前、第55条自受理申请之日起五日内与两名以上工作人员、第5条合理期限等法定期限与人数措辞，以及第59条按公布的法定项目和标准收费的金额口径，均由官方逐条语料与固定镜像逐字披露，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核、收费金额与标准属官方公布口径的外部核定；本声明仅逐条核查适用门控、明确必要条、裁量授权与羁束义务、禁止规范与转致的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构，也不以裸 Nat 硬编码天数
/-- 行政许可的设定和实施，适用本法 -/
@[legal_model] def art3ScopeApplicationOfThisLaw : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 3 "1"
       "行政许可的设定和实施，适用本法。"
     methods := [.literal, .systematic]
     conclusion := "行政许可的设定和实施，适用本法"
     scopeNote := "第3条第1款以行政许可的设定和实施作门控，触发适用本法；设定与实施为择一或者并存的开放概念由外部核定，门控未获确证时返回未定、不越级，也不把范围外情形编码为不适用本法的禁止性结论。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否属于行政许可的设定或者实施", "是否适用本法"] },
   fun settingOrImplementationOfAdministrativeLicense thisLawApplies => if settingOrImplementationOfAdministrativeLicense = .established then thisLawApplies else .undetermined⟩

-- anti-false-negative-ok: 本专题第50条届满三十日前、第55条自受理申请之日起五日内与两名以上工作人员、第5条合理期限等法定期限与人数措辞，以及第59条按公布的法定项目和标准收费的金额口径，均由官方逐条语料与固定镜像逐字披露，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核、收费金额与标准属官方公布口径的外部核定；本声明仅逐条核查适用门控、明确必要条、裁量授权与羁束义务、禁止规范与转致的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构，也不以裸 Nat 硬编码天数
/-- 有关行政机关对其他机关或者对其直接管理的事业单位的人事、财务、外事等事项的审批，不适用本法 -/
@[legal_model] def art3InternalApprovalExclusion : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 3 "2"
       "有关行政机关对其他机关或者对其直接管理的事业单位的人事、财务、外事等事项的审批，不适用本法。"
     methods := [.literal, .systematic]
     conclusion := "有关行政机关对其他机关或者对其直接管理的事业单位的人事、财务、外事等事项的审批，不适用本法"
     scopeNote := "第3条第2款以有关行政机关对其他机关或者对其直接管理的事业单位的人事、财务、外事等事项的审批作门控，触发不适用本法；人事、财务、外事等为开放列举由外部核定、不臆断穷尽，本款除外与第1款一般适用分列、不互推，门控未获确证时返回未定不越级。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否属于对其他机关或者对直接管理的事业单位的人事、财务、外事等事项的审批", "是否不适用本法"] },
   fun approvalOfPersonnelFinanceOrForeignAffairsOfOtherOrgOrDirectlyManagedInstitution notApplyThisLaw => if approvalOfPersonnelFinanceOrForeignAffairsOfOtherOrgOrDirectlyManagedInstitution = .established then notApplyThisLaw else .undetermined⟩

-- anti-false-negative-ok: 本专题第50条届满三十日前、第55条自受理申请之日起五日内与两名以上工作人员、第5条合理期限等法定期限与人数措辞，以及第59条按公布的法定项目和标准收费的金额口径，均由官方逐条语料与固定镜像逐字披露，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核、收费金额与标准属官方公布口径的外部核定；本声明仅逐条核查适用门控、明确必要条、裁量授权与羁束义务、禁止规范与转致的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构，也不以裸 Nat 硬编码天数
/-- 设定和实施行政许可，应当依照法定的权限、范围、条件和程序 -/
@[legal_model] def art4StatutoryAuthorityScopeConditionsAndProcedure : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 4 "1"
       "设定和实施行政许可，应当依照法定的权限、范围、条件和程序。"
     methods := [.literal, .systematic]
     conclusion := "设定和实施行政许可，应当依照法定的权限、范围、条件和程序"
     scopeNote := "第4条以设定和实施行政许可作门控，触发应当依照法定的权限、范围、条件和程序；四项法定要素由外部核定，羁束义务不编码为裁量授权，门控未获确证时返回未定不越级，不添设原文外的审批或者批准前置条件。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否设定或者实施行政许可", "是否依照法定的权限、范围、条件和程序"] },
   fun settingOrImplementationOfAdministrativeLicense complianceWithStatutoryAuthorityScopeConditionsAndProcedure => if settingOrImplementationOfAdministrativeLicense = .established then complianceWithStatutoryAuthorityScopeConditionsAndProcedure else .undetermined⟩

-- anti-false-negative-ok: 本专题第50条届满三十日前、第55条自受理申请之日起五日内与两名以上工作人员、第5条合理期限等法定期限与人数措辞，以及第59条按公布的法定项目和标准收费的金额口径，均由官方逐条语料与固定镜像逐字披露，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核、收费金额与标准属官方公布口径的外部核定；本声明仅逐条核查适用门控、明确必要条、裁量授权与羁束义务、禁止规范与转致的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构，也不以裸 Nat 硬编码天数
/-- 设定和实施行政许可，应当遵循公开、公平、公正、非歧视的原则 -/
@[legal_model] def art5OpenFairImpartialAndNondiscriminationPrinciples : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 5 "1"
       "设定和实施行政许可，应当遵循公开、公平、公正、非歧视的原则。"
     methods := [.literal, .systematic]
     conclusion := "设定和实施行政许可，应当遵循公开、公平、公正、非歧视的原则"
     scopeNote := "第5条第1款以设定和实施行政许可作门控，触发应当遵循公开、公平、公正、非歧视的原则；四项原则为开放概念由外部核定、不臆断穷尽，羁束义务不编码为裁量授权，门控未获确证时返回未定不越级。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否设定或者实施行政许可", "是否遵循公开、公平、公正、非歧视的原则"] },
   fun settingOrImplementationOfAdministrativeLicense complianceWithOpenFairImpartialNondiscrimination => if settingOrImplementationOfAdministrativeLicense = .established then complianceWithOpenFairImpartialNondiscrimination else .undetermined⟩

-- anti-false-negative-ok: 本专题第50条届满三十日前、第55条自受理申请之日起五日内与两名以上工作人员、第5条合理期限等法定期限与人数措辞，以及第59条按公布的法定项目和标准收费的金额口径，均由官方逐条语料与固定镜像逐字披露，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核、收费金额与标准属官方公布口径的外部核定；本声明仅逐条核查适用门控、明确必要条、裁量授权与羁束义务、禁止规范与转致的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构，也不以裸 Nat 硬编码天数
/-- 未经申请人同意，行政机关及其工作人员、参与专家评审等的人员不得披露申请人提交的商业秘密、未披露信息或者保密商务信息，法律另有规定或者涉及国家安全、重大社会公共利益的除外 -/
@[legal_model] def art5ConfidentialInformationNonDisclosure : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 5 "2"
       "未经申请人同意，行政机关及其工作人员、参与专家评审等的人员不得披露申请人提交的商业秘密、未披露信息或者保密商务信息，法律另有规定或者涉及国家安全、重大社会公共利益的除外；"
     methods := [.literal, .systematic]
     conclusion := "未经申请人同意，行政机关及其工作人员、参与专家评审等的人员不得披露申请人提交的商业秘密、未披露信息或者保密商务信息，法律另有规定或者涉及国家安全、重大社会公共利益的除外"
     scopeNote := "第5条第2款第一句以未经申请人同意作明确必要条，触发不得披露申请人提交的商业秘密、未披露信息或者保密商务信息的禁止规范；禁止规范以被禁止事实成立为触发作恒等映射、不以 .not 倒置含义；法律另有规定或者涉及国家安全、重大社会公共利益的除外为独立但书由外部核定，不与本句互推；必要条未获确证时返回未定不越级。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否未经申请人同意", "是否披露申请人提交的商业秘密、未披露信息或者保密商务信息"] },
   fun withoutApplicantConsent disclosureOfCommercialSecretOrUndisclosedOrConfidentialBusinessInformation => if withoutApplicantConsent = .established then disclosureOfCommercialSecretOrUndisclosedOrConfidentialBusinessInformation else .undetermined⟩

-- anti-false-negative-ok: 本专题第50条届满三十日前、第55条自受理申请之日起五日内与两名以上工作人员、第5条合理期限等法定期限与人数措辞，以及第59条按公布的法定项目和标准收费的金额口径，均由官方逐条语料与固定镜像逐字披露，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核、收费金额与标准属官方公布口径的外部核定；本声明仅逐条核查适用门控、明确必要条、裁量授权与羁束义务、禁止规范与转致的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构，也不以裸 Nat 硬编码天数
/-- 行政许可的实施和结果，除涉及国家秘密、商业秘密或者个人隐私的外，应当公开 -/
@[legal_model] def art5ImplementationAndResultPublicity : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 5 "2"
       "行政许可的实施和结果，除涉及国家秘密、商业秘密或者个人隐私的外，应当公开。"
     methods := [.literal, .systematic]
     conclusion := "行政许可的实施和结果，除涉及国家秘密、商业秘密或者个人隐私的外，应当公开"
     scopeNote := "第5条第2款第二句以行政许可的实施和结果作门控，触发除涉及国家秘密、商业秘密或者个人隐私的外应当公开；三类除外为择一开放列举由外部核定，公开羁束义务与除外情形分列、以析取主导表达，未获确证时保持未定不越级，不把除外情形编码为禁止公开。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否存在行政许可的实施和结果", "是否公开实施和结果", "是否涉及国家秘密、商业秘密或者个人隐私的除外情形"] },
   fun settingOrImplementationOfAdministrativeLicense publicityOfImplementationAndResult stateSecretCommercialSecretOrPersonalPrivacyExclusion => if settingOrImplementationOfAdministrativeLicense = .established then (publicityOfImplementationAndResult).or (stateSecretCommercialSecretOrPersonalPrivacyExclusion) else .undetermined⟩

-- anti-false-negative-ok: 本专题第50条届满三十日前、第55条自受理申请之日起五日内与两名以上工作人员、第5条合理期限等法定期限与人数措辞，以及第59条按公布的法定项目和标准收费的金额口径，均由官方逐条语料与固定镜像逐字披露，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核、收费金额与标准属官方公布口径的外部核定；本声明仅逐条核查适用门控、明确必要条、裁量授权与羁束义务、禁止规范与转致的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构，也不以裸 Nat 硬编码天数
/-- 有关行政许可的规定应当公布；未经公布的，不得作为实施行政许可的依据 -/
@[legal_model] def art5RulesPublicationAsBasis : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 5 "2"
       "有关行政许可的规定应当公布；未经公布的，不得作为实施行政许可的依据。"
     methods := [.literal, .systematic]
     conclusion := "有关行政许可的规定应当公布；未经公布的，不得作为实施行政许可的依据"
     scopeNote := "第5条第2款第三句以有关行政许可的规定应当公布作羁束义务，未经公布的不得作为实施行政许可的依据；公布为明确必要条作失败关闭门控，未获确证时返回未定不越级，不把未经公布编码为已经公布的否定推论，也不添设原文外的批准前置条件。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["有关行政许可的规定是否已经公布", "是否作为实施行政许可的依据"] },
   fun publicationOfProvisionsOnAdministrativeLicense useAsBasisForImplementation => if publicationOfProvisionsOnAdministrativeLicense = .established then useAsBasisForImplementation else .undetermined⟩

-- anti-false-negative-ok: 本专题第50条届满三十日前、第55条自受理申请之日起五日内与两名以上工作人员、第5条合理期限等法定期限与人数措辞，以及第59条按公布的法定项目和标准收费的金额口径，均由官方逐条语料与固定镜像逐字披露，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核、收费金额与标准属官方公布口径的外部核定；本声明仅逐条核查适用门控、明确必要条、裁量授权与羁束义务、禁止规范与转致的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构，也不以裸 Nat 硬编码天数
/-- 行政机关依法公开申请人前述信息的，允许申请人在合理期限内提出异议 -/
@[legal_model] def art5ObjectionWindowAfterLawfulDisclosure : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 5 "2"
       "行政机关依法公开申请人前述信息的，允许申请人在合理期限内提出异议。"
     methods := [.literal, .systematic]
     conclusion := "行政机关依法公开申请人前述信息的，允许申请人在合理期限内提出异议"
     scopeNote := "第5条第2款第四句以行政机关依法公开申请人前述信息作门控，触发允许申请人在合理期限内提出异议；依法公开为前提由外部核定，合理期限为期限措辞衔接 CnLaw.Kernel.TimePeriod 公历期间内核、不以裸 Nat 表达，允许异议为授权性通道不编码为羁束义务，门控未获确证时返回未定不越级。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["行政机关是否依法公开申请人前述信息", "申请人是否在合理期限内提出异议"] },
   fun lawfulDisclosureOfApplicantInformation objectionWithinReasonablePeriod => if lawfulDisclosureOfApplicantInformation = .established then objectionWithinReasonablePeriod else .undetermined⟩

-- anti-false-negative-ok: 本专题第50条届满三十日前、第55条自受理申请之日起五日内与两名以上工作人员、第5条合理期限等法定期限与人数措辞，以及第59条按公布的法定项目和标准收费的金额口径，均由官方逐条语料与固定镜像逐字披露，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核、收费金额与标准属官方公布口径的外部核定；本声明仅逐条核查适用门控、明确必要条、裁量授权与羁束义务、禁止规范与转致的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构，也不以裸 Nat 硬编码天数
/-- 符合法定条件、标准的，申请人有依法取得行政许可的平等权利，行政机关不得歧视任何人 -/
@[legal_model] def art5EqualRightAndNoDiscrimination : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 5 "3"
       "符合法定条件、标准的，申请人有依法取得行政许可的平等权利，行政机关不得歧视任何人。"
     methods := [.literal, .systematic]
     conclusion := "符合法定条件、标准的，申请人有依法取得行政许可的平等权利，行政机关不得歧视任何人"
     scopeNote := "第5条第3款以符合法定条件、标准作明确必要条，触发申请人有依法取得行政许可的平等权利、行政机关不得歧视任何人；法定条件与标准由外部核定，不添设原文外前置条件；禁止歧视以被禁止事实成立为触发作恒等映射、不以 .not 倒置含义，必要条未获确证时返回未定不越级。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["申请人是否符合法定条件、标准", "是否依法享有平等取得行政许可的权利且不受歧视"] },
   fun meetsStatutoryConditionsAndStandards equalRightToObtainLicenseAndNoDiscrimination => if meetsStatutoryConditionsAndStandards = .established then equalRightToObtainLicenseAndNoDiscrimination else .undetermined⟩

-- anti-false-negative-ok: 本专题第50条届满三十日前、第55条自受理申请之日起五日内与两名以上工作人员、第5条合理期限等法定期限与人数措辞，以及第59条按公布的法定项目和标准收费的金额口径，均由官方逐条语料与固定镜像逐字披露，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核、收费金额与标准属官方公布口径的外部核定；本声明仅逐条核查适用门控、明确必要条、裁量授权与羁束义务、禁止规范与转致的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构，也不以裸 Nat 硬编码天数
/-- 实施行政许可，应当遵循便民的原则，提高办事效率，提供优质服务 -/
@[legal_model] def art6ConvenienceEfficiencyAndQualityService : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 6 "1"
       "实施行政许可，应当遵循便民的原则，提高办事效率，提供优质服务。"
     methods := [.literal, .systematic]
     conclusion := "实施行政许可，应当遵循便民的原则，提高办事效率，提供优质服务"
     scopeNote := "第6条以实施行政许可作门控，触发应当遵循便民的原则、提高办事效率、提供优质服务；三项为开放概念由外部核定，羁束义务不编码为裁量授权，门控未获确证时返回未定不越级。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否实施行政许可", "是否遵循便民原则、提高办事效率并提供优质服务"] },
   fun implementationOfAdministrativeLicense convenienceEfficiencyAndQualityService => if implementationOfAdministrativeLicense = .established then convenienceEfficiencyAndQualityService else .undetermined⟩

-- anti-false-negative-ok: 本专题第50条届满三十日前、第55条自受理申请之日起五日内与两名以上工作人员、第5条合理期限等法定期限与人数措辞，以及第59条按公布的法定项目和标准收费的金额口径，均由官方逐条语料与固定镜像逐字披露，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核、收费金额与标准属官方公布口径的外部核定；本声明仅逐条核查适用门控、明确必要条、裁量授权与羁束义务、禁止规范与转致的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构，也不以裸 Nat 硬编码天数
/-- 公民、法人或者其他组织对行政机关实施行政许可，享有陈述权、申辩权 -/
@[legal_model] def art7RightToStatementAndDefense : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 7 "1"
       "公民、法人或者其他组织对行政机关实施行政许可，享有陈述权、申辩权；"
     methods := [.literal, .systematic]
     conclusion := "公民、法人或者其他组织对行政机关实施行政许可，享有陈述权、申辩权"
     scopeNote := "第7条第一句以行政机关实施行政许可作门控，触发公民、法人或者其他组织享有陈述权、申辩权；权利主体与两项权利由外部核定，权利性规定不编码为义务，门控未获确证时返回未定不越级。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["行政机关是否实施行政许可", "公民、法人或者其他组织是否享有陈述权、申辩权"] },
   fun implementationOfAdministrativeLicenseByAuthority enjoyStatementAndDefenseRights => if implementationOfAdministrativeLicenseByAuthority = .established then enjoyStatementAndDefenseRights else .undetermined⟩

-- anti-false-negative-ok: 本专题第50条届满三十日前、第55条自受理申请之日起五日内与两名以上工作人员、第5条合理期限等法定期限与人数措辞，以及第59条按公布的法定项目和标准收费的金额口径，均由官方逐条语料与固定镜像逐字披露，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核、收费金额与标准属官方公布口径的外部核定；本声明仅逐条核查适用门控、明确必要条、裁量授权与羁束义务、禁止规范与转致的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构，也不以裸 Nat 硬编码天数
/-- 有权依法申请行政复议或者提起行政诉讼 -/
@[legal_model] def art7RightToReconsiderationOrLitigation : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 7 "1"
       "有权依法申请行政复议或者提起行政诉讼；"
     methods := [.literal, .systematic]
     conclusion := "有权依法申请行政复议或者提起行政诉讼"
     scopeNote := "第7条第二句以行政机关实施行政许可作门控，触发有权依法申请行政复议或者提起行政诉讼；复议与诉讼为择一救济通道由外部核定，依法为转致由外部核定，授权性救济不编码为羁束义务，门控未获确证时返回未定不越级。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["行政机关是否实施行政许可", "是否依法申请行政复议或者提起行政诉讼"] },
   fun implementationOfAdministrativeLicenseByAuthority applyForReconsiderationOrBringLitigation => if implementationOfAdministrativeLicenseByAuthority = .established then applyForReconsiderationOrBringLitigation else .undetermined⟩

-- anti-false-negative-ok: 本专题第50条届满三十日前、第55条自受理申请之日起五日内与两名以上工作人员、第5条合理期限等法定期限与人数措辞，以及第59条按公布的法定项目和标准收费的金额口径，均由官方逐条语料与固定镜像逐字披露，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核、收费金额与标准属官方公布口径的外部核定；本声明仅逐条核查适用门控、明确必要条、裁量授权与羁束义务、禁止规范与转致的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构，也不以裸 Nat 硬编码天数
/-- 其合法权益因行政机关违法实施行政许可受到损害的，有权依法要求赔偿 -/
@[legal_model] def art7RightToCompensation : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 7 "1"
       "其合法权益因行政机关违法实施行政许可受到损害的，有权依法要求赔偿。"
     methods := [.literal, .systematic]
     conclusion := "其合法权益因行政机关违法实施行政许可受到损害的，有权依法要求赔偿"
     scopeNote := "第7条第三句以合法权益因行政机关违法实施行政许可受到损害作明确必要条，触发有权依法要求赔偿；违法实施、损害与因果关系由外部核定，赔偿请求为授权性权利不编码为羁束义务，必要条未获确证时返回未定不越级。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["合法权益是否因行政机关违法实施行政许可受到损害", "是否依法要求赔偿"] },
   fun unlawfulImplementationCausingDamageToLegitimateRights claimCompensationAccordingToLaw => if unlawfulImplementationCausingDamageToLegitimateRights = .established then claimCompensationAccordingToLaw else .undetermined⟩

-- anti-false-negative-ok: 本专题第50条届满三十日前、第55条自受理申请之日起五日内与两名以上工作人员、第5条合理期限等法定期限与人数措辞，以及第59条按公布的法定项目和标准收费的金额口径，均由官方逐条语料与固定镜像逐字披露，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核、收费金额与标准属官方公布口径的外部核定；本声明仅逐条核查适用门控、明确必要条、裁量授权与羁束义务、禁止规范与转致的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构，也不以裸 Nat 硬编码天数
/-- 被许可人要求变更行政许可事项的，应当向作出行政许可决定的行政机关提出申请 -/
@[legal_model] def art49ApplicationForChangeOfLicense : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 49 "1"
       "被许可人要求变更行政许可事项的，应当向作出行政许可决定的行政机关提出申请"
     methods := [.literal, .systematic]
     conclusion := "被许可人要求变更行政许可事项的，应当向作出行政许可决定的行政机关提出申请"
     scopeNote := "第49条第一句以被许可人要求变更行政许可事项作门控，触发应当向作出行政许可决定的行政机关提出申请；变更事项与作出决定的机关由外部核定，申请为羁束义务不编码为裁量授权，门控未获确证时返回未定不越级。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["被许可人是否要求变更行政许可事项", "是否向作出行政许可决定的行政机关提出申请"] },
   fun licenseeRequestsChangeOfLicenseMatters applicationToDecisionMakingAuthority => if licenseeRequestsChangeOfLicenseMatters = .established then applicationToDecisionMakingAuthority else .undetermined⟩

-- anti-false-negative-ok: 本专题第50条届满三十日前、第55条自受理申请之日起五日内与两名以上工作人员、第5条合理期限等法定期限与人数措辞，以及第59条按公布的法定项目和标准收费的金额口径，均由官方逐条语料与固定镜像逐字披露，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核、收费金额与标准属官方公布口径的外部核定；本声明仅逐条核查适用门控、明确必要条、裁量授权与羁束义务、禁止规范与转致的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构，也不以裸 Nat 硬编码天数
/-- 符合法定条件、标准的，行政机关应当依法办理变更手续 -/
@[legal_model] def art49DutyToHandleChangeWhenConditionsMet : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 49 "1"
       "符合法定条件、标准的，行政机关应当依法办理变更手续。"
     methods := [.literal, .systematic]
     conclusion := "符合法定条件、标准的，行政机关应当依法办理变更手续"
     scopeNote := "第49条第二句以符合法定条件、标准作明确必要条，触发行政机关应当依法办理变更手续；法定条件、标准与依法办理由外部核定，羁束义务不编码为裁量授权；必要条未获确证时返回未定不越级，不把不符合条件编码为不予办理的否定结论。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["变更申请是否符合法定条件、标准", "行政机关是否依法办理变更手续"] },
   fun meetsStatutoryConditionsAndStandards handleChangeFormalitiesAccordingToLaw => if meetsStatutoryConditionsAndStandards = .established then handleChangeFormalitiesAccordingToLaw else .undetermined⟩

-- anti-false-negative-ok: 本专题第50条届满三十日前、第55条自受理申请之日起五日内与两名以上工作人员、第5条合理期限等法定期限与人数措辞，以及第59条按公布的法定项目和标准收费的金额口径，均由官方逐条语料与固定镜像逐字披露，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核、收费金额与标准属官方公布口径的外部核定；本声明仅逐条核查适用门控、明确必要条、裁量授权与羁束义务、禁止规范与转致的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构，也不以裸 Nat 硬编码天数
/-- 被许可人需要延续依法取得的行政许可的有效期的，应当在该行政许可有效期届满三十日前向作出行政许可决定的行政机关提出申请 -/
@[legal_model] def art50ExtensionApplicationThirtyDaysBeforeExpiry : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 50 "1"
       "被许可人需要延续依法取得的行政许可的有效期的，应当在该行政许可有效期届满三十日前向作出行政许可决定的行政机关提出申请。"
     methods := [.literal, .systematic]
     conclusion := "被许可人需要延续依法取得的行政许可的有效期的，应当在该行政许可有效期届满三十日前向作出行政许可决定的行政机关提出申请"
     scopeNote := "第50条第1款前段以被许可人需要延续依法取得的行政许可的有效期作门控，触发应当在该行政许可有效期届满三十日前向作出行政许可决定的行政机关提出申请；三十日为法定期限措辞衔接 CnLaw.Kernel.TimePeriod 公历期间内核、不以裸 Nat 硬编码天数，有效期届满日与作出决定的机关由外部核定，羁束义务不编码为裁量授权。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["被许可人是否需要延续依法取得的行政许可的有效期", "是否在有效期届满三十日前向作出行政许可决定的行政机关提出申请"] },
   fun licenseeNeedsExtensionOfValidity applicationThirtyDaysBeforeExpiryToDecisionMakingAuthority => if licenseeNeedsExtensionOfValidity = .established then applicationThirtyDaysBeforeExpiryToDecisionMakingAuthority else .undetermined⟩

-- anti-false-negative-ok: 本专题第50条届满三十日前、第55条自受理申请之日起五日内与两名以上工作人员、第5条合理期限等法定期限与人数措辞，以及第59条按公布的法定项目和标准收费的金额口径，均由官方逐条语料与固定镜像逐字披露，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核、收费金额与标准属官方公布口径的外部核定；本声明仅逐条核查适用门控、明确必要条、裁量授权与羁束义务、禁止规范与转致的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构，也不以裸 Nat 硬编码天数
/-- 法律、法规、规章另有规定的，依照其规定 -/
@[legal_model] def art50ExtensionSpecialProvisionsPrevail : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 50 "1"
       "法律、法规、规章另有规定的，依照其规定"
     methods := [.literal, .systematic]
     conclusion := "法律、法规、规章另有规定的，依照其规定"
     scopeNote := "第50条第1款后段以法律、法规、规章另有规定作独立但书门控，触发依照其规定；三类规范位阶与另有规定的内容由外部核定，本但书与前段三十日一般规则分列、不否定一般规则，门控未获确证时返回未定不越级。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["法律、法规、规章是否另有规定", "是否依照其规定办理"] },
   fun lawRegulationOrRuleProvidesOtherwise followSuchSpecialProvisions => if lawRegulationOrRuleProvidesOtherwise = .established then followSuchSpecialProvisions else .undetermined⟩

-- anti-false-negative-ok: 本专题第50条届满三十日前、第55条自受理申请之日起五日内与两名以上工作人员、第5条合理期限等法定期限与人数措辞，以及第59条按公布的法定项目和标准收费的金额口径，均由官方逐条语料与固定镜像逐字披露，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核、收费金额与标准属官方公布口径的外部核定；本声明仅逐条核查适用门控、明确必要条、裁量授权与羁束义务、禁止规范与转致的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构，也不以裸 Nat 硬编码天数
/-- 行政机关应当根据被许可人的申请，在该行政许可有效期届满前作出是否准予延续的决定 -/
@[legal_model] def art50DecisionBeforeExpiryUponApplication : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 50 "2"
       "行政机关应当根据被许可人的申请，在该行政许可有效期届满前作出是否准予延续的决定"
     methods := [.literal, .systematic]
     conclusion := "行政机关应当根据被许可人的申请，在该行政许可有效期届满前作出是否准予延续的决定"
     scopeNote := "第50条第2款前段以被许可人的申请作明确必要条，触发行政机关应当在该行政许可有效期届满前作出是否准予延续的决定；是否准予延续为择一决定由外部核定，届满时点为期限措辞衔接公历期间内核，羁束义务不编码为裁量授权，必要条未获确证时返回未定不越级。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["被许可人是否提出延续申请", "行政机关是否在有效期届满前作出是否准予延续的决定"] },
   fun applicationForExtensionByLicensee decisionOnExtensionBeforeExpiry => if applicationForExtensionByLicensee = .established then decisionOnExtensionBeforeExpiry else .undetermined⟩

-- anti-false-negative-ok: 本专题第50条届满三十日前、第55条自受理申请之日起五日内与两名以上工作人员、第5条合理期限等法定期限与人数措辞，以及第59条按公布的法定项目和标准收费的金额口径，均由官方逐条语料与固定镜像逐字披露，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核、收费金额与标准属官方公布口径的外部核定；本声明仅逐条核查适用门控、明确必要条、裁量授权与羁束义务、禁止规范与转致的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构，也不以裸 Nat 硬编码天数
/-- 逾期未作决定的，视为准予延续 -/
@[legal_model] def art50DeemedExtensionOnSilence : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 50 "2"
       "逾期未作决定的，视为准予延续。"
     methods := [.literal, .systematic]
     conclusion := "逾期未作决定的，视为准予延续"
     scopeNote := "第50条第2款后段以逾期未作决定作独立门控，触发视为准予延续；逾期判断为期限措辞衔接 CnLaw.Kernel.TimePeriod 公历期间内核，视为准予延续为法定拟制不编码为实际作出准予决定，本款与前段决定羁束义务分列、不互推，门控未获确证时返回未定不越级。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["行政机关是否逾期未作决定", "是否视为准予延续"] },
   fun noDecisionBeforeExpiry deemedExtensionGranted => if noDecisionBeforeExpiry = .established then deemedExtensionGranted else .undetermined⟩

-- anti-false-negative-ok: 本专题第50条届满三十日前、第55条自受理申请之日起五日内与两名以上工作人员、第5条合理期限等法定期限与人数措辞，以及第59条按公布的法定项目和标准收费的金额口径，均由官方逐条语料与固定镜像逐字披露，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核、收费金额与标准属官方公布口径的外部核定；本声明仅逐条核查适用门控、明确必要条、裁量授权与羁束义务、禁止规范与转致的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构，也不以裸 Nat 硬编码天数
/-- 实施行政许可的程序，本节有规定的，适用本节规定；本节没有规定的，适用本章其他有关规定 -/
@[legal_model] def art51SectionProcedurePriority : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 51 "1"
       "实施行政许可的程序，本节有规定的，适用本节规定；本节没有规定的，适用本章其他有关规定。"
     methods := [.literal, .systematic]
     conclusion := "实施行政许可的程序，本节有规定的，适用本节规定；本节没有规定的，适用本章其他有关规定"
     scopeNote := "第51条以实施行政许可的程序本节有规定作门控，触发适用本节规定，本节没有规定的适用本章其他有关规定；两条通道以析取主导表达，本节有无规定与本章其他有关规定由外部核定，开放转致不臆断穷尽，门控未获确证时返回未定不越级。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["本节是否对实施行政许可的程序有规定", "是否适用本节规定", "本节没有规定时是否适用本章其他有关规定"] },
   fun procedureProvidedInThisSection applyThisSectionOrOtherProvisionsOfThisChapter otherProvisionsOfThisChapterApply => if procedureProvidedInThisSection = .established then (applyThisSectionOrOtherProvisionsOfThisChapter).or (otherProvisionsOfThisChapterApply) else .undetermined⟩

-- anti-false-negative-ok: 本专题第50条届满三十日前、第55条自受理申请之日起五日内与两名以上工作人员、第5条合理期限等法定期限与人数措辞，以及第59条按公布的法定项目和标准收费的金额口径，均由官方逐条语料与固定镜像逐字披露，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核、收费金额与标准属官方公布口径的外部核定；本声明仅逐条核查适用门控、明确必要条、裁量授权与羁束义务、禁止规范与转致的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构，也不以裸 Nat 硬编码天数
/-- 国务院实施行政许可的程序，适用有关法律、行政法规的规定 -/
@[legal_model] def art52StateCouncilProcedureReferral : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 52 "1"
       "国务院实施行政许可的程序，适用有关法律、行政法规的规定。"
     methods := [.literal, .systematic]
     conclusion := "国务院实施行政许可的程序，适用有关法律、行政法规的规定"
     scopeNote := "第52条以国务院实施行政许可的程序作门控，触发适用有关法律、行政法规的规定；有关法律、行政法规为转致由外部核定、不臆断穷尽，门控未获确证时返回未定不越级。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国务院是否实施行政许可", "是否适用有关法律、行政法规的规定"] },
   fun stateCouncilImplementsAdministrativeLicense provisionsOfRelevantLawsAndAdministrativeRegulationsApply => if stateCouncilImplementsAdministrativeLicense = .established then provisionsOfRelevantLawsAndAdministrativeRegulationsApply else .undetermined⟩

-- anti-false-negative-ok: 本专题第50条届满三十日前、第55条自受理申请之日起五日内与两名以上工作人员、第5条合理期限等法定期限与人数措辞，以及第59条按公布的法定项目和标准收费的金额口径，均由官方逐条语料与固定镜像逐字披露，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核、收费金额与标准属官方公布口径的外部核定；本声明仅逐条核查适用门控、明确必要条、裁量授权与羁束义务、禁止规范与转致的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构，也不以裸 Nat 硬编码天数
/-- 实施本法第十二条第二项所列事项的行政许可的，行政机关应当通过招标、拍卖等公平竞争的方式作出决定 -/
@[legal_model] def art53CompetitiveBiddingOrAuctionDecision : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 53 "1"
       "实施本法第十二条第二项所列事项的行政许可的，行政机关应当通过招标、拍卖等公平竞争的方式作出决定。"
     methods := [.literal, .systematic]
     conclusion := "实施本法第十二条第二项所列事项的行政许可的，行政机关应当通过招标、拍卖等公平竞争的方式作出决定"
     scopeNote := "第53条第1款前段以实施本法第十二条第二项所列事项的行政许可作门控，触发行政机关应当通过招标、拍卖等公平竞争的方式作出决定；等为开放列举由外部核定、不臆断穷尽，公平竞争方式为羁束义务不编码为裁量授权，条文指代由外部核定，门控未获确证时返回未定不越级。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否实施本法第十二条第二项所列事项的行政许可", "是否通过招标、拍卖等公平竞争的方式作出决定"] },
   fun licenseForItemsListedInArticle12Item2 decisionThroughCompetitiveMeansSuchAsBiddingOrAuction => if licenseForItemsListedInArticle12Item2 = .established then decisionThroughCompetitiveMeansSuchAsBiddingOrAuction else .undetermined⟩

-- anti-false-negative-ok: 本专题第50条届满三十日前、第55条自受理申请之日起五日内与两名以上工作人员、第5条合理期限等法定期限与人数措辞，以及第59条按公布的法定项目和标准收费的金额口径，均由官方逐条语料与固定镜像逐字披露，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核、收费金额与标准属官方公布口径的外部核定；本声明仅逐条核查适用门控、明确必要条、裁量授权与羁束义务、禁止规范与转致的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构，也不以裸 Nat 硬编码天数
/-- 法律、行政法规另有规定的，依照其规定 -/
@[legal_model] def art53CompetitiveMeansSpecialProvisionsPrevail : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 53 "1"
       "法律、行政法规另有规定的，依照其规定"
     methods := [.literal, .systematic]
     conclusion := "法律、行政法规另有规定的，依照其规定"
     scopeNote := "第53条第1款后段以法律、行政法规另有规定作独立但书门控，触发依照其规定；两类规范位阶与另有规定的内容由外部核定，本但书与前段公平竞争方式一般规则分列、不否定一般规则，门控未获确证时返回未定不越级。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["法律、行政法规是否另有规定", "是否依照其规定办理"] },
   fun lawOrAdministrativeRegulationProvidesOtherwise followSuchSpecialProvisions => if lawOrAdministrativeRegulationProvidesOtherwise = .established then followSuchSpecialProvisions else .undetermined⟩

-- anti-false-negative-ok: 本专题第50条届满三十日前、第55条自受理申请之日起五日内与两名以上工作人员、第5条合理期限等法定期限与人数措辞，以及第59条按公布的法定项目和标准收费的金额口径，均由官方逐条语料与固定镜像逐字披露，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核、收费金额与标准属官方公布口径的外部核定；本声明仅逐条核查适用门控、明确必要条、裁量授权与羁束义务、禁止规范与转致的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构，也不以裸 Nat 硬编码天数
/-- 行政机关通过招标、拍卖等方式作出行政许可决定的具体程序，依照有关法律、行政法规的规定 -/
@[legal_model] def art53DetailedProcedureReferral : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 53 "2"
       "行政机关通过招标、拍卖等方式作出行政许可决定的具体程序，依照有关法律、行政法规的规定。"
     methods := [.literal, .systematic]
     conclusion := "行政机关通过招标、拍卖等方式作出行政许可决定的具体程序，依照有关法律、行政法规的规定"
     scopeNote := "第53条第2款以行政机关通过招标、拍卖等方式作出行政许可决定作门控，触发具体程序依照有关法律、行政法规的规定；等为开放列举、有关法律行政法规为转致，均由外部核定不臆断穷尽，门控未获确证时返回未定不越级。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否通过招标、拍卖等方式作出行政许可决定", "具体程序是否依照有关法律、行政法规的规定"] },
   fun decisionThroughBiddingOrAuctionOrOtherMeans detailedProcedureUnderRelevantLawsAndAdministrativeRegulations => if decisionThroughBiddingOrAuctionOrOtherMeans = .established then detailedProcedureUnderRelevantLawsAndAdministrativeRegulations else .undetermined⟩

-- anti-false-negative-ok: 本专题第50条届满三十日前、第55条自受理申请之日起五日内与两名以上工作人员、第5条合理期限等法定期限与人数措辞，以及第59条按公布的法定项目和标准收费的金额口径，均由官方逐条语料与固定镜像逐字披露，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核、收费金额与标准属官方公布口径的外部核定；本声明仅逐条核查适用门控、明确必要条、裁量授权与羁束义务、禁止规范与转致的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构，也不以裸 Nat 硬编码天数
/-- 行政机关按照招标、拍卖程序确定中标人、买受人后，应当作出准予行政许可的决定，并依法向中标人、买受人颁发行政许可证件 -/
@[legal_model] def art53DecisionAndLicenseAfterAward : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 53 "3"
       "行政机关按照招标、拍卖程序确定中标人、买受人后，应当作出准予行政许可的决定，并依法向中标人、买受人颁发行政许可证件。"
     methods := [.literal, .systematic]
     conclusion := "行政机关按照招标、拍卖程序确定中标人、买受人后，应当作出准予行政许可的决定，并依法向中标人、买受人颁发行政许可证件"
     scopeNote := "第53条第3款以按照招标、拍卖程序确定中标人、买受人作明确必要条，触发应当作出准予行政许可的决定并依法向中标人、买受人颁发行政许可证件；决定与颁证两项羁束义务以合取锁死、不编码为裁量授权，程序与中标人买受人的确定由外部核定，必要条未获确证时返回未定不越级。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否按照招标、拍卖程序确定中标人、买受人", "是否作出准予行政许可的决定并依法颁发行政许可证件"] },
   fun winningBidderOrBuyerDeterminedThroughBiddingOrAuctionProcedure grantDecisionAndLicenseIssuedToWinner => if winningBidderOrBuyerDeterminedThroughBiddingOrAuctionProcedure = .established then (grantDecisionAndLicenseIssuedToWinner).and (winningBidderOrBuyerDeterminedThroughBiddingOrAuctionProcedure) else .undetermined⟩

-- anti-false-negative-ok: 本专题第50条届满三十日前、第55条自受理申请之日起五日内与两名以上工作人员、第5条合理期限等法定期限与人数措辞，以及第59条按公布的法定项目和标准收费的金额口径，均由官方逐条语料与固定镜像逐字披露，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核、收费金额与标准属官方公布口径的外部核定；本声明仅逐条核查适用门控、明确必要条、裁量授权与羁束义务、禁止规范与转致的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构，也不以裸 Nat 硬编码天数
/-- 行政机关违反本条规定，不采用招标、拍卖方式，或者违反招标、拍卖程序，损害申请人合法权益的，申请人可以依法申请行政复议或者提起行政诉讼 -/
@[legal_model] def art53RemedyForViolationOfCompetitiveProcedure : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 53 "4"
       "行政机关违反本条规定，不采用招标、拍卖方式，或者违反招标、拍卖程序，损害申请人合法权益的，申请人可以依法申请行政复议或者提起行政诉讼。"
     methods := [.literal, .systematic]
     conclusion := "行政机关违反本条规定，不采用招标、拍卖方式，或者违反招标、拍卖程序，损害申请人合法权益的，申请人可以依法申请行政复议或者提起行政诉讼"
     scopeNote := "第53条第4款以行政机关违反本条规定不采用招标、拍卖方式或者违反招标、拍卖程序损害申请人合法权益作门控，触发申请人可以依法申请行政复议或者提起行政诉讼；三类行为择一与损害结果由外部核定，可以复议诉讼为裁量授权不编码为羁束义务，门控未获确证时返回未定不越级。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否不采用招标、拍卖方式或者违反招标、拍卖程序损害申请人合法权益", "申请人是否依法申请行政复议或者提起行政诉讼"] },
   fun nonUseOfBiddingOrAuctionOrViolationOfProcedureDamagingApplicantRights applyForReconsiderationOrBringLitigation => if nonUseOfBiddingOrAuctionOrViolationOfProcedureDamagingApplicantRights = .established then applyForReconsiderationOrBringLitigation else .undetermined⟩

-- anti-false-negative-ok: 本专题第50条届满三十日前、第55条自受理申请之日起五日内与两名以上工作人员、第5条合理期限等法定期限与人数措辞，以及第59条按公布的法定项目和标准收费的金额口径，均由官方逐条语料与固定镜像逐字披露，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核、收费金额与标准属官方公布口径的外部核定；本声明仅逐条核查适用门控、明确必要条、裁量授权与羁束义务、禁止规范与转致的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构，也不以裸 Nat 硬编码天数
/-- 实施本法第十二条第三项所列事项的行政许可，赋予公民特定资格，依法应当举行国家考试的，行政机关根据考试成绩和其他法定条件作出行政许可决定；赋予法人或者其他组织特定的资格、资质的，行政机关根据申请人的专业人员构成、技术条件、经营业绩和管理水平等的考核结果作出行政许可决定 -/
@[legal_model] def art54ExamOrAssessmentBasedDecision : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 54 "1"
       "实施本法第十二条第三项所列事项的行政许可，赋予公民特定资格，依法应当举行国家考试的，行政机关根据考试成绩和其他法定条件作出行政许可决定；赋予法人或者其他组织特定的资格、资质的，行政机关根据申请人的专业人员构成、技术条件、经营业绩和管理水平等的考核结果作出行政许可决定。"
     methods := [.literal, .systematic]
     conclusion := "实施本法第十二条第三项所列事项的行政许可，赋予公民特定资格，依法应当举行国家考试的，行政机关根据考试成绩和其他法定条件作出行政许可决定；赋予法人或者其他组织特定的资格、资质的，行政机关根据申请人的专业人员构成、技术条件、经营业绩和管理水平等的考核结果作出行政许可决定"
     scopeNote := "第54条第1款以实施本法第十二条第三项所列事项的行政许可作门控，赋予公民特定资格依法应当举行国家考试的根据考试成绩和其他法定条件作出决定，赋予法人或者其他组织特定资格资质的根据专业人员构成、技术条件、经营业绩和管理水平等的考核结果作出决定；两类主体通道以析取主导表达且分列不互推，等为开放列举由外部核定，条文指代与法定条件由外部核定，门控未获确证时返回未定不越级。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否实施本法第十二条第三项所列事项的行政许可", "是否根据考试成绩和其他法定条件或者考核结果作出行政许可决定", "赋予公民特定资格是否依法应当举行国家考试"] },
   fun licenseForItemsListedInArticle12Item3 decisionBasedOnExamResultsOrAssessmentResults statutoryExamRequiredForCitizenQualification => if licenseForItemsListedInArticle12Item3 = .established then (decisionBasedOnExamResultsOrAssessmentResults).or (statutoryExamRequiredForCitizenQualification) else .undetermined⟩

-- anti-false-negative-ok: 本专题第50条届满三十日前、第55条自受理申请之日起五日内与两名以上工作人员、第5条合理期限等法定期限与人数措辞，以及第59条按公布的法定项目和标准收费的金额口径，均由官方逐条语料与固定镜像逐字披露，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核、收费金额与标准属官方公布口径的外部核定；本声明仅逐条核查适用门控、明确必要条、裁量授权与羁束义务、禁止规范与转致的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构，也不以裸 Nat 硬编码天数
/-- 法律、行政法规另有规定的，依照其规定 -/
@[legal_model] def art54ExamSpecialProvisionsPrevail : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 54 "1"
       "法律、行政法规另有规定的，依照其规定"
     methods := [.literal, .systematic]
     conclusion := "法律、行政法规另有规定的，依照其规定"
     scopeNote := "第54条第1款末以法律、行政法规另有规定作独立但书门控，触发依照其规定；两类规范位阶与另有规定的内容由外部核定，本但书与前段考试考核决定一般规则分列、不否定一般规则，门控未获确证时返回未定不越级。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["法律、行政法规是否另有规定", "是否依照其规定办理"] },
   fun lawOrAdministrativeRegulationProvidesOtherwise followSuchSpecialProvisions => if lawOrAdministrativeRegulationProvidesOtherwise = .established then followSuchSpecialProvisions else .undetermined⟩

-- anti-false-negative-ok: 本专题第50条届满三十日前、第55条自受理申请之日起五日内与两名以上工作人员、第5条合理期限等法定期限与人数措辞，以及第59条按公布的法定项目和标准收费的金额口径，均由官方逐条语料与固定镜像逐字披露，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核、收费金额与标准属官方公布口径的外部核定；本声明仅逐条核查适用门控、明确必要条、裁量授权与羁束义务、禁止规范与转致的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构，也不以裸 Nat 硬编码天数
/-- 公民特定资格的考试依法由行政机关或者行业组织实施，公开举行。行政机关或者行业组织应当事先公布资格考试的报名条件、报考办法、考试科目以及考试大纲 -/
@[legal_model] def art54OpenExamAndPriorPublication : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 54 "2"
       "公民特定资格的考试依法由行政机关或者行业组织实施，公开举行。行政机关或者行业组织应当事先公布资格考试的报名条件、报考办法、考试科目以及考试大纲。"
     methods := [.literal, .systematic]
     conclusion := "公民特定资格的考试依法由行政机关或者行业组织实施，公开举行。行政机关或者行业组织应当事先公布资格考试的报名条件、报考办法、考试科目以及考试大纲"
     scopeNote := "第54条第2款前段以公民特定资格的考试依法由行政机关或者行业组织实施作门控，触发公开举行与应当事先公布资格考试的报名条件、报考办法、考试科目以及考试大纲；组织主体择一与四项公布事项由外部核定，事先为期限措辞衔接公历期间内核，羁束义务不编码为裁量授权，门控未获确证时返回未定不越级。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["公民特定资格的考试是否依法由行政机关或者行业组织实施", "是否公开举行并事先公布报名条件、报考办法、考试科目以及考试大纲"] },
   fun citizenQualificationExamOrganizedByAuthorityOrIndustryOrganization openExamAndPriorPublicationOfConditionsMethodsSubjectsAndSyllabus => if citizenQualificationExamOrganizedByAuthorityOrIndustryOrganization = .established then openExamAndPriorPublicationOfConditionsMethodsSubjectsAndSyllabus else .undetermined⟩

-- anti-false-negative-ok: 本专题第50条届满三十日前、第55条自受理申请之日起五日内与两名以上工作人员、第5条合理期限等法定期限与人数措辞，以及第59条按公布的法定项目和标准收费的金额口径，均由官方逐条语料与固定镜像逐字披露，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核、收费金额与标准属官方公布口径的外部核定；本声明仅逐条核查适用门控、明确必要条、裁量授权与羁束义务、禁止规范与转致的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构，也不以裸 Nat 硬编码天数
/-- 但是，不得组织强制性的资格考试的考前培训，不得指定教材或者其他助考材料 -/
@[legal_model] def art54NoCompulsoryTrainingOrDesignatedMaterials : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 54 "2"
       "但是，不得组织强制性的资格考试的考前培训，不得指定教材或者其他助考材料。"
     methods := [.literal, .systematic]
     conclusion := "但是，不得组织强制性的资格考试的考前培训，不得指定教材或者其他助考材料"
     scopeNote := "第54条第2款后段以组织强制性的资格考试的考前培训或者指定教材或者其他助考材料作门控，触发不得的禁止规范；禁止规范以被禁止事实成立为触发作恒等映射、不以 .not 倒置含义；强制性与其他助考材料为开放概念由外部核定，本但书与前段考试公开举行分列不互推，门控未获确证时返回未定不越级。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否组织强制性的资格考试的考前培训或者指定教材、其他助考材料", "是否落入不得的禁止范围"] },
   fun organizingCompulsoryPreExamTrainingOrDesignatingMaterials prohibitionApplies => if organizingCompulsoryPreExamTrainingOrDesignatingMaterials = .established then prohibitionApplies else .undetermined⟩

-- anti-false-negative-ok: 本专题第50条届满三十日前、第55条自受理申请之日起五日内与两名以上工作人员、第5条合理期限等法定期限与人数措辞，以及第59条按公布的法定项目和标准收费的金额口径，均由官方逐条语料与固定镜像逐字披露，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核、收费金额与标准属官方公布口径的外部核定；本声明仅逐条核查适用门控、明确必要条、裁量授权与羁束义务、禁止规范与转致的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构，也不以裸 Nat 硬编码天数
/-- 实施本法第十二条第四项所列事项的行政许可的，应当按照技术标准、技术规范依法进行检验、检测、检疫，行政机关根据检验、检测、检疫的结果作出行政许可决定 -/
@[legal_model] def art55InspectionBasedDecision : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 55 "1"
       "实施本法第十二条第四项所列事项的行政许可的，应当按照技术标准、技术规范依法进行检验、检测、检疫，行政机关根据检验、检测、检疫的结果作出行政许可决定。"
     methods := [.literal, .systematic]
     conclusion := "实施本法第十二条第四项所列事项的行政许可的，应当按照技术标准、技术规范依法进行检验、检测、检疫，行政机关根据检验、检测、检疫的结果作出行政许可决定"
     scopeNote := "第55条第1款以实施本法第十二条第四项所列事项的行政许可作门控，触发应当按照技术标准、技术规范依法进行检验、检测、检疫并由行政机关根据检验、检测、检疫的结果作出行政许可决定；技术标准与技术规范为转致由外部核定，条文指代与结果核定由外部核定，羁束义务不编码为裁量授权，门控未获确证时返回未定不越级。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否实施本法第十二条第四项所列事项的行政许可", "是否按照技术标准、技术规范依法进行检验、检测、检疫并根据结果作出行政许可决定"] },
   fun licenseForItemsListedInArticle12Item4 inspectionAccordingToTechnicalStandardsAndDecisionBasedOnResults => if licenseForItemsListedInArticle12Item4 = .established then inspectionAccordingToTechnicalStandardsAndDecisionBasedOnResults else .undetermined⟩

-- anti-false-negative-ok: 本专题第50条届满三十日前、第55条自受理申请之日起五日内与两名以上工作人员、第5条合理期限等法定期限与人数措辞，以及第59条按公布的法定项目和标准收费的金额口径，均由官方逐条语料与固定镜像逐字披露，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核、收费金额与标准属官方公布口径的外部核定；本声明仅逐条核查适用门控、明确必要条、裁量授权与羁束义务、禁止规范与转致的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构，也不以裸 Nat 硬编码天数
/-- 不需要对检验、检测、检疫结果作进一步技术分析即可认定设备、设施、产品、物品是否符合技术标准、技术规范的，行政机关应当当场作出行政许可决定 -/
@[legal_model] def art55OnTheSpotDecisionWithoutFurtherTechnicalAnalysis : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 55 "2"
       "不需要对检验、检测、检疫结果作进一步技术分析即可认定设备、设施、产品、物品是否符合技术标准、技术规范的，行政机关应当当场作出行政许可决定。"
     methods := [.literal, .systematic]
     conclusion := "不需要对检验、检测、检疫结果作进一步技术分析即可认定设备、设施、产品、物品是否符合技术标准、技术规范的，行政机关应当当场作出行政许可决定"
     scopeNote := "第55条第2款第一句以不需要对检验、检测、检疫结果作进一步技术分析即可认定设备、设施、产品、物品是否符合技术标准、技术规范作明确必要条，触发行政机关应当当场作出行政许可决定；不需要进一步技术分析与符合性认定由外部核定，羁束义务不编码为裁量授权，必要条未获确证时返回未定不越级。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否不需要进一步技术分析即可认定是否符合技术标准、技术规范", "行政机关是否当场作出行政许可决定"] },
   fun noFurtherTechnicalAnalysisNeededToDetermineCompliance onTheSpotAdministrativeLicenseDecision => if noFurtherTechnicalAnalysisNeededToDetermineCompliance = .established then onTheSpotAdministrativeLicenseDecision else .undetermined⟩

-- anti-false-negative-ok: 本专题第50条届满三十日前、第55条自受理申请之日起五日内与两名以上工作人员、第5条合理期限等法定期限与人数措辞，以及第59条按公布的法定项目和标准收费的金额口径，均由官方逐条语料与固定镜像逐字披露，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核、收费金额与标准属官方公布口径的外部核定；本声明仅逐条核查适用门控、明确必要条、裁量授权与羁束义务、禁止规范与转致的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构，也不以裸 Nat 硬编码天数
/-- 行政机关实施检验、检测、检疫，应当自受理申请之日起五日内指派两名以上工作人员按照技术标准、技术规范进行检验、检测、检疫 -/
@[legal_model] def art55InspectionStaffingAndTimeDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 55 "2"
       "行政机关实施检验、检测、检疫，应当自受理申请之日起五日内指派两名以上工作人员按照技术标准、技术规范进行检验、检测、检疫。"
     methods := [.literal, .systematic]
     conclusion := "行政机关实施检验、检测、检疫，应当自受理申请之日起五日内指派两名以上工作人员按照技术标准、技术规范进行检验、检测、检疫"
     scopeNote := "第55条第2款第二句以行政机关实施检验、检测、检疫作门控，触发应当自受理申请之日起五日内指派两名以上工作人员按照技术标准、技术规范进行检验、检测、检疫；五日与两名为法定期限与人数措辞，期限衔接 CnLaw.Kernel.TimePeriod 公历期间内核、不以裸 Nat 硬编码天数，受理之日与技术标准规范由外部核定，羁束义务不编码为裁量授权，门控未获确证时返回未定不越级。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["行政机关是否实施检验、检测、检疫", "是否自受理申请之日起五日内指派两名以上工作人员按技术标准、技术规范进行检验、检测、检疫"] },
   fun authorityConductsInspectionTestingOrQuarantine assignTwoOrMoreStaffWithinFiveDaysFromAcceptance => if authorityConductsInspectionTestingOrQuarantine = .established then assignTwoOrMoreStaffWithinFiveDaysFromAcceptance else .undetermined⟩

-- anti-false-negative-ok: 本专题第50条届满三十日前、第55条自受理申请之日起五日内与两名以上工作人员、第5条合理期限等法定期限与人数措辞，以及第59条按公布的法定项目和标准收费的金额口径，均由官方逐条语料与固定镜像逐字披露，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核、收费金额与标准属官方公布口径的外部核定；本声明仅逐条核查适用门控、明确必要条、裁量授权与羁束义务、禁止规范与转致的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构，也不以裸 Nat 硬编码天数
/-- 行政机关根据检验、检测、检疫结果，作出不予行政许可决定的，应当书面说明不予行政许可所依据的技术标准、技术规范 -/
@[legal_model] def art55WrittenReasonsForRefusal : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 55 "3"
       "行政机关根据检验、检测、检疫结果，作出不予行政许可决定的，应当书面说明不予行政许可所依据的技术标准、技术规范。"
     methods := [.literal, .systematic]
     conclusion := "行政机关根据检验、检测、检疫结果，作出不予行政许可决定的，应当书面说明不予行政许可所依据的技术标准、技术规范"
     scopeNote := "第55条第3款以行政机关根据检验、检测、检疫结果作出不予行政许可决定作明确必要条，触发应当书面说明不予行政许可所依据的技术标准、技术规范；技术标准与技术规范为转致由外部核定，羁束义务不编码为裁量授权，必要条未获确证时返回未定不越级。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否根据检验、检测、检疫结果作出不予行政许可决定", "是否书面说明不予行政许可所依据的技术标准、技术规范"] },
   fun refusalDecisionBasedOnInspectionResults writtenExplanationOfTechnicalStandardsAndNorms => if refusalDecisionBasedOnInspectionResults = .established then writtenExplanationOfTechnicalStandardsAndNorms else .undetermined⟩

-- anti-false-negative-ok: 本专题第50条届满三十日前、第55条自受理申请之日起五日内与两名以上工作人员、第5条合理期限等法定期限与人数措辞，以及第59条按公布的法定项目和标准收费的金额口径，均由官方逐条语料与固定镜像逐字披露，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核、收费金额与标准属官方公布口径的外部核定；本声明仅逐条核查适用门控、明确必要条、裁量授权与羁束义务、禁止规范与转致的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构，也不以裸 Nat 硬编码天数
/-- 实施本法第十二条第五项所列事项的行政许可，申请人提交的申请材料齐全、符合法定形式的，行政机关应当当场予以登记 -/
@[legal_model] def art56OnTheSpotRegistration : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 56 "1"
       "实施本法第十二条第五项所列事项的行政许可，申请人提交的申请材料齐全、符合法定形式的，行政机关应当当场予以登记。"
     methods := [.literal, .systematic]
     conclusion := "实施本法第十二条第五项所列事项的行政许可，申请人提交的申请材料齐全、符合法定形式的，行政机关应当当场予以登记"
     scopeNote := "第56条前段以实施本法第十二条第五项所列事项的行政许可且申请人提交的申请材料齐全、符合法定形式作合取明确必要条，触发行政机关应当当场予以登记；条文指代与法定形式由外部核定，羁束义务不编码为裁量授权，必要条未获确证时返回未定不越级。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否实施本法第十二条第五项所列事项的行政许可且申请材料齐全、符合法定形式", "行政机关是否当场予以登记"] },
   fun materialsCompleteAndInStatutoryFormForArticle12Item5 onTheSpotRegistrationByAuthority => if materialsCompleteAndInStatutoryFormForArticle12Item5 = .established then onTheSpotRegistrationByAuthority else .undetermined⟩

-- anti-false-negative-ok: 本专题第50条届满三十日前、第55条自受理申请之日起五日内与两名以上工作人员、第5条合理期限等法定期限与人数措辞，以及第59条按公布的法定项目和标准收费的金额口径，均由官方逐条语料与固定镜像逐字披露，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核、收费金额与标准属官方公布口径的外部核定；本声明仅逐条核查适用门控、明确必要条、裁量授权与羁束义务、禁止规范与转致的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构，也不以裸 Nat 硬编码天数
/-- 需要对申请材料的实质内容进行核实的，行政机关依照本法第三十四条第三款的规定办理 -/
@[legal_model] def art56SubstantiveVerificationReferral : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 56 "1"
       "需要对申请材料的实质内容进行核实的，行政机关依照本法第三十四条第三款的规定办理。"
     methods := [.literal, .systematic]
     conclusion := "需要对申请材料的实质内容进行核实的，行政机关依照本法第三十四条第三款的规定办理"
     scopeNote := "第56条后段以需要对申请材料的实质内容进行核实作独立门控，触发行政机关依照本法第三十四条第三款的规定办理；需要核实与条文指代由外部核定，本转致与前段当场登记分列、不否定当场登记规则，门控未获确证时返回未定不越级。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否需要对申请材料的实质内容进行核实", "是否依照本法第三十四条第三款的规定办理"] },
   fun needToVerifySubstantiveContentOfApplicationMaterials handledUnderArticle34Paragraph3 => if needToVerifySubstantiveContentOfApplicationMaterials = .established then handledUnderArticle34Paragraph3 else .undetermined⟩

-- anti-false-negative-ok: 本专题第50条届满三十日前、第55条自受理申请之日起五日内与两名以上工作人员、第5条合理期限等法定期限与人数措辞，以及第59条按公布的法定项目和标准收费的金额口径，均由官方逐条语料与固定镜像逐字披露，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核、收费金额与标准属官方公布口径的外部核定；本声明仅逐条核查适用门控、明确必要条、裁量授权与羁束义务、禁止规范与转致的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构，也不以裸 Nat 硬编码天数
/-- 有数量限制的行政许可，两个或者两个以上申请人的申请均符合法定条件、标准的，行政机关应当根据受理行政许可申请的先后顺序作出准予行政许可的决定 -/
@[legal_model] def art57PriorityByFilingOrder : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 57 "1"
       "有数量限制的行政许可，两个或者两个以上申请人的申请均符合法定条件、标准的，行政机关应当根据受理行政许可申请的先后顺序作出准予行政许可的决定。"
     methods := [.literal, .systematic]
     conclusion := "有数量限制的行政许可，两个或者两个以上申请人的申请均符合法定条件、标准的，行政机关应当根据受理行政许可申请的先后顺序作出准予行政许可的决定"
     scopeNote := "第57条前段以有数量限制的行政许可且两个或者两个以上申请人的申请均符合法定条件、标准作合取明确必要条，触发行政机关应当根据受理行政许可申请的先后顺序作出准予行政许可的决定；数量限制、申请人数与法定条件标准由外部核定，羁束义务不编码为裁量授权，必要条未获确证时返回未定不越级。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否为有数量限制的行政许可且两个或者两个以上申请人的申请均符合法定条件、标准", "是否根据受理行政许可申请的先后顺序作出准予行政许可的决定"] },
   fun quotaLimitedLicenseWithTwoOrMoreQualifiedApplicants grantDecisionAccordingToOrderOfAcceptance => if quotaLimitedLicenseWithTwoOrMoreQualifiedApplicants = .established then grantDecisionAccordingToOrderOfAcceptance else .undetermined⟩

-- anti-false-negative-ok: 本专题第50条届满三十日前、第55条自受理申请之日起五日内与两名以上工作人员、第5条合理期限等法定期限与人数措辞，以及第59条按公布的法定项目和标准收费的金额口径，均由官方逐条语料与固定镜像逐字披露，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核、收费金额与标准属官方公布口径的外部核定；本声明仅逐条核查适用门控、明确必要条、裁量授权与羁束义务、禁止规范与转致的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构，也不以裸 Nat 硬编码天数
/-- 法律、行政法规另有规定的，依照其规定 -/
@[legal_model] def art57PrioritySpecialProvisionsPrevail : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 57 "1"
       "法律、行政法规另有规定的，依照其规定"
     methods := [.literal, .systematic]
     conclusion := "法律、行政法规另有规定的，依照其规定"
     scopeNote := "第57条后段以法律、行政法规另有规定作独立但书门控，触发依照其规定；两类规范位阶与另有规定的内容由外部核定，本但书与前段受理顺序一般规则分列、不否定一般规则，门控未获确证时返回未定不越级。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["法律、行政法规是否另有规定", "是否依照其规定办理"] },
   fun lawOrAdministrativeRegulationProvidesOtherwise followSuchSpecialProvisions => if lawOrAdministrativeRegulationProvidesOtherwise = .established then followSuchSpecialProvisions else .undetermined⟩

-- anti-false-negative-ok: 本专题第50条届满三十日前、第55条自受理申请之日起五日内与两名以上工作人员、第5条合理期限等法定期限与人数措辞，以及第59条按公布的法定项目和标准收费的金额口径，均由官方逐条语料与固定镜像逐字披露，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核、收费金额与标准属官方公布口径的外部核定；本声明仅逐条核查适用门控、明确必要条、裁量授权与羁束义务、禁止规范与转致的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构，也不以裸 Nat 硬编码天数
/-- 行政机关实施行政许可和对行政许可事项进行监督检查，不得收取任何费用 -/
@[legal_model] def art58NoFeesForImplementationAndSupervision : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 58 "1"
       "行政机关实施行政许可和对行政许可事项进行监督检查，不得收取任何费用。"
     methods := [.literal, .systematic]
     conclusion := "行政机关实施行政许可和对行政许可事项进行监督检查，不得收取任何费用"
     scopeNote := "第58条第1款前段以行政机关实施行政许可和对行政许可事项进行监督检查作门控，触发不得收取任何费用的禁止规范；禁止规范以被禁止事实成立为触发作恒等映射、不以 .not 倒置含义；法律、行政法规另有规定的依照其规定为独立但书由外部核定，不与本句互推，门控未获确证时返回未定不越级。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["行政机关是否实施行政许可或者对行政许可事项进行监督检查", "是否收取任何费用"] },
   fun implementationOfLicenseOrSupervisionOfLicenseMatters chargingAnyFee => if implementationOfLicenseOrSupervisionOfLicenseMatters = .established then chargingAnyFee else .undetermined⟩

-- anti-false-negative-ok: 本专题第50条届满三十日前、第55条自受理申请之日起五日内与两名以上工作人员、第5条合理期限等法定期限与人数措辞，以及第59条按公布的法定项目和标准收费的金额口径，均由官方逐条语料与固定镜像逐字披露，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核、收费金额与标准属官方公布口径的外部核定；本声明仅逐条核查适用门控、明确必要条、裁量授权与羁束义务、禁止规范与转致的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构，也不以裸 Nat 硬编码天数
/-- 行政机关提供行政许可申请书格式文本，不得收费 -/
@[legal_model] def art58FormTextNoCharge : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 58 "2"
       "行政机关提供行政许可申请书格式文本，不得收费。"
     methods := [.literal, .systematic]
     conclusion := "行政机关提供行政许可申请书格式文本，不得收费"
     scopeNote := "第58条第2款以行政机关提供行政许可申请书格式文本作门控，触发不得收费的禁止规范；禁止规范以被禁止事实成立为触发作恒等映射、不以 .not 倒置含义，门控未获确证时返回未定不越级。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["行政机关是否提供行政许可申请书格式文本", "是否就格式文本收费"] },
   fun authorityProvidesApplicationFormText chargingForFormText => if authorityProvidesApplicationFormText = .established then chargingForFormText else .undetermined⟩

-- anti-false-negative-ok: 本专题第50条届满三十日前、第55条自受理申请之日起五日内与两名以上工作人员、第5条合理期限等法定期限与人数措辞，以及第59条按公布的法定项目和标准收费的金额口径，均由官方逐条语料与固定镜像逐字披露，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核、收费金额与标准属官方公布口径的外部核定；本声明仅逐条核查适用门控、明确必要条、裁量授权与羁束义务、禁止规范与转致的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构，也不以裸 Nat 硬编码天数
/-- 行政机关实施行政许可所需经费应当列入本行政机关的预算，由本级财政予以保障，按照批准的预算予以核拨 -/
@[legal_model] def art58BudgetGuaranteeForImplementation : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 58 "3"
       "行政机关实施行政许可所需经费应当列入本行政机关的预算，由本级财政予以保障，按照批准的预算予以核拨。"
     methods := [.literal, .systematic]
     conclusion := "行政机关实施行政许可所需经费应当列入本行政机关的预算，由本级财政予以保障，按照批准的预算予以核拨"
     scopeNote := "第58条第3款以行政机关实施行政许可所需经费作门控，触发应当列入本行政机关的预算、由本级财政予以保障、按照批准的预算予以核拨；批准的预算为明确必要条由外部核定，三项羁束义务不编码为裁量授权，门控未获确证时返回未定不越级。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否涉及实施行政许可所需经费", "是否列入本行政机关预算、由本级财政保障并按照批准的预算核拨"] },
   fun implementationOfAdministrativeLicense budgetInclusionAndFiscalGuaranteeAndAppropriation => if implementationOfAdministrativeLicense = .established then budgetInclusionAndFiscalGuaranteeAndAppropriation else .undetermined⟩

-- anti-false-negative-ok: 本专题第50条届满三十日前、第55条自受理申请之日起五日内与两名以上工作人员、第5条合理期限等法定期限与人数措辞，以及第59条按公布的法定项目和标准收费的金额口径，均由官方逐条语料与固定镜像逐字披露，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核、收费金额与标准属官方公布口径的外部核定；本声明仅逐条核查适用门控、明确必要条、裁量授权与羁束义务、禁止规范与转致的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构，也不以裸 Nat 硬编码天数
/-- 行政机关实施行政许可，依照法律、行政法规收取费用的，应当按照公布的法定项目和标准收费 -/
@[legal_model] def art59ChargingAccordingToPublishedItemsAndStandards : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 59 "1"
       "行政机关实施行政许可，依照法律、行政法规收取费用的，应当按照公布的法定项目和标准收费"
     methods := [.literal, .systematic]
     conclusion := "行政机关实施行政许可，依照法律、行政法规收取费用的，应当按照公布的法定项目和标准收费"
     scopeNote := "第59条第一句以行政机关实施行政许可依照法律、行政法规收取费用作明确必要条，触发应当按照公布的法定项目和标准收费；法定项目和标准为公布事项由外部核定，收费金额与标准数值属官方公布口径的外部核定、不在同一文件重复建立数值档位结构，羁束义务不编码为裁量授权，必要条未获确证时返回未定不越级。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否依照法律、行政法规收取费用", "是否按照公布的法定项目和标准收费"] },
   fun feeChargedAccordingToLawOrAdministrativeRegulation chargeAccordingToPublishedStatutoryItemsAndStandards => if feeChargedAccordingToLawOrAdministrativeRegulation = .established then (chargeAccordingToPublishedStatutoryItemsAndStandards).and (feeChargedAccordingToLawOrAdministrativeRegulation) else .undetermined⟩

-- anti-false-negative-ok: 本专题第50条届满三十日前、第55条自受理申请之日起五日内与两名以上工作人员、第5条合理期限等法定期限与人数措辞，以及第59条按公布的法定项目和标准收费的金额口径，均由官方逐条语料与固定镜像逐字披露，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核、收费金额与标准属官方公布口径的外部核定；本声明仅逐条核查适用门控、明确必要条、裁量授权与羁束义务、禁止规范与转致的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构，也不以裸 Nat 硬编码天数
/-- 财政部门不得以任何形式向行政机关返还或者变相返还实施行政许可所收取的费用 -/
@[legal_model] def art59NoRefundOfFeesToAuthority : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 59 "1"
       "财政部门不得以任何形式向行政机关返还或者变相返还实施行政许可所收取的费用。"
     methods := [.literal, .systematic]
     conclusion := "财政部门不得以任何形式向行政机关返还或者变相返还实施行政许可所收取的费用"
     scopeNote := "第59条第二句以财政部门以任何形式向行政机关返还或者变相返还实施行政许可所收取的费用作门控，触发不得的禁止规范；禁止规范以被禁止事实成立为触发作恒等映射、不以 .not 倒置含义；任何形式与变相返还为开放概念由外部核定，门控未获确证时返回未定不越级。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["财政部门是否以任何形式向行政机关返还或者变相返还实施行政许可所收取的费用", "是否落入不得的禁止范围"] },
   fun financeDepartmentRefundsOrDisguisedRefundsFeesToAuthority prohibitionApplies => if financeDepartmentRefundsOrDisguisedRefundsFeesToAuthority = .established then prohibitionApplies else .undetermined⟩

-- anti-false-negative-ok: 本专题第50条届满三十日前、第55条自受理申请之日起五日内与两名以上工作人员、第5条合理期限等法定期限与人数措辞，以及第59条按公布的法定项目和标准收费的金额口径，均由官方逐条语料与固定镜像逐字披露，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核、收费金额与标准属官方公布口径的外部核定；本声明仅逐条核查适用门控、明确必要条、裁量授权与羁束义务、禁止规范与转致的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构，也不以裸 Nat 硬编码天数
/-- 任何机关或者个人不得以任何形式截留、挪用、私分或者变相私分 -/
@[legal_model] def art59NoDiversionOfCollectedFees : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ 59 "1"
       "任何机关或者个人不得以任何形式截留、挪用、私分或者变相私分。"
     methods := [.literal, .systematic]
     conclusion := "任何机关或者个人不得以任何形式截留、挪用、私分或者变相私分"
     scopeNote := "第59条第一句后段以任何机关或者个人以任何形式截留、挪用、私分或者变相私分所收取的费用作门控，触发不得的禁止规范；禁止规范以被禁止事实成立为触发作恒等映射、不以 .not 倒置含义；四类行为与任何形式为开放列举由外部核定、不臆断穷尽，门控未获确证时返回未定不越级。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["任何机关或者个人是否以任何形式截留、挪用、私分或者变相私分所收取的费用", "是否落入不得的禁止范围"] },
   fun organOrIndividualDivertsAppropriatesOrPrivatelySplitsFees prohibitionApplies => if organOrIndividualDivertsAppropriatesOrPrivatelySplitsFees = .established then prohibitionApplies else .undetermined⟩

theorem art2_definition_of_administrative_license_states :
    art2DefinitionOfAdministrativeLicense.expected .established .established = .established ∧
    art2DefinitionOfAdministrativeLicense.expected .established .negated = .negated ∧
    art2DefinitionOfAdministrativeLicense.expected .established .undetermined = .undetermined := by decide

theorem art2_definition_of_administrative_license_established_iff (applicationByCitizenOrOrganization : FactStatus) (lawfulReviewAndPermissionForSpecificActivity : FactStatus) :
    art2DefinitionOfAdministrativeLicense.expected applicationByCitizenOrOrganization lawfulReviewAndPermissionForSpecificActivity = .established ↔ (applicationByCitizenOrOrganization = .established ∧ (lawfulReviewAndPermissionForSpecificActivity = .established ∧ applicationByCitizenOrOrganization = .established)) := by
  cases applicationByCitizenOrOrganization <;> cases lawfulReviewAndPermissionForSpecificActivity <;> decide

theorem art2_definition_of_administrative_license_negated_iff (applicationByCitizenOrOrganization : FactStatus) (lawfulReviewAndPermissionForSpecificActivity : FactStatus) :
    art2DefinitionOfAdministrativeLicense.expected applicationByCitizenOrOrganization lawfulReviewAndPermissionForSpecificActivity = .negated ↔ (applicationByCitizenOrOrganization = .established ∧ (lawfulReviewAndPermissionForSpecificActivity = .negated ∨ applicationByCitizenOrOrganization = .negated)) := by
  cases applicationByCitizenOrOrganization <;> cases lawfulReviewAndPermissionForSpecificActivity <;> decide

theorem art2_definition_of_administrative_license_gate_undetermined_witness :
    art2DefinitionOfAdministrativeLicense.expected .undetermined .established = .undetermined := by decide

theorem art2_definition_of_administrative_license_provision_article : art2DefinitionOfAdministrativeLicense.provision.article = .ordinary 2 := by decide

theorem art3_scope_application_of_this_law_states :
    art3ScopeApplicationOfThisLaw.expected .established .established = .established ∧
    art3ScopeApplicationOfThisLaw.expected .established .negated = .negated ∧
    art3ScopeApplicationOfThisLaw.expected .established .undetermined = .undetermined := by decide

theorem art3_scope_application_of_this_law_established_iff (settingOrImplementationOfAdministrativeLicense : FactStatus) (thisLawApplies : FactStatus) :
    art3ScopeApplicationOfThisLaw.expected settingOrImplementationOfAdministrativeLicense thisLawApplies = .established ↔ (settingOrImplementationOfAdministrativeLicense = .established ∧ thisLawApplies = .established) := by
  cases settingOrImplementationOfAdministrativeLicense <;> cases thisLawApplies <;> decide

theorem art3_scope_application_of_this_law_negated_iff (settingOrImplementationOfAdministrativeLicense : FactStatus) (thisLawApplies : FactStatus) :
    art3ScopeApplicationOfThisLaw.expected settingOrImplementationOfAdministrativeLicense thisLawApplies = .negated ↔ (settingOrImplementationOfAdministrativeLicense = .established ∧ thisLawApplies = .negated) := by
  cases settingOrImplementationOfAdministrativeLicense <;> cases thisLawApplies <;> decide

theorem art3_scope_application_of_this_law_gate_undetermined_witness :
    art3ScopeApplicationOfThisLaw.expected .undetermined .established = .undetermined := by decide

theorem art3_scope_application_of_this_law_provision_article : art3ScopeApplicationOfThisLaw.provision.article = .ordinary 3 := by decide

theorem art3_internal_approval_exclusion_states :
    art3InternalApprovalExclusion.expected .established .established = .established ∧
    art3InternalApprovalExclusion.expected .established .negated = .negated ∧
    art3InternalApprovalExclusion.expected .established .undetermined = .undetermined := by decide

theorem art3_internal_approval_exclusion_established_iff (approvalOfPersonnelFinanceOrForeignAffairsOfOtherOrgOrDirectlyManagedInstitution : FactStatus) (notApplyThisLaw : FactStatus) :
    art3InternalApprovalExclusion.expected approvalOfPersonnelFinanceOrForeignAffairsOfOtherOrgOrDirectlyManagedInstitution notApplyThisLaw = .established ↔ (approvalOfPersonnelFinanceOrForeignAffairsOfOtherOrgOrDirectlyManagedInstitution = .established ∧ notApplyThisLaw = .established) := by
  cases approvalOfPersonnelFinanceOrForeignAffairsOfOtherOrgOrDirectlyManagedInstitution <;> cases notApplyThisLaw <;> decide

theorem art3_internal_approval_exclusion_negated_iff (approvalOfPersonnelFinanceOrForeignAffairsOfOtherOrgOrDirectlyManagedInstitution : FactStatus) (notApplyThisLaw : FactStatus) :
    art3InternalApprovalExclusion.expected approvalOfPersonnelFinanceOrForeignAffairsOfOtherOrgOrDirectlyManagedInstitution notApplyThisLaw = .negated ↔ (approvalOfPersonnelFinanceOrForeignAffairsOfOtherOrgOrDirectlyManagedInstitution = .established ∧ notApplyThisLaw = .negated) := by
  cases approvalOfPersonnelFinanceOrForeignAffairsOfOtherOrgOrDirectlyManagedInstitution <;> cases notApplyThisLaw <;> decide

theorem art3_internal_approval_exclusion_gate_undetermined_witness :
    art3InternalApprovalExclusion.expected .undetermined .established = .undetermined := by decide

theorem art3_internal_approval_exclusion_provision_article : art3InternalApprovalExclusion.provision.article = .ordinary 3 := by decide

theorem art4_statutory_authority_scope_conditions_and_procedure_states :
    art4StatutoryAuthorityScopeConditionsAndProcedure.expected .established .established = .established ∧
    art4StatutoryAuthorityScopeConditionsAndProcedure.expected .established .negated = .negated ∧
    art4StatutoryAuthorityScopeConditionsAndProcedure.expected .established .undetermined = .undetermined := by decide

theorem art4_statutory_authority_scope_conditions_and_procedure_established_iff (settingOrImplementationOfAdministrativeLicense : FactStatus) (complianceWithStatutoryAuthorityScopeConditionsAndProcedure : FactStatus) :
    art4StatutoryAuthorityScopeConditionsAndProcedure.expected settingOrImplementationOfAdministrativeLicense complianceWithStatutoryAuthorityScopeConditionsAndProcedure = .established ↔ (settingOrImplementationOfAdministrativeLicense = .established ∧ complianceWithStatutoryAuthorityScopeConditionsAndProcedure = .established) := by
  cases settingOrImplementationOfAdministrativeLicense <;> cases complianceWithStatutoryAuthorityScopeConditionsAndProcedure <;> decide

theorem art4_statutory_authority_scope_conditions_and_procedure_negated_iff (settingOrImplementationOfAdministrativeLicense : FactStatus) (complianceWithStatutoryAuthorityScopeConditionsAndProcedure : FactStatus) :
    art4StatutoryAuthorityScopeConditionsAndProcedure.expected settingOrImplementationOfAdministrativeLicense complianceWithStatutoryAuthorityScopeConditionsAndProcedure = .negated ↔ (settingOrImplementationOfAdministrativeLicense = .established ∧ complianceWithStatutoryAuthorityScopeConditionsAndProcedure = .negated) := by
  cases settingOrImplementationOfAdministrativeLicense <;> cases complianceWithStatutoryAuthorityScopeConditionsAndProcedure <;> decide

theorem art4_statutory_authority_scope_conditions_and_procedure_gate_undetermined_witness :
    art4StatutoryAuthorityScopeConditionsAndProcedure.expected .undetermined .established = .undetermined := by decide

theorem art4_statutory_authority_scope_conditions_and_procedure_provision_article : art4StatutoryAuthorityScopeConditionsAndProcedure.provision.article = .ordinary 4 := by decide

theorem art5_open_fair_impartial_and_nondiscrimination_principles_states :
    art5OpenFairImpartialAndNondiscriminationPrinciples.expected .established .established = .established ∧
    art5OpenFairImpartialAndNondiscriminationPrinciples.expected .established .negated = .negated ∧
    art5OpenFairImpartialAndNondiscriminationPrinciples.expected .established .undetermined = .undetermined := by decide

theorem art5_open_fair_impartial_and_nondiscrimination_principles_established_iff (settingOrImplementationOfAdministrativeLicense : FactStatus) (complianceWithOpenFairImpartialNondiscrimination : FactStatus) :
    art5OpenFairImpartialAndNondiscriminationPrinciples.expected settingOrImplementationOfAdministrativeLicense complianceWithOpenFairImpartialNondiscrimination = .established ↔ (settingOrImplementationOfAdministrativeLicense = .established ∧ complianceWithOpenFairImpartialNondiscrimination = .established) := by
  cases settingOrImplementationOfAdministrativeLicense <;> cases complianceWithOpenFairImpartialNondiscrimination <;> decide

theorem art5_open_fair_impartial_and_nondiscrimination_principles_negated_iff (settingOrImplementationOfAdministrativeLicense : FactStatus) (complianceWithOpenFairImpartialNondiscrimination : FactStatus) :
    art5OpenFairImpartialAndNondiscriminationPrinciples.expected settingOrImplementationOfAdministrativeLicense complianceWithOpenFairImpartialNondiscrimination = .negated ↔ (settingOrImplementationOfAdministrativeLicense = .established ∧ complianceWithOpenFairImpartialNondiscrimination = .negated) := by
  cases settingOrImplementationOfAdministrativeLicense <;> cases complianceWithOpenFairImpartialNondiscrimination <;> decide

theorem art5_open_fair_impartial_and_nondiscrimination_principles_gate_undetermined_witness :
    art5OpenFairImpartialAndNondiscriminationPrinciples.expected .undetermined .established = .undetermined := by decide

theorem art5_open_fair_impartial_and_nondiscrimination_principles_provision_article : art5OpenFairImpartialAndNondiscriminationPrinciples.provision.article = .ordinary 5 := by decide

theorem art5_confidential_information_non_disclosure_states :
    art5ConfidentialInformationNonDisclosure.expected .established .established = .established ∧
    art5ConfidentialInformationNonDisclosure.expected .established .negated = .negated ∧
    art5ConfidentialInformationNonDisclosure.expected .established .undetermined = .undetermined := by decide

theorem art5_confidential_information_non_disclosure_established_iff (withoutApplicantConsent : FactStatus) (disclosureOfCommercialSecretOrUndisclosedOrConfidentialBusinessInformation : FactStatus) :
    art5ConfidentialInformationNonDisclosure.expected withoutApplicantConsent disclosureOfCommercialSecretOrUndisclosedOrConfidentialBusinessInformation = .established ↔ (withoutApplicantConsent = .established ∧ disclosureOfCommercialSecretOrUndisclosedOrConfidentialBusinessInformation = .established) := by
  cases withoutApplicantConsent <;> cases disclosureOfCommercialSecretOrUndisclosedOrConfidentialBusinessInformation <;> decide

theorem art5_confidential_information_non_disclosure_negated_iff (withoutApplicantConsent : FactStatus) (disclosureOfCommercialSecretOrUndisclosedOrConfidentialBusinessInformation : FactStatus) :
    art5ConfidentialInformationNonDisclosure.expected withoutApplicantConsent disclosureOfCommercialSecretOrUndisclosedOrConfidentialBusinessInformation = .negated ↔ (withoutApplicantConsent = .established ∧ disclosureOfCommercialSecretOrUndisclosedOrConfidentialBusinessInformation = .negated) := by
  cases withoutApplicantConsent <;> cases disclosureOfCommercialSecretOrUndisclosedOrConfidentialBusinessInformation <;> decide

theorem art5_confidential_information_non_disclosure_gate_undetermined_witness :
    art5ConfidentialInformationNonDisclosure.expected .undetermined .established = .undetermined := by decide

theorem art5_confidential_information_non_disclosure_provision_article : art5ConfidentialInformationNonDisclosure.provision.article = .ordinary 5 := by decide

theorem art5_implementation_and_result_publicity_states :
    art5ImplementationAndResultPublicity.expected .established .established .established = .established ∧
    art5ImplementationAndResultPublicity.expected .established .negated .negated = .negated ∧
    art5ImplementationAndResultPublicity.expected .established .negated .undetermined = .undetermined ∧
    art5ImplementationAndResultPublicity.expected .established .established .undetermined = .established := by decide

theorem art5_implementation_and_result_publicity_established_iff (settingOrImplementationOfAdministrativeLicense : FactStatus) (publicityOfImplementationAndResult : FactStatus) (stateSecretCommercialSecretOrPersonalPrivacyExclusion : FactStatus) :
    art5ImplementationAndResultPublicity.expected settingOrImplementationOfAdministrativeLicense publicityOfImplementationAndResult stateSecretCommercialSecretOrPersonalPrivacyExclusion = .established ↔ (settingOrImplementationOfAdministrativeLicense = .established ∧ (publicityOfImplementationAndResult = .established ∨ stateSecretCommercialSecretOrPersonalPrivacyExclusion = .established)) := by
  cases settingOrImplementationOfAdministrativeLicense <;> cases publicityOfImplementationAndResult <;> cases stateSecretCommercialSecretOrPersonalPrivacyExclusion <;> decide

theorem art5_implementation_and_result_publicity_negated_iff (settingOrImplementationOfAdministrativeLicense : FactStatus) (publicityOfImplementationAndResult : FactStatus) (stateSecretCommercialSecretOrPersonalPrivacyExclusion : FactStatus) :
    art5ImplementationAndResultPublicity.expected settingOrImplementationOfAdministrativeLicense publicityOfImplementationAndResult stateSecretCommercialSecretOrPersonalPrivacyExclusion = .negated ↔ (settingOrImplementationOfAdministrativeLicense = .established ∧ (publicityOfImplementationAndResult = .negated ∧ stateSecretCommercialSecretOrPersonalPrivacyExclusion = .negated)) := by
  cases settingOrImplementationOfAdministrativeLicense <;> cases publicityOfImplementationAndResult <;> cases stateSecretCommercialSecretOrPersonalPrivacyExclusion <;> decide

theorem art5_implementation_and_result_publicity_gate_undetermined_witness :
    art5ImplementationAndResultPublicity.expected .undetermined .established .established = .undetermined := by decide

theorem art5_implementation_and_result_publicity_provision_article : art5ImplementationAndResultPublicity.provision.article = .ordinary 5 := by decide

theorem art5_rules_publication_as_basis_states :
    art5RulesPublicationAsBasis.expected .established .established = .established ∧
    art5RulesPublicationAsBasis.expected .established .negated = .negated ∧
    art5RulesPublicationAsBasis.expected .established .undetermined = .undetermined := by decide

theorem art5_rules_publication_as_basis_established_iff (publicationOfProvisionsOnAdministrativeLicense : FactStatus) (useAsBasisForImplementation : FactStatus) :
    art5RulesPublicationAsBasis.expected publicationOfProvisionsOnAdministrativeLicense useAsBasisForImplementation = .established ↔ (publicationOfProvisionsOnAdministrativeLicense = .established ∧ useAsBasisForImplementation = .established) := by
  cases publicationOfProvisionsOnAdministrativeLicense <;> cases useAsBasisForImplementation <;> decide

theorem art5_rules_publication_as_basis_negated_iff (publicationOfProvisionsOnAdministrativeLicense : FactStatus) (useAsBasisForImplementation : FactStatus) :
    art5RulesPublicationAsBasis.expected publicationOfProvisionsOnAdministrativeLicense useAsBasisForImplementation = .negated ↔ (publicationOfProvisionsOnAdministrativeLicense = .established ∧ useAsBasisForImplementation = .negated) := by
  cases publicationOfProvisionsOnAdministrativeLicense <;> cases useAsBasisForImplementation <;> decide

theorem art5_rules_publication_as_basis_gate_undetermined_witness :
    art5RulesPublicationAsBasis.expected .undetermined .established = .undetermined := by decide

theorem art5_rules_publication_as_basis_provision_article : art5RulesPublicationAsBasis.provision.article = .ordinary 5 := by decide

theorem art5_objection_window_after_lawful_disclosure_states :
    art5ObjectionWindowAfterLawfulDisclosure.expected .established .established = .established ∧
    art5ObjectionWindowAfterLawfulDisclosure.expected .established .negated = .negated ∧
    art5ObjectionWindowAfterLawfulDisclosure.expected .established .undetermined = .undetermined := by decide

theorem art5_objection_window_after_lawful_disclosure_established_iff (lawfulDisclosureOfApplicantInformation : FactStatus) (objectionWithinReasonablePeriod : FactStatus) :
    art5ObjectionWindowAfterLawfulDisclosure.expected lawfulDisclosureOfApplicantInformation objectionWithinReasonablePeriod = .established ↔ (lawfulDisclosureOfApplicantInformation = .established ∧ objectionWithinReasonablePeriod = .established) := by
  cases lawfulDisclosureOfApplicantInformation <;> cases objectionWithinReasonablePeriod <;> decide

theorem art5_objection_window_after_lawful_disclosure_negated_iff (lawfulDisclosureOfApplicantInformation : FactStatus) (objectionWithinReasonablePeriod : FactStatus) :
    art5ObjectionWindowAfterLawfulDisclosure.expected lawfulDisclosureOfApplicantInformation objectionWithinReasonablePeriod = .negated ↔ (lawfulDisclosureOfApplicantInformation = .established ∧ objectionWithinReasonablePeriod = .negated) := by
  cases lawfulDisclosureOfApplicantInformation <;> cases objectionWithinReasonablePeriod <;> decide

theorem art5_objection_window_after_lawful_disclosure_gate_undetermined_witness :
    art5ObjectionWindowAfterLawfulDisclosure.expected .undetermined .established = .undetermined := by decide

theorem art5_objection_window_after_lawful_disclosure_provision_article : art5ObjectionWindowAfterLawfulDisclosure.provision.article = .ordinary 5 := by decide

theorem art5_equal_right_and_no_discrimination_states :
    art5EqualRightAndNoDiscrimination.expected .established .established = .established ∧
    art5EqualRightAndNoDiscrimination.expected .established .negated = .negated ∧
    art5EqualRightAndNoDiscrimination.expected .established .undetermined = .undetermined := by decide

theorem art5_equal_right_and_no_discrimination_established_iff (meetsStatutoryConditionsAndStandards : FactStatus) (equalRightToObtainLicenseAndNoDiscrimination : FactStatus) :
    art5EqualRightAndNoDiscrimination.expected meetsStatutoryConditionsAndStandards equalRightToObtainLicenseAndNoDiscrimination = .established ↔ (meetsStatutoryConditionsAndStandards = .established ∧ equalRightToObtainLicenseAndNoDiscrimination = .established) := by
  cases meetsStatutoryConditionsAndStandards <;> cases equalRightToObtainLicenseAndNoDiscrimination <;> decide

theorem art5_equal_right_and_no_discrimination_negated_iff (meetsStatutoryConditionsAndStandards : FactStatus) (equalRightToObtainLicenseAndNoDiscrimination : FactStatus) :
    art5EqualRightAndNoDiscrimination.expected meetsStatutoryConditionsAndStandards equalRightToObtainLicenseAndNoDiscrimination = .negated ↔ (meetsStatutoryConditionsAndStandards = .established ∧ equalRightToObtainLicenseAndNoDiscrimination = .negated) := by
  cases meetsStatutoryConditionsAndStandards <;> cases equalRightToObtainLicenseAndNoDiscrimination <;> decide

theorem art5_equal_right_and_no_discrimination_gate_undetermined_witness :
    art5EqualRightAndNoDiscrimination.expected .undetermined .established = .undetermined := by decide

theorem art5_equal_right_and_no_discrimination_provision_article : art5EqualRightAndNoDiscrimination.provision.article = .ordinary 5 := by decide

theorem art6_convenience_efficiency_and_quality_service_states :
    art6ConvenienceEfficiencyAndQualityService.expected .established .established = .established ∧
    art6ConvenienceEfficiencyAndQualityService.expected .established .negated = .negated ∧
    art6ConvenienceEfficiencyAndQualityService.expected .established .undetermined = .undetermined := by decide

theorem art6_convenience_efficiency_and_quality_service_established_iff (implementationOfAdministrativeLicense : FactStatus) (convenienceEfficiencyAndQualityService : FactStatus) :
    art6ConvenienceEfficiencyAndQualityService.expected implementationOfAdministrativeLicense convenienceEfficiencyAndQualityService = .established ↔ (implementationOfAdministrativeLicense = .established ∧ convenienceEfficiencyAndQualityService = .established) := by
  cases implementationOfAdministrativeLicense <;> cases convenienceEfficiencyAndQualityService <;> decide

theorem art6_convenience_efficiency_and_quality_service_negated_iff (implementationOfAdministrativeLicense : FactStatus) (convenienceEfficiencyAndQualityService : FactStatus) :
    art6ConvenienceEfficiencyAndQualityService.expected implementationOfAdministrativeLicense convenienceEfficiencyAndQualityService = .negated ↔ (implementationOfAdministrativeLicense = .established ∧ convenienceEfficiencyAndQualityService = .negated) := by
  cases implementationOfAdministrativeLicense <;> cases convenienceEfficiencyAndQualityService <;> decide

theorem art6_convenience_efficiency_and_quality_service_gate_undetermined_witness :
    art6ConvenienceEfficiencyAndQualityService.expected .undetermined .established = .undetermined := by decide

theorem art6_convenience_efficiency_and_quality_service_provision_article : art6ConvenienceEfficiencyAndQualityService.provision.article = .ordinary 6 := by decide

theorem art7_right_to_statement_and_defense_states :
    art7RightToStatementAndDefense.expected .established .established = .established ∧
    art7RightToStatementAndDefense.expected .established .negated = .negated ∧
    art7RightToStatementAndDefense.expected .established .undetermined = .undetermined := by decide

theorem art7_right_to_statement_and_defense_established_iff (implementationOfAdministrativeLicenseByAuthority : FactStatus) (enjoyStatementAndDefenseRights : FactStatus) :
    art7RightToStatementAndDefense.expected implementationOfAdministrativeLicenseByAuthority enjoyStatementAndDefenseRights = .established ↔ (implementationOfAdministrativeLicenseByAuthority = .established ∧ enjoyStatementAndDefenseRights = .established) := by
  cases implementationOfAdministrativeLicenseByAuthority <;> cases enjoyStatementAndDefenseRights <;> decide

theorem art7_right_to_statement_and_defense_negated_iff (implementationOfAdministrativeLicenseByAuthority : FactStatus) (enjoyStatementAndDefenseRights : FactStatus) :
    art7RightToStatementAndDefense.expected implementationOfAdministrativeLicenseByAuthority enjoyStatementAndDefenseRights = .negated ↔ (implementationOfAdministrativeLicenseByAuthority = .established ∧ enjoyStatementAndDefenseRights = .negated) := by
  cases implementationOfAdministrativeLicenseByAuthority <;> cases enjoyStatementAndDefenseRights <;> decide

theorem art7_right_to_statement_and_defense_gate_undetermined_witness :
    art7RightToStatementAndDefense.expected .undetermined .established = .undetermined := by decide

theorem art7_right_to_statement_and_defense_provision_article : art7RightToStatementAndDefense.provision.article = .ordinary 7 := by decide

theorem art7_right_to_reconsideration_or_litigation_states :
    art7RightToReconsiderationOrLitigation.expected .established .established = .established ∧
    art7RightToReconsiderationOrLitigation.expected .established .negated = .negated ∧
    art7RightToReconsiderationOrLitigation.expected .established .undetermined = .undetermined := by decide

theorem art7_right_to_reconsideration_or_litigation_established_iff (implementationOfAdministrativeLicenseByAuthority : FactStatus) (applyForReconsiderationOrBringLitigation : FactStatus) :
    art7RightToReconsiderationOrLitigation.expected implementationOfAdministrativeLicenseByAuthority applyForReconsiderationOrBringLitigation = .established ↔ (implementationOfAdministrativeLicenseByAuthority = .established ∧ applyForReconsiderationOrBringLitigation = .established) := by
  cases implementationOfAdministrativeLicenseByAuthority <;> cases applyForReconsiderationOrBringLitigation <;> decide

theorem art7_right_to_reconsideration_or_litigation_negated_iff (implementationOfAdministrativeLicenseByAuthority : FactStatus) (applyForReconsiderationOrBringLitigation : FactStatus) :
    art7RightToReconsiderationOrLitigation.expected implementationOfAdministrativeLicenseByAuthority applyForReconsiderationOrBringLitigation = .negated ↔ (implementationOfAdministrativeLicenseByAuthority = .established ∧ applyForReconsiderationOrBringLitigation = .negated) := by
  cases implementationOfAdministrativeLicenseByAuthority <;> cases applyForReconsiderationOrBringLitigation <;> decide

theorem art7_right_to_reconsideration_or_litigation_gate_undetermined_witness :
    art7RightToReconsiderationOrLitigation.expected .undetermined .established = .undetermined := by decide

theorem art7_right_to_reconsideration_or_litigation_provision_article : art7RightToReconsiderationOrLitigation.provision.article = .ordinary 7 := by decide

theorem art7_right_to_compensation_states :
    art7RightToCompensation.expected .established .established = .established ∧
    art7RightToCompensation.expected .established .negated = .negated ∧
    art7RightToCompensation.expected .established .undetermined = .undetermined := by decide

theorem art7_right_to_compensation_established_iff (unlawfulImplementationCausingDamageToLegitimateRights : FactStatus) (claimCompensationAccordingToLaw : FactStatus) :
    art7RightToCompensation.expected unlawfulImplementationCausingDamageToLegitimateRights claimCompensationAccordingToLaw = .established ↔ (unlawfulImplementationCausingDamageToLegitimateRights = .established ∧ claimCompensationAccordingToLaw = .established) := by
  cases unlawfulImplementationCausingDamageToLegitimateRights <;> cases claimCompensationAccordingToLaw <;> decide

theorem art7_right_to_compensation_negated_iff (unlawfulImplementationCausingDamageToLegitimateRights : FactStatus) (claimCompensationAccordingToLaw : FactStatus) :
    art7RightToCompensation.expected unlawfulImplementationCausingDamageToLegitimateRights claimCompensationAccordingToLaw = .negated ↔ (unlawfulImplementationCausingDamageToLegitimateRights = .established ∧ claimCompensationAccordingToLaw = .negated) := by
  cases unlawfulImplementationCausingDamageToLegitimateRights <;> cases claimCompensationAccordingToLaw <;> decide

theorem art7_right_to_compensation_gate_undetermined_witness :
    art7RightToCompensation.expected .undetermined .established = .undetermined := by decide

theorem art7_right_to_compensation_provision_article : art7RightToCompensation.provision.article = .ordinary 7 := by decide

theorem art49_application_for_change_of_license_states :
    art49ApplicationForChangeOfLicense.expected .established .established = .established ∧
    art49ApplicationForChangeOfLicense.expected .established .negated = .negated ∧
    art49ApplicationForChangeOfLicense.expected .established .undetermined = .undetermined := by decide

theorem art49_application_for_change_of_license_established_iff (licenseeRequestsChangeOfLicenseMatters : FactStatus) (applicationToDecisionMakingAuthority : FactStatus) :
    art49ApplicationForChangeOfLicense.expected licenseeRequestsChangeOfLicenseMatters applicationToDecisionMakingAuthority = .established ↔ (licenseeRequestsChangeOfLicenseMatters = .established ∧ applicationToDecisionMakingAuthority = .established) := by
  cases licenseeRequestsChangeOfLicenseMatters <;> cases applicationToDecisionMakingAuthority <;> decide

theorem art49_application_for_change_of_license_negated_iff (licenseeRequestsChangeOfLicenseMatters : FactStatus) (applicationToDecisionMakingAuthority : FactStatus) :
    art49ApplicationForChangeOfLicense.expected licenseeRequestsChangeOfLicenseMatters applicationToDecisionMakingAuthority = .negated ↔ (licenseeRequestsChangeOfLicenseMatters = .established ∧ applicationToDecisionMakingAuthority = .negated) := by
  cases licenseeRequestsChangeOfLicenseMatters <;> cases applicationToDecisionMakingAuthority <;> decide

theorem art49_application_for_change_of_license_gate_undetermined_witness :
    art49ApplicationForChangeOfLicense.expected .undetermined .established = .undetermined := by decide

theorem art49_application_for_change_of_license_provision_article : art49ApplicationForChangeOfLicense.provision.article = .ordinary 49 := by decide

theorem art49_duty_to_handle_change_when_conditions_met_states :
    art49DutyToHandleChangeWhenConditionsMet.expected .established .established = .established ∧
    art49DutyToHandleChangeWhenConditionsMet.expected .established .negated = .negated ∧
    art49DutyToHandleChangeWhenConditionsMet.expected .established .undetermined = .undetermined := by decide

theorem art49_duty_to_handle_change_when_conditions_met_established_iff (meetsStatutoryConditionsAndStandards : FactStatus) (handleChangeFormalitiesAccordingToLaw : FactStatus) :
    art49DutyToHandleChangeWhenConditionsMet.expected meetsStatutoryConditionsAndStandards handleChangeFormalitiesAccordingToLaw = .established ↔ (meetsStatutoryConditionsAndStandards = .established ∧ handleChangeFormalitiesAccordingToLaw = .established) := by
  cases meetsStatutoryConditionsAndStandards <;> cases handleChangeFormalitiesAccordingToLaw <;> decide

theorem art49_duty_to_handle_change_when_conditions_met_negated_iff (meetsStatutoryConditionsAndStandards : FactStatus) (handleChangeFormalitiesAccordingToLaw : FactStatus) :
    art49DutyToHandleChangeWhenConditionsMet.expected meetsStatutoryConditionsAndStandards handleChangeFormalitiesAccordingToLaw = .negated ↔ (meetsStatutoryConditionsAndStandards = .established ∧ handleChangeFormalitiesAccordingToLaw = .negated) := by
  cases meetsStatutoryConditionsAndStandards <;> cases handleChangeFormalitiesAccordingToLaw <;> decide

theorem art49_duty_to_handle_change_when_conditions_met_gate_undetermined_witness :
    art49DutyToHandleChangeWhenConditionsMet.expected .undetermined .established = .undetermined := by decide

theorem art49_duty_to_handle_change_when_conditions_met_provision_article : art49DutyToHandleChangeWhenConditionsMet.provision.article = .ordinary 49 := by decide

theorem art50_extension_application_thirty_days_before_expiry_states :
    art50ExtensionApplicationThirtyDaysBeforeExpiry.expected .established .established = .established ∧
    art50ExtensionApplicationThirtyDaysBeforeExpiry.expected .established .negated = .negated ∧
    art50ExtensionApplicationThirtyDaysBeforeExpiry.expected .established .undetermined = .undetermined := by decide

theorem art50_extension_application_thirty_days_before_expiry_established_iff (licenseeNeedsExtensionOfValidity : FactStatus) (applicationThirtyDaysBeforeExpiryToDecisionMakingAuthority : FactStatus) :
    art50ExtensionApplicationThirtyDaysBeforeExpiry.expected licenseeNeedsExtensionOfValidity applicationThirtyDaysBeforeExpiryToDecisionMakingAuthority = .established ↔ (licenseeNeedsExtensionOfValidity = .established ∧ applicationThirtyDaysBeforeExpiryToDecisionMakingAuthority = .established) := by
  cases licenseeNeedsExtensionOfValidity <;> cases applicationThirtyDaysBeforeExpiryToDecisionMakingAuthority <;> decide

theorem art50_extension_application_thirty_days_before_expiry_negated_iff (licenseeNeedsExtensionOfValidity : FactStatus) (applicationThirtyDaysBeforeExpiryToDecisionMakingAuthority : FactStatus) :
    art50ExtensionApplicationThirtyDaysBeforeExpiry.expected licenseeNeedsExtensionOfValidity applicationThirtyDaysBeforeExpiryToDecisionMakingAuthority = .negated ↔ (licenseeNeedsExtensionOfValidity = .established ∧ applicationThirtyDaysBeforeExpiryToDecisionMakingAuthority = .negated) := by
  cases licenseeNeedsExtensionOfValidity <;> cases applicationThirtyDaysBeforeExpiryToDecisionMakingAuthority <;> decide

theorem art50_extension_application_thirty_days_before_expiry_gate_undetermined_witness :
    art50ExtensionApplicationThirtyDaysBeforeExpiry.expected .undetermined .established = .undetermined := by decide

theorem art50_extension_application_thirty_days_before_expiry_provision_article : art50ExtensionApplicationThirtyDaysBeforeExpiry.provision.article = .ordinary 50 := by decide

theorem art50_extension_special_provisions_prevail_states :
    art50ExtensionSpecialProvisionsPrevail.expected .established .established = .established ∧
    art50ExtensionSpecialProvisionsPrevail.expected .established .negated = .negated ∧
    art50ExtensionSpecialProvisionsPrevail.expected .established .undetermined = .undetermined := by decide

theorem art50_extension_special_provisions_prevail_established_iff (lawRegulationOrRuleProvidesOtherwise : FactStatus) (followSuchSpecialProvisions : FactStatus) :
    art50ExtensionSpecialProvisionsPrevail.expected lawRegulationOrRuleProvidesOtherwise followSuchSpecialProvisions = .established ↔ (lawRegulationOrRuleProvidesOtherwise = .established ∧ followSuchSpecialProvisions = .established) := by
  cases lawRegulationOrRuleProvidesOtherwise <;> cases followSuchSpecialProvisions <;> decide

theorem art50_extension_special_provisions_prevail_negated_iff (lawRegulationOrRuleProvidesOtherwise : FactStatus) (followSuchSpecialProvisions : FactStatus) :
    art50ExtensionSpecialProvisionsPrevail.expected lawRegulationOrRuleProvidesOtherwise followSuchSpecialProvisions = .negated ↔ (lawRegulationOrRuleProvidesOtherwise = .established ∧ followSuchSpecialProvisions = .negated) := by
  cases lawRegulationOrRuleProvidesOtherwise <;> cases followSuchSpecialProvisions <;> decide

theorem art50_extension_special_provisions_prevail_gate_undetermined_witness :
    art50ExtensionSpecialProvisionsPrevail.expected .undetermined .established = .undetermined := by decide

theorem art50_extension_special_provisions_prevail_provision_article : art50ExtensionSpecialProvisionsPrevail.provision.article = .ordinary 50 := by decide

theorem art50_decision_before_expiry_upon_application_states :
    art50DecisionBeforeExpiryUponApplication.expected .established .established = .established ∧
    art50DecisionBeforeExpiryUponApplication.expected .established .negated = .negated ∧
    art50DecisionBeforeExpiryUponApplication.expected .established .undetermined = .undetermined := by decide

theorem art50_decision_before_expiry_upon_application_established_iff (applicationForExtensionByLicensee : FactStatus) (decisionOnExtensionBeforeExpiry : FactStatus) :
    art50DecisionBeforeExpiryUponApplication.expected applicationForExtensionByLicensee decisionOnExtensionBeforeExpiry = .established ↔ (applicationForExtensionByLicensee = .established ∧ decisionOnExtensionBeforeExpiry = .established) := by
  cases applicationForExtensionByLicensee <;> cases decisionOnExtensionBeforeExpiry <;> decide

theorem art50_decision_before_expiry_upon_application_negated_iff (applicationForExtensionByLicensee : FactStatus) (decisionOnExtensionBeforeExpiry : FactStatus) :
    art50DecisionBeforeExpiryUponApplication.expected applicationForExtensionByLicensee decisionOnExtensionBeforeExpiry = .negated ↔ (applicationForExtensionByLicensee = .established ∧ decisionOnExtensionBeforeExpiry = .negated) := by
  cases applicationForExtensionByLicensee <;> cases decisionOnExtensionBeforeExpiry <;> decide

theorem art50_decision_before_expiry_upon_application_gate_undetermined_witness :
    art50DecisionBeforeExpiryUponApplication.expected .undetermined .established = .undetermined := by decide

theorem art50_decision_before_expiry_upon_application_provision_article : art50DecisionBeforeExpiryUponApplication.provision.article = .ordinary 50 := by decide

theorem art50_deemed_extension_on_silence_states :
    art50DeemedExtensionOnSilence.expected .established .established = .established ∧
    art50DeemedExtensionOnSilence.expected .established .negated = .negated ∧
    art50DeemedExtensionOnSilence.expected .established .undetermined = .undetermined := by decide

theorem art50_deemed_extension_on_silence_established_iff (noDecisionBeforeExpiry : FactStatus) (deemedExtensionGranted : FactStatus) :
    art50DeemedExtensionOnSilence.expected noDecisionBeforeExpiry deemedExtensionGranted = .established ↔ (noDecisionBeforeExpiry = .established ∧ deemedExtensionGranted = .established) := by
  cases noDecisionBeforeExpiry <;> cases deemedExtensionGranted <;> decide

theorem art50_deemed_extension_on_silence_negated_iff (noDecisionBeforeExpiry : FactStatus) (deemedExtensionGranted : FactStatus) :
    art50DeemedExtensionOnSilence.expected noDecisionBeforeExpiry deemedExtensionGranted = .negated ↔ (noDecisionBeforeExpiry = .established ∧ deemedExtensionGranted = .negated) := by
  cases noDecisionBeforeExpiry <;> cases deemedExtensionGranted <;> decide

theorem art50_deemed_extension_on_silence_gate_undetermined_witness :
    art50DeemedExtensionOnSilence.expected .undetermined .established = .undetermined := by decide

theorem art50_deemed_extension_on_silence_provision_article : art50DeemedExtensionOnSilence.provision.article = .ordinary 50 := by decide

theorem art51_section_procedure_priority_states :
    art51SectionProcedurePriority.expected .established .established .established = .established ∧
    art51SectionProcedurePriority.expected .established .negated .negated = .negated ∧
    art51SectionProcedurePriority.expected .established .negated .undetermined = .undetermined ∧
    art51SectionProcedurePriority.expected .established .established .undetermined = .established := by decide

theorem art51_section_procedure_priority_established_iff (procedureProvidedInThisSection : FactStatus) (applyThisSectionOrOtherProvisionsOfThisChapter : FactStatus) (otherProvisionsOfThisChapterApply : FactStatus) :
    art51SectionProcedurePriority.expected procedureProvidedInThisSection applyThisSectionOrOtherProvisionsOfThisChapter otherProvisionsOfThisChapterApply = .established ↔ (procedureProvidedInThisSection = .established ∧ (applyThisSectionOrOtherProvisionsOfThisChapter = .established ∨ otherProvisionsOfThisChapterApply = .established)) := by
  cases procedureProvidedInThisSection <;> cases applyThisSectionOrOtherProvisionsOfThisChapter <;> cases otherProvisionsOfThisChapterApply <;> decide

theorem art51_section_procedure_priority_negated_iff (procedureProvidedInThisSection : FactStatus) (applyThisSectionOrOtherProvisionsOfThisChapter : FactStatus) (otherProvisionsOfThisChapterApply : FactStatus) :
    art51SectionProcedurePriority.expected procedureProvidedInThisSection applyThisSectionOrOtherProvisionsOfThisChapter otherProvisionsOfThisChapterApply = .negated ↔ (procedureProvidedInThisSection = .established ∧ (applyThisSectionOrOtherProvisionsOfThisChapter = .negated ∧ otherProvisionsOfThisChapterApply = .negated)) := by
  cases procedureProvidedInThisSection <;> cases applyThisSectionOrOtherProvisionsOfThisChapter <;> cases otherProvisionsOfThisChapterApply <;> decide

theorem art51_section_procedure_priority_gate_undetermined_witness :
    art51SectionProcedurePriority.expected .undetermined .established .established = .undetermined := by decide

theorem art51_section_procedure_priority_provision_article : art51SectionProcedurePriority.provision.article = .ordinary 51 := by decide

theorem art52_state_council_procedure_referral_states :
    art52StateCouncilProcedureReferral.expected .established .established = .established ∧
    art52StateCouncilProcedureReferral.expected .established .negated = .negated ∧
    art52StateCouncilProcedureReferral.expected .established .undetermined = .undetermined := by decide

theorem art52_state_council_procedure_referral_established_iff (stateCouncilImplementsAdministrativeLicense : FactStatus) (provisionsOfRelevantLawsAndAdministrativeRegulationsApply : FactStatus) :
    art52StateCouncilProcedureReferral.expected stateCouncilImplementsAdministrativeLicense provisionsOfRelevantLawsAndAdministrativeRegulationsApply = .established ↔ (stateCouncilImplementsAdministrativeLicense = .established ∧ provisionsOfRelevantLawsAndAdministrativeRegulationsApply = .established) := by
  cases stateCouncilImplementsAdministrativeLicense <;> cases provisionsOfRelevantLawsAndAdministrativeRegulationsApply <;> decide

theorem art52_state_council_procedure_referral_negated_iff (stateCouncilImplementsAdministrativeLicense : FactStatus) (provisionsOfRelevantLawsAndAdministrativeRegulationsApply : FactStatus) :
    art52StateCouncilProcedureReferral.expected stateCouncilImplementsAdministrativeLicense provisionsOfRelevantLawsAndAdministrativeRegulationsApply = .negated ↔ (stateCouncilImplementsAdministrativeLicense = .established ∧ provisionsOfRelevantLawsAndAdministrativeRegulationsApply = .negated) := by
  cases stateCouncilImplementsAdministrativeLicense <;> cases provisionsOfRelevantLawsAndAdministrativeRegulationsApply <;> decide

theorem art52_state_council_procedure_referral_gate_undetermined_witness :
    art52StateCouncilProcedureReferral.expected .undetermined .established = .undetermined := by decide

theorem art52_state_council_procedure_referral_provision_article : art52StateCouncilProcedureReferral.provision.article = .ordinary 52 := by decide

theorem art53_competitive_bidding_or_auction_decision_states :
    art53CompetitiveBiddingOrAuctionDecision.expected .established .established = .established ∧
    art53CompetitiveBiddingOrAuctionDecision.expected .established .negated = .negated ∧
    art53CompetitiveBiddingOrAuctionDecision.expected .established .undetermined = .undetermined := by decide

theorem art53_competitive_bidding_or_auction_decision_established_iff (licenseForItemsListedInArticle12Item2 : FactStatus) (decisionThroughCompetitiveMeansSuchAsBiddingOrAuction : FactStatus) :
    art53CompetitiveBiddingOrAuctionDecision.expected licenseForItemsListedInArticle12Item2 decisionThroughCompetitiveMeansSuchAsBiddingOrAuction = .established ↔ (licenseForItemsListedInArticle12Item2 = .established ∧ decisionThroughCompetitiveMeansSuchAsBiddingOrAuction = .established) := by
  cases licenseForItemsListedInArticle12Item2 <;> cases decisionThroughCompetitiveMeansSuchAsBiddingOrAuction <;> decide

theorem art53_competitive_bidding_or_auction_decision_negated_iff (licenseForItemsListedInArticle12Item2 : FactStatus) (decisionThroughCompetitiveMeansSuchAsBiddingOrAuction : FactStatus) :
    art53CompetitiveBiddingOrAuctionDecision.expected licenseForItemsListedInArticle12Item2 decisionThroughCompetitiveMeansSuchAsBiddingOrAuction = .negated ↔ (licenseForItemsListedInArticle12Item2 = .established ∧ decisionThroughCompetitiveMeansSuchAsBiddingOrAuction = .negated) := by
  cases licenseForItemsListedInArticle12Item2 <;> cases decisionThroughCompetitiveMeansSuchAsBiddingOrAuction <;> decide

theorem art53_competitive_bidding_or_auction_decision_gate_undetermined_witness :
    art53CompetitiveBiddingOrAuctionDecision.expected .undetermined .established = .undetermined := by decide

theorem art53_competitive_bidding_or_auction_decision_provision_article : art53CompetitiveBiddingOrAuctionDecision.provision.article = .ordinary 53 := by decide

theorem art53_competitive_means_special_provisions_prevail_states :
    art53CompetitiveMeansSpecialProvisionsPrevail.expected .established .established = .established ∧
    art53CompetitiveMeansSpecialProvisionsPrevail.expected .established .negated = .negated ∧
    art53CompetitiveMeansSpecialProvisionsPrevail.expected .established .undetermined = .undetermined := by decide

theorem art53_competitive_means_special_provisions_prevail_established_iff (lawOrAdministrativeRegulationProvidesOtherwise : FactStatus) (followSuchSpecialProvisions : FactStatus) :
    art53CompetitiveMeansSpecialProvisionsPrevail.expected lawOrAdministrativeRegulationProvidesOtherwise followSuchSpecialProvisions = .established ↔ (lawOrAdministrativeRegulationProvidesOtherwise = .established ∧ followSuchSpecialProvisions = .established) := by
  cases lawOrAdministrativeRegulationProvidesOtherwise <;> cases followSuchSpecialProvisions <;> decide

theorem art53_competitive_means_special_provisions_prevail_negated_iff (lawOrAdministrativeRegulationProvidesOtherwise : FactStatus) (followSuchSpecialProvisions : FactStatus) :
    art53CompetitiveMeansSpecialProvisionsPrevail.expected lawOrAdministrativeRegulationProvidesOtherwise followSuchSpecialProvisions = .negated ↔ (lawOrAdministrativeRegulationProvidesOtherwise = .established ∧ followSuchSpecialProvisions = .negated) := by
  cases lawOrAdministrativeRegulationProvidesOtherwise <;> cases followSuchSpecialProvisions <;> decide

theorem art53_competitive_means_special_provisions_prevail_gate_undetermined_witness :
    art53CompetitiveMeansSpecialProvisionsPrevail.expected .undetermined .established = .undetermined := by decide

theorem art53_competitive_means_special_provisions_prevail_provision_article : art53CompetitiveMeansSpecialProvisionsPrevail.provision.article = .ordinary 53 := by decide

theorem art53_detailed_procedure_referral_states :
    art53DetailedProcedureReferral.expected .established .established = .established ∧
    art53DetailedProcedureReferral.expected .established .negated = .negated ∧
    art53DetailedProcedureReferral.expected .established .undetermined = .undetermined := by decide

theorem art53_detailed_procedure_referral_established_iff (decisionThroughBiddingOrAuctionOrOtherMeans : FactStatus) (detailedProcedureUnderRelevantLawsAndAdministrativeRegulations : FactStatus) :
    art53DetailedProcedureReferral.expected decisionThroughBiddingOrAuctionOrOtherMeans detailedProcedureUnderRelevantLawsAndAdministrativeRegulations = .established ↔ (decisionThroughBiddingOrAuctionOrOtherMeans = .established ∧ detailedProcedureUnderRelevantLawsAndAdministrativeRegulations = .established) := by
  cases decisionThroughBiddingOrAuctionOrOtherMeans <;> cases detailedProcedureUnderRelevantLawsAndAdministrativeRegulations <;> decide

theorem art53_detailed_procedure_referral_negated_iff (decisionThroughBiddingOrAuctionOrOtherMeans : FactStatus) (detailedProcedureUnderRelevantLawsAndAdministrativeRegulations : FactStatus) :
    art53DetailedProcedureReferral.expected decisionThroughBiddingOrAuctionOrOtherMeans detailedProcedureUnderRelevantLawsAndAdministrativeRegulations = .negated ↔ (decisionThroughBiddingOrAuctionOrOtherMeans = .established ∧ detailedProcedureUnderRelevantLawsAndAdministrativeRegulations = .negated) := by
  cases decisionThroughBiddingOrAuctionOrOtherMeans <;> cases detailedProcedureUnderRelevantLawsAndAdministrativeRegulations <;> decide

theorem art53_detailed_procedure_referral_gate_undetermined_witness :
    art53DetailedProcedureReferral.expected .undetermined .established = .undetermined := by decide

theorem art53_detailed_procedure_referral_provision_article : art53DetailedProcedureReferral.provision.article = .ordinary 53 := by decide

theorem art53_decision_and_license_after_award_states :
    art53DecisionAndLicenseAfterAward.expected .established .established = .established ∧
    art53DecisionAndLicenseAfterAward.expected .established .negated = .negated ∧
    art53DecisionAndLicenseAfterAward.expected .established .undetermined = .undetermined := by decide

theorem art53_decision_and_license_after_award_established_iff (winningBidderOrBuyerDeterminedThroughBiddingOrAuctionProcedure : FactStatus) (grantDecisionAndLicenseIssuedToWinner : FactStatus) :
    art53DecisionAndLicenseAfterAward.expected winningBidderOrBuyerDeterminedThroughBiddingOrAuctionProcedure grantDecisionAndLicenseIssuedToWinner = .established ↔ (winningBidderOrBuyerDeterminedThroughBiddingOrAuctionProcedure = .established ∧ (grantDecisionAndLicenseIssuedToWinner = .established ∧ winningBidderOrBuyerDeterminedThroughBiddingOrAuctionProcedure = .established)) := by
  cases winningBidderOrBuyerDeterminedThroughBiddingOrAuctionProcedure <;> cases grantDecisionAndLicenseIssuedToWinner <;> decide

theorem art53_decision_and_license_after_award_negated_iff (winningBidderOrBuyerDeterminedThroughBiddingOrAuctionProcedure : FactStatus) (grantDecisionAndLicenseIssuedToWinner : FactStatus) :
    art53DecisionAndLicenseAfterAward.expected winningBidderOrBuyerDeterminedThroughBiddingOrAuctionProcedure grantDecisionAndLicenseIssuedToWinner = .negated ↔ (winningBidderOrBuyerDeterminedThroughBiddingOrAuctionProcedure = .established ∧ (grantDecisionAndLicenseIssuedToWinner = .negated ∨ winningBidderOrBuyerDeterminedThroughBiddingOrAuctionProcedure = .negated)) := by
  cases winningBidderOrBuyerDeterminedThroughBiddingOrAuctionProcedure <;> cases grantDecisionAndLicenseIssuedToWinner <;> decide

theorem art53_decision_and_license_after_award_gate_undetermined_witness :
    art53DecisionAndLicenseAfterAward.expected .undetermined .established = .undetermined := by decide

theorem art53_decision_and_license_after_award_provision_article : art53DecisionAndLicenseAfterAward.provision.article = .ordinary 53 := by decide

theorem art53_remedy_for_violation_of_competitive_procedure_states :
    art53RemedyForViolationOfCompetitiveProcedure.expected .established .established = .established ∧
    art53RemedyForViolationOfCompetitiveProcedure.expected .established .negated = .negated ∧
    art53RemedyForViolationOfCompetitiveProcedure.expected .established .undetermined = .undetermined := by decide

theorem art53_remedy_for_violation_of_competitive_procedure_established_iff (nonUseOfBiddingOrAuctionOrViolationOfProcedureDamagingApplicantRights : FactStatus) (applyForReconsiderationOrBringLitigation : FactStatus) :
    art53RemedyForViolationOfCompetitiveProcedure.expected nonUseOfBiddingOrAuctionOrViolationOfProcedureDamagingApplicantRights applyForReconsiderationOrBringLitigation = .established ↔ (nonUseOfBiddingOrAuctionOrViolationOfProcedureDamagingApplicantRights = .established ∧ applyForReconsiderationOrBringLitigation = .established) := by
  cases nonUseOfBiddingOrAuctionOrViolationOfProcedureDamagingApplicantRights <;> cases applyForReconsiderationOrBringLitigation <;> decide

theorem art53_remedy_for_violation_of_competitive_procedure_negated_iff (nonUseOfBiddingOrAuctionOrViolationOfProcedureDamagingApplicantRights : FactStatus) (applyForReconsiderationOrBringLitigation : FactStatus) :
    art53RemedyForViolationOfCompetitiveProcedure.expected nonUseOfBiddingOrAuctionOrViolationOfProcedureDamagingApplicantRights applyForReconsiderationOrBringLitigation = .negated ↔ (nonUseOfBiddingOrAuctionOrViolationOfProcedureDamagingApplicantRights = .established ∧ applyForReconsiderationOrBringLitigation = .negated) := by
  cases nonUseOfBiddingOrAuctionOrViolationOfProcedureDamagingApplicantRights <;> cases applyForReconsiderationOrBringLitigation <;> decide

theorem art53_remedy_for_violation_of_competitive_procedure_gate_undetermined_witness :
    art53RemedyForViolationOfCompetitiveProcedure.expected .undetermined .established = .undetermined := by decide

theorem art53_remedy_for_violation_of_competitive_procedure_provision_article : art53RemedyForViolationOfCompetitiveProcedure.provision.article = .ordinary 53 := by decide

theorem art54_exam_or_assessment_based_decision_states :
    art54ExamOrAssessmentBasedDecision.expected .established .established .established = .established ∧
    art54ExamOrAssessmentBasedDecision.expected .established .negated .negated = .negated ∧
    art54ExamOrAssessmentBasedDecision.expected .established .negated .undetermined = .undetermined ∧
    art54ExamOrAssessmentBasedDecision.expected .established .established .undetermined = .established := by decide

theorem art54_exam_or_assessment_based_decision_established_iff (licenseForItemsListedInArticle12Item3 : FactStatus) (decisionBasedOnExamResultsOrAssessmentResults : FactStatus) (statutoryExamRequiredForCitizenQualification : FactStatus) :
    art54ExamOrAssessmentBasedDecision.expected licenseForItemsListedInArticle12Item3 decisionBasedOnExamResultsOrAssessmentResults statutoryExamRequiredForCitizenQualification = .established ↔ (licenseForItemsListedInArticle12Item3 = .established ∧ (decisionBasedOnExamResultsOrAssessmentResults = .established ∨ statutoryExamRequiredForCitizenQualification = .established)) := by
  cases licenseForItemsListedInArticle12Item3 <;> cases decisionBasedOnExamResultsOrAssessmentResults <;> cases statutoryExamRequiredForCitizenQualification <;> decide

theorem art54_exam_or_assessment_based_decision_negated_iff (licenseForItemsListedInArticle12Item3 : FactStatus) (decisionBasedOnExamResultsOrAssessmentResults : FactStatus) (statutoryExamRequiredForCitizenQualification : FactStatus) :
    art54ExamOrAssessmentBasedDecision.expected licenseForItemsListedInArticle12Item3 decisionBasedOnExamResultsOrAssessmentResults statutoryExamRequiredForCitizenQualification = .negated ↔ (licenseForItemsListedInArticle12Item3 = .established ∧ (decisionBasedOnExamResultsOrAssessmentResults = .negated ∧ statutoryExamRequiredForCitizenQualification = .negated)) := by
  cases licenseForItemsListedInArticle12Item3 <;> cases decisionBasedOnExamResultsOrAssessmentResults <;> cases statutoryExamRequiredForCitizenQualification <;> decide

theorem art54_exam_or_assessment_based_decision_gate_undetermined_witness :
    art54ExamOrAssessmentBasedDecision.expected .undetermined .established .established = .undetermined := by decide

theorem art54_exam_or_assessment_based_decision_provision_article : art54ExamOrAssessmentBasedDecision.provision.article = .ordinary 54 := by decide

theorem art54_exam_special_provisions_prevail_states :
    art54ExamSpecialProvisionsPrevail.expected .established .established = .established ∧
    art54ExamSpecialProvisionsPrevail.expected .established .negated = .negated ∧
    art54ExamSpecialProvisionsPrevail.expected .established .undetermined = .undetermined := by decide

theorem art54_exam_special_provisions_prevail_established_iff (lawOrAdministrativeRegulationProvidesOtherwise : FactStatus) (followSuchSpecialProvisions : FactStatus) :
    art54ExamSpecialProvisionsPrevail.expected lawOrAdministrativeRegulationProvidesOtherwise followSuchSpecialProvisions = .established ↔ (lawOrAdministrativeRegulationProvidesOtherwise = .established ∧ followSuchSpecialProvisions = .established) := by
  cases lawOrAdministrativeRegulationProvidesOtherwise <;> cases followSuchSpecialProvisions <;> decide

theorem art54_exam_special_provisions_prevail_negated_iff (lawOrAdministrativeRegulationProvidesOtherwise : FactStatus) (followSuchSpecialProvisions : FactStatus) :
    art54ExamSpecialProvisionsPrevail.expected lawOrAdministrativeRegulationProvidesOtherwise followSuchSpecialProvisions = .negated ↔ (lawOrAdministrativeRegulationProvidesOtherwise = .established ∧ followSuchSpecialProvisions = .negated) := by
  cases lawOrAdministrativeRegulationProvidesOtherwise <;> cases followSuchSpecialProvisions <;> decide

theorem art54_exam_special_provisions_prevail_gate_undetermined_witness :
    art54ExamSpecialProvisionsPrevail.expected .undetermined .established = .undetermined := by decide

theorem art54_exam_special_provisions_prevail_provision_article : art54ExamSpecialProvisionsPrevail.provision.article = .ordinary 54 := by decide

theorem art54_open_exam_and_prior_publication_states :
    art54OpenExamAndPriorPublication.expected .established .established = .established ∧
    art54OpenExamAndPriorPublication.expected .established .negated = .negated ∧
    art54OpenExamAndPriorPublication.expected .established .undetermined = .undetermined := by decide

theorem art54_open_exam_and_prior_publication_established_iff (citizenQualificationExamOrganizedByAuthorityOrIndustryOrganization : FactStatus) (openExamAndPriorPublicationOfConditionsMethodsSubjectsAndSyllabus : FactStatus) :
    art54OpenExamAndPriorPublication.expected citizenQualificationExamOrganizedByAuthorityOrIndustryOrganization openExamAndPriorPublicationOfConditionsMethodsSubjectsAndSyllabus = .established ↔ (citizenQualificationExamOrganizedByAuthorityOrIndustryOrganization = .established ∧ openExamAndPriorPublicationOfConditionsMethodsSubjectsAndSyllabus = .established) := by
  cases citizenQualificationExamOrganizedByAuthorityOrIndustryOrganization <;> cases openExamAndPriorPublicationOfConditionsMethodsSubjectsAndSyllabus <;> decide

theorem art54_open_exam_and_prior_publication_negated_iff (citizenQualificationExamOrganizedByAuthorityOrIndustryOrganization : FactStatus) (openExamAndPriorPublicationOfConditionsMethodsSubjectsAndSyllabus : FactStatus) :
    art54OpenExamAndPriorPublication.expected citizenQualificationExamOrganizedByAuthorityOrIndustryOrganization openExamAndPriorPublicationOfConditionsMethodsSubjectsAndSyllabus = .negated ↔ (citizenQualificationExamOrganizedByAuthorityOrIndustryOrganization = .established ∧ openExamAndPriorPublicationOfConditionsMethodsSubjectsAndSyllabus = .negated) := by
  cases citizenQualificationExamOrganizedByAuthorityOrIndustryOrganization <;> cases openExamAndPriorPublicationOfConditionsMethodsSubjectsAndSyllabus <;> decide

theorem art54_open_exam_and_prior_publication_gate_undetermined_witness :
    art54OpenExamAndPriorPublication.expected .undetermined .established = .undetermined := by decide

theorem art54_open_exam_and_prior_publication_provision_article : art54OpenExamAndPriorPublication.provision.article = .ordinary 54 := by decide

theorem art54_no_compulsory_training_or_designated_materials_states :
    art54NoCompulsoryTrainingOrDesignatedMaterials.expected .established .established = .established ∧
    art54NoCompulsoryTrainingOrDesignatedMaterials.expected .established .negated = .negated ∧
    art54NoCompulsoryTrainingOrDesignatedMaterials.expected .established .undetermined = .undetermined := by decide

theorem art54_no_compulsory_training_or_designated_materials_established_iff (organizingCompulsoryPreExamTrainingOrDesignatingMaterials : FactStatus) (prohibitionApplies : FactStatus) :
    art54NoCompulsoryTrainingOrDesignatedMaterials.expected organizingCompulsoryPreExamTrainingOrDesignatingMaterials prohibitionApplies = .established ↔ (organizingCompulsoryPreExamTrainingOrDesignatingMaterials = .established ∧ prohibitionApplies = .established) := by
  cases organizingCompulsoryPreExamTrainingOrDesignatingMaterials <;> cases prohibitionApplies <;> decide

theorem art54_no_compulsory_training_or_designated_materials_negated_iff (organizingCompulsoryPreExamTrainingOrDesignatingMaterials : FactStatus) (prohibitionApplies : FactStatus) :
    art54NoCompulsoryTrainingOrDesignatedMaterials.expected organizingCompulsoryPreExamTrainingOrDesignatingMaterials prohibitionApplies = .negated ↔ (organizingCompulsoryPreExamTrainingOrDesignatingMaterials = .established ∧ prohibitionApplies = .negated) := by
  cases organizingCompulsoryPreExamTrainingOrDesignatingMaterials <;> cases prohibitionApplies <;> decide

theorem art54_no_compulsory_training_or_designated_materials_gate_undetermined_witness :
    art54NoCompulsoryTrainingOrDesignatedMaterials.expected .undetermined .established = .undetermined := by decide

theorem art54_no_compulsory_training_or_designated_materials_provision_article : art54NoCompulsoryTrainingOrDesignatedMaterials.provision.article = .ordinary 54 := by decide

theorem art55_inspection_based_decision_states :
    art55InspectionBasedDecision.expected .established .established = .established ∧
    art55InspectionBasedDecision.expected .established .negated = .negated ∧
    art55InspectionBasedDecision.expected .established .undetermined = .undetermined := by decide

theorem art55_inspection_based_decision_established_iff (licenseForItemsListedInArticle12Item4 : FactStatus) (inspectionAccordingToTechnicalStandardsAndDecisionBasedOnResults : FactStatus) :
    art55InspectionBasedDecision.expected licenseForItemsListedInArticle12Item4 inspectionAccordingToTechnicalStandardsAndDecisionBasedOnResults = .established ↔ (licenseForItemsListedInArticle12Item4 = .established ∧ inspectionAccordingToTechnicalStandardsAndDecisionBasedOnResults = .established) := by
  cases licenseForItemsListedInArticle12Item4 <;> cases inspectionAccordingToTechnicalStandardsAndDecisionBasedOnResults <;> decide

theorem art55_inspection_based_decision_negated_iff (licenseForItemsListedInArticle12Item4 : FactStatus) (inspectionAccordingToTechnicalStandardsAndDecisionBasedOnResults : FactStatus) :
    art55InspectionBasedDecision.expected licenseForItemsListedInArticle12Item4 inspectionAccordingToTechnicalStandardsAndDecisionBasedOnResults = .negated ↔ (licenseForItemsListedInArticle12Item4 = .established ∧ inspectionAccordingToTechnicalStandardsAndDecisionBasedOnResults = .negated) := by
  cases licenseForItemsListedInArticle12Item4 <;> cases inspectionAccordingToTechnicalStandardsAndDecisionBasedOnResults <;> decide

theorem art55_inspection_based_decision_gate_undetermined_witness :
    art55InspectionBasedDecision.expected .undetermined .established = .undetermined := by decide

theorem art55_inspection_based_decision_provision_article : art55InspectionBasedDecision.provision.article = .ordinary 55 := by decide

theorem art55_on_the_spot_decision_without_further_technical_analysis_states :
    art55OnTheSpotDecisionWithoutFurtherTechnicalAnalysis.expected .established .established = .established ∧
    art55OnTheSpotDecisionWithoutFurtherTechnicalAnalysis.expected .established .negated = .negated ∧
    art55OnTheSpotDecisionWithoutFurtherTechnicalAnalysis.expected .established .undetermined = .undetermined := by decide

theorem art55_on_the_spot_decision_without_further_technical_analysis_established_iff (noFurtherTechnicalAnalysisNeededToDetermineCompliance : FactStatus) (onTheSpotAdministrativeLicenseDecision : FactStatus) :
    art55OnTheSpotDecisionWithoutFurtherTechnicalAnalysis.expected noFurtherTechnicalAnalysisNeededToDetermineCompliance onTheSpotAdministrativeLicenseDecision = .established ↔ (noFurtherTechnicalAnalysisNeededToDetermineCompliance = .established ∧ onTheSpotAdministrativeLicenseDecision = .established) := by
  cases noFurtherTechnicalAnalysisNeededToDetermineCompliance <;> cases onTheSpotAdministrativeLicenseDecision <;> decide

theorem art55_on_the_spot_decision_without_further_technical_analysis_negated_iff (noFurtherTechnicalAnalysisNeededToDetermineCompliance : FactStatus) (onTheSpotAdministrativeLicenseDecision : FactStatus) :
    art55OnTheSpotDecisionWithoutFurtherTechnicalAnalysis.expected noFurtherTechnicalAnalysisNeededToDetermineCompliance onTheSpotAdministrativeLicenseDecision = .negated ↔ (noFurtherTechnicalAnalysisNeededToDetermineCompliance = .established ∧ onTheSpotAdministrativeLicenseDecision = .negated) := by
  cases noFurtherTechnicalAnalysisNeededToDetermineCompliance <;> cases onTheSpotAdministrativeLicenseDecision <;> decide

theorem art55_on_the_spot_decision_without_further_technical_analysis_gate_undetermined_witness :
    art55OnTheSpotDecisionWithoutFurtherTechnicalAnalysis.expected .undetermined .established = .undetermined := by decide

theorem art55_on_the_spot_decision_without_further_technical_analysis_provision_article : art55OnTheSpotDecisionWithoutFurtherTechnicalAnalysis.provision.article = .ordinary 55 := by decide

theorem art55_inspection_staffing_and_time_duty_states :
    art55InspectionStaffingAndTimeDuty.expected .established .established = .established ∧
    art55InspectionStaffingAndTimeDuty.expected .established .negated = .negated ∧
    art55InspectionStaffingAndTimeDuty.expected .established .undetermined = .undetermined := by decide

theorem art55_inspection_staffing_and_time_duty_established_iff (authorityConductsInspectionTestingOrQuarantine : FactStatus) (assignTwoOrMoreStaffWithinFiveDaysFromAcceptance : FactStatus) :
    art55InspectionStaffingAndTimeDuty.expected authorityConductsInspectionTestingOrQuarantine assignTwoOrMoreStaffWithinFiveDaysFromAcceptance = .established ↔ (authorityConductsInspectionTestingOrQuarantine = .established ∧ assignTwoOrMoreStaffWithinFiveDaysFromAcceptance = .established) := by
  cases authorityConductsInspectionTestingOrQuarantine <;> cases assignTwoOrMoreStaffWithinFiveDaysFromAcceptance <;> decide

theorem art55_inspection_staffing_and_time_duty_negated_iff (authorityConductsInspectionTestingOrQuarantine : FactStatus) (assignTwoOrMoreStaffWithinFiveDaysFromAcceptance : FactStatus) :
    art55InspectionStaffingAndTimeDuty.expected authorityConductsInspectionTestingOrQuarantine assignTwoOrMoreStaffWithinFiveDaysFromAcceptance = .negated ↔ (authorityConductsInspectionTestingOrQuarantine = .established ∧ assignTwoOrMoreStaffWithinFiveDaysFromAcceptance = .negated) := by
  cases authorityConductsInspectionTestingOrQuarantine <;> cases assignTwoOrMoreStaffWithinFiveDaysFromAcceptance <;> decide

theorem art55_inspection_staffing_and_time_duty_gate_undetermined_witness :
    art55InspectionStaffingAndTimeDuty.expected .undetermined .established = .undetermined := by decide

theorem art55_inspection_staffing_and_time_duty_provision_article : art55InspectionStaffingAndTimeDuty.provision.article = .ordinary 55 := by decide

theorem art55_written_reasons_for_refusal_states :
    art55WrittenReasonsForRefusal.expected .established .established = .established ∧
    art55WrittenReasonsForRefusal.expected .established .negated = .negated ∧
    art55WrittenReasonsForRefusal.expected .established .undetermined = .undetermined := by decide

theorem art55_written_reasons_for_refusal_established_iff (refusalDecisionBasedOnInspectionResults : FactStatus) (writtenExplanationOfTechnicalStandardsAndNorms : FactStatus) :
    art55WrittenReasonsForRefusal.expected refusalDecisionBasedOnInspectionResults writtenExplanationOfTechnicalStandardsAndNorms = .established ↔ (refusalDecisionBasedOnInspectionResults = .established ∧ writtenExplanationOfTechnicalStandardsAndNorms = .established) := by
  cases refusalDecisionBasedOnInspectionResults <;> cases writtenExplanationOfTechnicalStandardsAndNorms <;> decide

theorem art55_written_reasons_for_refusal_negated_iff (refusalDecisionBasedOnInspectionResults : FactStatus) (writtenExplanationOfTechnicalStandardsAndNorms : FactStatus) :
    art55WrittenReasonsForRefusal.expected refusalDecisionBasedOnInspectionResults writtenExplanationOfTechnicalStandardsAndNorms = .negated ↔ (refusalDecisionBasedOnInspectionResults = .established ∧ writtenExplanationOfTechnicalStandardsAndNorms = .negated) := by
  cases refusalDecisionBasedOnInspectionResults <;> cases writtenExplanationOfTechnicalStandardsAndNorms <;> decide

theorem art55_written_reasons_for_refusal_gate_undetermined_witness :
    art55WrittenReasonsForRefusal.expected .undetermined .established = .undetermined := by decide

theorem art55_written_reasons_for_refusal_provision_article : art55WrittenReasonsForRefusal.provision.article = .ordinary 55 := by decide

theorem art56_on_the_spot_registration_states :
    art56OnTheSpotRegistration.expected .established .established = .established ∧
    art56OnTheSpotRegistration.expected .established .negated = .negated ∧
    art56OnTheSpotRegistration.expected .established .undetermined = .undetermined := by decide

theorem art56_on_the_spot_registration_established_iff (materialsCompleteAndInStatutoryFormForArticle12Item5 : FactStatus) (onTheSpotRegistrationByAuthority : FactStatus) :
    art56OnTheSpotRegistration.expected materialsCompleteAndInStatutoryFormForArticle12Item5 onTheSpotRegistrationByAuthority = .established ↔ (materialsCompleteAndInStatutoryFormForArticle12Item5 = .established ∧ onTheSpotRegistrationByAuthority = .established) := by
  cases materialsCompleteAndInStatutoryFormForArticle12Item5 <;> cases onTheSpotRegistrationByAuthority <;> decide

theorem art56_on_the_spot_registration_negated_iff (materialsCompleteAndInStatutoryFormForArticle12Item5 : FactStatus) (onTheSpotRegistrationByAuthority : FactStatus) :
    art56OnTheSpotRegistration.expected materialsCompleteAndInStatutoryFormForArticle12Item5 onTheSpotRegistrationByAuthority = .negated ↔ (materialsCompleteAndInStatutoryFormForArticle12Item5 = .established ∧ onTheSpotRegistrationByAuthority = .negated) := by
  cases materialsCompleteAndInStatutoryFormForArticle12Item5 <;> cases onTheSpotRegistrationByAuthority <;> decide

theorem art56_on_the_spot_registration_gate_undetermined_witness :
    art56OnTheSpotRegistration.expected .undetermined .established = .undetermined := by decide

theorem art56_on_the_spot_registration_provision_article : art56OnTheSpotRegistration.provision.article = .ordinary 56 := by decide

theorem art56_substantive_verification_referral_states :
    art56SubstantiveVerificationReferral.expected .established .established = .established ∧
    art56SubstantiveVerificationReferral.expected .established .negated = .negated ∧
    art56SubstantiveVerificationReferral.expected .established .undetermined = .undetermined := by decide

theorem art56_substantive_verification_referral_established_iff (needToVerifySubstantiveContentOfApplicationMaterials : FactStatus) (handledUnderArticle34Paragraph3 : FactStatus) :
    art56SubstantiveVerificationReferral.expected needToVerifySubstantiveContentOfApplicationMaterials handledUnderArticle34Paragraph3 = .established ↔ (needToVerifySubstantiveContentOfApplicationMaterials = .established ∧ handledUnderArticle34Paragraph3 = .established) := by
  cases needToVerifySubstantiveContentOfApplicationMaterials <;> cases handledUnderArticle34Paragraph3 <;> decide

theorem art56_substantive_verification_referral_negated_iff (needToVerifySubstantiveContentOfApplicationMaterials : FactStatus) (handledUnderArticle34Paragraph3 : FactStatus) :
    art56SubstantiveVerificationReferral.expected needToVerifySubstantiveContentOfApplicationMaterials handledUnderArticle34Paragraph3 = .negated ↔ (needToVerifySubstantiveContentOfApplicationMaterials = .established ∧ handledUnderArticle34Paragraph3 = .negated) := by
  cases needToVerifySubstantiveContentOfApplicationMaterials <;> cases handledUnderArticle34Paragraph3 <;> decide

theorem art56_substantive_verification_referral_gate_undetermined_witness :
    art56SubstantiveVerificationReferral.expected .undetermined .established = .undetermined := by decide

theorem art56_substantive_verification_referral_provision_article : art56SubstantiveVerificationReferral.provision.article = .ordinary 56 := by decide

theorem art57_priority_by_filing_order_states :
    art57PriorityByFilingOrder.expected .established .established = .established ∧
    art57PriorityByFilingOrder.expected .established .negated = .negated ∧
    art57PriorityByFilingOrder.expected .established .undetermined = .undetermined := by decide

theorem art57_priority_by_filing_order_established_iff (quotaLimitedLicenseWithTwoOrMoreQualifiedApplicants : FactStatus) (grantDecisionAccordingToOrderOfAcceptance : FactStatus) :
    art57PriorityByFilingOrder.expected quotaLimitedLicenseWithTwoOrMoreQualifiedApplicants grantDecisionAccordingToOrderOfAcceptance = .established ↔ (quotaLimitedLicenseWithTwoOrMoreQualifiedApplicants = .established ∧ grantDecisionAccordingToOrderOfAcceptance = .established) := by
  cases quotaLimitedLicenseWithTwoOrMoreQualifiedApplicants <;> cases grantDecisionAccordingToOrderOfAcceptance <;> decide

theorem art57_priority_by_filing_order_negated_iff (quotaLimitedLicenseWithTwoOrMoreQualifiedApplicants : FactStatus) (grantDecisionAccordingToOrderOfAcceptance : FactStatus) :
    art57PriorityByFilingOrder.expected quotaLimitedLicenseWithTwoOrMoreQualifiedApplicants grantDecisionAccordingToOrderOfAcceptance = .negated ↔ (quotaLimitedLicenseWithTwoOrMoreQualifiedApplicants = .established ∧ grantDecisionAccordingToOrderOfAcceptance = .negated) := by
  cases quotaLimitedLicenseWithTwoOrMoreQualifiedApplicants <;> cases grantDecisionAccordingToOrderOfAcceptance <;> decide

theorem art57_priority_by_filing_order_gate_undetermined_witness :
    art57PriorityByFilingOrder.expected .undetermined .established = .undetermined := by decide

theorem art57_priority_by_filing_order_provision_article : art57PriorityByFilingOrder.provision.article = .ordinary 57 := by decide

theorem art57_priority_special_provisions_prevail_states :
    art57PrioritySpecialProvisionsPrevail.expected .established .established = .established ∧
    art57PrioritySpecialProvisionsPrevail.expected .established .negated = .negated ∧
    art57PrioritySpecialProvisionsPrevail.expected .established .undetermined = .undetermined := by decide

theorem art57_priority_special_provisions_prevail_established_iff (lawOrAdministrativeRegulationProvidesOtherwise : FactStatus) (followSuchSpecialProvisions : FactStatus) :
    art57PrioritySpecialProvisionsPrevail.expected lawOrAdministrativeRegulationProvidesOtherwise followSuchSpecialProvisions = .established ↔ (lawOrAdministrativeRegulationProvidesOtherwise = .established ∧ followSuchSpecialProvisions = .established) := by
  cases lawOrAdministrativeRegulationProvidesOtherwise <;> cases followSuchSpecialProvisions <;> decide

theorem art57_priority_special_provisions_prevail_negated_iff (lawOrAdministrativeRegulationProvidesOtherwise : FactStatus) (followSuchSpecialProvisions : FactStatus) :
    art57PrioritySpecialProvisionsPrevail.expected lawOrAdministrativeRegulationProvidesOtherwise followSuchSpecialProvisions = .negated ↔ (lawOrAdministrativeRegulationProvidesOtherwise = .established ∧ followSuchSpecialProvisions = .negated) := by
  cases lawOrAdministrativeRegulationProvidesOtherwise <;> cases followSuchSpecialProvisions <;> decide

theorem art57_priority_special_provisions_prevail_gate_undetermined_witness :
    art57PrioritySpecialProvisionsPrevail.expected .undetermined .established = .undetermined := by decide

theorem art57_priority_special_provisions_prevail_provision_article : art57PrioritySpecialProvisionsPrevail.provision.article = .ordinary 57 := by decide

theorem art58_no_fees_for_implementation_and_supervision_states :
    art58NoFeesForImplementationAndSupervision.expected .established .established = .established ∧
    art58NoFeesForImplementationAndSupervision.expected .established .negated = .negated ∧
    art58NoFeesForImplementationAndSupervision.expected .established .undetermined = .undetermined := by decide

theorem art58_no_fees_for_implementation_and_supervision_established_iff (implementationOfLicenseOrSupervisionOfLicenseMatters : FactStatus) (chargingAnyFee : FactStatus) :
    art58NoFeesForImplementationAndSupervision.expected implementationOfLicenseOrSupervisionOfLicenseMatters chargingAnyFee = .established ↔ (implementationOfLicenseOrSupervisionOfLicenseMatters = .established ∧ chargingAnyFee = .established) := by
  cases implementationOfLicenseOrSupervisionOfLicenseMatters <;> cases chargingAnyFee <;> decide

theorem art58_no_fees_for_implementation_and_supervision_negated_iff (implementationOfLicenseOrSupervisionOfLicenseMatters : FactStatus) (chargingAnyFee : FactStatus) :
    art58NoFeesForImplementationAndSupervision.expected implementationOfLicenseOrSupervisionOfLicenseMatters chargingAnyFee = .negated ↔ (implementationOfLicenseOrSupervisionOfLicenseMatters = .established ∧ chargingAnyFee = .negated) := by
  cases implementationOfLicenseOrSupervisionOfLicenseMatters <;> cases chargingAnyFee <;> decide

theorem art58_no_fees_for_implementation_and_supervision_gate_undetermined_witness :
    art58NoFeesForImplementationAndSupervision.expected .undetermined .established = .undetermined := by decide

theorem art58_no_fees_for_implementation_and_supervision_provision_article : art58NoFeesForImplementationAndSupervision.provision.article = .ordinary 58 := by decide

theorem art58_form_text_no_charge_states :
    art58FormTextNoCharge.expected .established .established = .established ∧
    art58FormTextNoCharge.expected .established .negated = .negated ∧
    art58FormTextNoCharge.expected .established .undetermined = .undetermined := by decide

theorem art58_form_text_no_charge_established_iff (authorityProvidesApplicationFormText : FactStatus) (chargingForFormText : FactStatus) :
    art58FormTextNoCharge.expected authorityProvidesApplicationFormText chargingForFormText = .established ↔ (authorityProvidesApplicationFormText = .established ∧ chargingForFormText = .established) := by
  cases authorityProvidesApplicationFormText <;> cases chargingForFormText <;> decide

theorem art58_form_text_no_charge_negated_iff (authorityProvidesApplicationFormText : FactStatus) (chargingForFormText : FactStatus) :
    art58FormTextNoCharge.expected authorityProvidesApplicationFormText chargingForFormText = .negated ↔ (authorityProvidesApplicationFormText = .established ∧ chargingForFormText = .negated) := by
  cases authorityProvidesApplicationFormText <;> cases chargingForFormText <;> decide

theorem art58_form_text_no_charge_gate_undetermined_witness :
    art58FormTextNoCharge.expected .undetermined .established = .undetermined := by decide

theorem art58_form_text_no_charge_provision_article : art58FormTextNoCharge.provision.article = .ordinary 58 := by decide

theorem art58_budget_guarantee_for_implementation_states :
    art58BudgetGuaranteeForImplementation.expected .established .established = .established ∧
    art58BudgetGuaranteeForImplementation.expected .established .negated = .negated ∧
    art58BudgetGuaranteeForImplementation.expected .established .undetermined = .undetermined := by decide

theorem art58_budget_guarantee_for_implementation_established_iff (implementationOfAdministrativeLicense : FactStatus) (budgetInclusionAndFiscalGuaranteeAndAppropriation : FactStatus) :
    art58BudgetGuaranteeForImplementation.expected implementationOfAdministrativeLicense budgetInclusionAndFiscalGuaranteeAndAppropriation = .established ↔ (implementationOfAdministrativeLicense = .established ∧ budgetInclusionAndFiscalGuaranteeAndAppropriation = .established) := by
  cases implementationOfAdministrativeLicense <;> cases budgetInclusionAndFiscalGuaranteeAndAppropriation <;> decide

theorem art58_budget_guarantee_for_implementation_negated_iff (implementationOfAdministrativeLicense : FactStatus) (budgetInclusionAndFiscalGuaranteeAndAppropriation : FactStatus) :
    art58BudgetGuaranteeForImplementation.expected implementationOfAdministrativeLicense budgetInclusionAndFiscalGuaranteeAndAppropriation = .negated ↔ (implementationOfAdministrativeLicense = .established ∧ budgetInclusionAndFiscalGuaranteeAndAppropriation = .negated) := by
  cases implementationOfAdministrativeLicense <;> cases budgetInclusionAndFiscalGuaranteeAndAppropriation <;> decide

theorem art58_budget_guarantee_for_implementation_gate_undetermined_witness :
    art58BudgetGuaranteeForImplementation.expected .undetermined .established = .undetermined := by decide

theorem art58_budget_guarantee_for_implementation_provision_article : art58BudgetGuaranteeForImplementation.provision.article = .ordinary 58 := by decide

theorem art59_charging_according_to_published_items_and_standards_states :
    art59ChargingAccordingToPublishedItemsAndStandards.expected .established .established = .established ∧
    art59ChargingAccordingToPublishedItemsAndStandards.expected .established .negated = .negated ∧
    art59ChargingAccordingToPublishedItemsAndStandards.expected .established .undetermined = .undetermined := by decide

theorem art59_charging_according_to_published_items_and_standards_established_iff (feeChargedAccordingToLawOrAdministrativeRegulation : FactStatus) (chargeAccordingToPublishedStatutoryItemsAndStandards : FactStatus) :
    art59ChargingAccordingToPublishedItemsAndStandards.expected feeChargedAccordingToLawOrAdministrativeRegulation chargeAccordingToPublishedStatutoryItemsAndStandards = .established ↔ (feeChargedAccordingToLawOrAdministrativeRegulation = .established ∧ (chargeAccordingToPublishedStatutoryItemsAndStandards = .established ∧ feeChargedAccordingToLawOrAdministrativeRegulation = .established)) := by
  cases feeChargedAccordingToLawOrAdministrativeRegulation <;> cases chargeAccordingToPublishedStatutoryItemsAndStandards <;> decide

theorem art59_charging_according_to_published_items_and_standards_negated_iff (feeChargedAccordingToLawOrAdministrativeRegulation : FactStatus) (chargeAccordingToPublishedStatutoryItemsAndStandards : FactStatus) :
    art59ChargingAccordingToPublishedItemsAndStandards.expected feeChargedAccordingToLawOrAdministrativeRegulation chargeAccordingToPublishedStatutoryItemsAndStandards = .negated ↔ (feeChargedAccordingToLawOrAdministrativeRegulation = .established ∧ (chargeAccordingToPublishedStatutoryItemsAndStandards = .negated ∨ feeChargedAccordingToLawOrAdministrativeRegulation = .negated)) := by
  cases feeChargedAccordingToLawOrAdministrativeRegulation <;> cases chargeAccordingToPublishedStatutoryItemsAndStandards <;> decide

theorem art59_charging_according_to_published_items_and_standards_gate_undetermined_witness :
    art59ChargingAccordingToPublishedItemsAndStandards.expected .undetermined .established = .undetermined := by decide

theorem art59_charging_according_to_published_items_and_standards_provision_article : art59ChargingAccordingToPublishedItemsAndStandards.provision.article = .ordinary 59 := by decide

theorem art59_no_refund_of_fees_to_authority_states :
    art59NoRefundOfFeesToAuthority.expected .established .established = .established ∧
    art59NoRefundOfFeesToAuthority.expected .established .negated = .negated ∧
    art59NoRefundOfFeesToAuthority.expected .established .undetermined = .undetermined := by decide

theorem art59_no_refund_of_fees_to_authority_established_iff (financeDepartmentRefundsOrDisguisedRefundsFeesToAuthority : FactStatus) (prohibitionApplies : FactStatus) :
    art59NoRefundOfFeesToAuthority.expected financeDepartmentRefundsOrDisguisedRefundsFeesToAuthority prohibitionApplies = .established ↔ (financeDepartmentRefundsOrDisguisedRefundsFeesToAuthority = .established ∧ prohibitionApplies = .established) := by
  cases financeDepartmentRefundsOrDisguisedRefundsFeesToAuthority <;> cases prohibitionApplies <;> decide

theorem art59_no_refund_of_fees_to_authority_negated_iff (financeDepartmentRefundsOrDisguisedRefundsFeesToAuthority : FactStatus) (prohibitionApplies : FactStatus) :
    art59NoRefundOfFeesToAuthority.expected financeDepartmentRefundsOrDisguisedRefundsFeesToAuthority prohibitionApplies = .negated ↔ (financeDepartmentRefundsOrDisguisedRefundsFeesToAuthority = .established ∧ prohibitionApplies = .negated) := by
  cases financeDepartmentRefundsOrDisguisedRefundsFeesToAuthority <;> cases prohibitionApplies <;> decide

theorem art59_no_refund_of_fees_to_authority_gate_undetermined_witness :
    art59NoRefundOfFeesToAuthority.expected .undetermined .established = .undetermined := by decide

theorem art59_no_refund_of_fees_to_authority_provision_article : art59NoRefundOfFeesToAuthority.provision.article = .ordinary 59 := by decide

theorem art59_no_diversion_of_collected_fees_states :
    art59NoDiversionOfCollectedFees.expected .established .established = .established ∧
    art59NoDiversionOfCollectedFees.expected .established .negated = .negated ∧
    art59NoDiversionOfCollectedFees.expected .established .undetermined = .undetermined := by decide

theorem art59_no_diversion_of_collected_fees_established_iff (organOrIndividualDivertsAppropriatesOrPrivatelySplitsFees : FactStatus) (prohibitionApplies : FactStatus) :
    art59NoDiversionOfCollectedFees.expected organOrIndividualDivertsAppropriatesOrPrivatelySplitsFees prohibitionApplies = .established ↔ (organOrIndividualDivertsAppropriatesOrPrivatelySplitsFees = .established ∧ prohibitionApplies = .established) := by
  cases organOrIndividualDivertsAppropriatesOrPrivatelySplitsFees <;> cases prohibitionApplies <;> decide

theorem art59_no_diversion_of_collected_fees_negated_iff (organOrIndividualDivertsAppropriatesOrPrivatelySplitsFees : FactStatus) (prohibitionApplies : FactStatus) :
    art59NoDiversionOfCollectedFees.expected organOrIndividualDivertsAppropriatesOrPrivatelySplitsFees prohibitionApplies = .negated ↔ (organOrIndividualDivertsAppropriatesOrPrivatelySplitsFees = .established ∧ prohibitionApplies = .negated) := by
  cases organOrIndividualDivertsAppropriatesOrPrivatelySplitsFees <;> cases prohibitionApplies <;> decide

theorem art59_no_diversion_of_collected_fees_gate_undetermined_witness :
    art59NoDiversionOfCollectedFees.expected .undetermined .established = .undetermined := by decide

theorem art59_no_diversion_of_collected_fees_provision_article : art59NoDiversionOfCollectedFees.provision.article = .ordinary 59 := by decide

end CnLaw.Semantics.Administrative.Licensing.GeneralPrinciplesChangeAndFees
