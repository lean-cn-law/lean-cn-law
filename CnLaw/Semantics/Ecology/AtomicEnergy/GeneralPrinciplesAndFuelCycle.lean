import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国原子能法》总则、科学研究与核燃料循环前段

2025年9月12日第十四届全国人民代表大会常务委员会第十七次会议通过，
自2026年1月15日起施行，共62条。
官方现行全文与仓库固定镜像、逐条语料三方逐字核对。
本专题为第1—20、26—35条共30条，覆盖总则、原子能科学研究与技术开发、
核燃料循环、核反应堆与核技术应用前段的完整制度专题合批。
全国库生态环境法 S025（93款规范节点／108条霍菲尔德规范），
逐字引文取自该固定镜像 i_0—i_51（对应 s_1—s_35 目标区间，45 个规范节点／47 条逐字引文），
并与 corpus/national/cn_07_025/articles 逐条语料、官方现行全文三方核对。
版别键取施行日 2026-01-15，与同目录 LicensingAndResponse.lean、
LiabilityAndControl.lean 的 .inEdition 绑定一致；
本法无集中 legal_edition_family 登记，沿用字面 .inEdition。
本区间无条号位移，旧版条号陷阱已排除。

纯宣示性、倡导性、政策性、目的性条款（镜像标 .purpose 及以国家加强/支持/鼓励/推动/建立
表述的政策性条款）不立语义模型，其条文身份在双语映射与专题记录逐条披露，
不据政策目标推断具体权利义务；含「等」「等方面」的开放列举止于镜像引文，
列举项文字只在 externalFacts、双语映射与范围边界披露，
不虚构镜像不存在的引文字句，也不建有限枚举。
同法既有登记分片仅覆盖第21、23、25、36、37、41、43、45、46、48、52、54、55、56、61条，
本区间零覆盖；按 article_dedup_index --lookup 落入唯一权威目录
CnLaw/Semantics/Ecology/AtomicEnergy，不新建专题子目录。

三值状态复用 CnLaw.Kernel.Organization 的 FactStatus 强克莱尼语义：
合取由 negated 主导，析取由 established 主导；权限规范与羁束义务分列，
许可性授权与定义规范各自独立；第7条前两款、第28条第一款前后段以二分量逐分量锁死；
许可/审批、必要条与转致作失败关闭门控，必要条未获确证时返回未定、不越级；
法定例外（第7条第三款、第31条第二款）以独立门控表达、不否定一般规则；
禁止与排除性定义不以 .not 倒置含义，本模块代码层零 .not 取反；
开放列举、转致与开放概念由外部事实核定，不臆断穷尽，不臆造天数、月数、金额、比例、
机关清单、办法内容或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，
日期不以裸 Nat 表达；多分量输出逐分量锁死，术语相对性按法按条按款限定作用域。

-/

namespace CnLaw.Semantics.Ecology.AtomicEnergy.GeneralPrinciplesAndFuelCycle
open CnLaw CnLaw.Organization

-- anti-false-negative-ok: 本条引文中的核反应种类、环节、方式、方面、政策措施、管理制度与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 本法所称原子能，也称核能，是指裂变、聚变、衰变等核反应释放的能量 -/
@[legal_model] def art2AtomicEnergyDefinition : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_025", "2026-01-15"⟩ (.ordinary 2) "2"
       "本法所称原子能，也称核能，是指裂变、聚变、衰变等核反应释放的能量。"
     methods := [.literal, .systematic]
     conclusion := "本法所称原子能，也称核能，是指裂变、聚变、衰变等核反应释放的能量"
     scopeNote := "第2条第2款为定义规范：以核反应释放能量与裂变、聚变、衰变等核反应种类开放列举两项合取作失败关闭门控，锁定本法所称原子能也称核能的术语作用域；「等」为法条明文开放列举由外部事实核定、不臆断穷尽，不据定义推断具体活动范围或审批条件。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["本法所称原子能，也称核能", "是指裂变、聚变、衰变等核反应释放的能量"] },
   fun nuclearReactionEnergyRelease fissionFusionDecayOpenEnumeration atomicEnergyTermScope => if (nuclearReactionEnergyRelease).and (fissionFusionDecayOpenEnumeration) = .established then atomicEnergyTermScope else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的核反应种类、环节、方式、方面、政策措施、管理制度与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 国务院核工业主管部门、能源主管部门、核安全监督管理部门按照职责分工负责原子能研究、开发和利用活动的管理和监督 -/
@[legal_model] def art5ThreeDepartmentsAuthority : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_025", "2026-01-15"⟩ (.ordinary 5) "1"
       "国务院核工业主管部门、能源主管部门、核安全监督管理部门按照职责分工负责原子能研究、开发和利用活动的管理和监督。"
     methods := [.literal, .systematic]
     conclusion := "国务院核工业主管部门、能源主管部门、核安全监督管理部门按照职责分工负责原子能研究、开发和利用活动的管理和监督"
     scopeNote := "第5条第1款为部门权限规范：以国务院核工业主管部门、能源主管部门、核安全监督管理部门三类主体与按照职责分工两项合取作失败关闭门控，锁定对原子能研究开发和利用活动的管理和监督权限；按职责分工为相对性必要条由外部核定，不外推为专属职权或排除其他部门。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国务院核工业主管部门、能源主管部门、核安全监督管理部门", "按照职责分工负责", "原子能研究、开发和利用活动的管理和监督"] },
   fun threeStateCouncilDepartments accordingToRespectiveDivisionOfDuties managementAndSupervisionAuthority => if (threeStateCouncilDepartments).and (accordingToRespectiveDivisionOfDuties) = .established then managementAndSupervisionAuthority else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的核反应种类、环节、方式、方面、政策措施、管理制度与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 国务院其他有关部门在各自职责范围内负责有关原子能研究、开发和利用活动的管理和监督工作 -/
@[legal_model] def art5OtherDepartmentsAuthority : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_025", "2026-01-15"⟩ (.ordinary 5) "2"
       "国务院其他有关部门在各自职责范围内负责有关原子能研究、开发和利用活动的管理和监督工作。"
     methods := [.literal, .systematic]
     conclusion := "国务院其他有关部门在各自职责范围内负责有关原子能研究、开发和利用活动的管理和监督工作"
     scopeNote := "第5条第2款为部门权限规范：以国务院其他有关部门与在各自职责范围内两项合取作失败关闭门控，锁定有关原子能研究开发和利用活动的管理和监督工作；与第1款按主体分列、互不推导，职责范围相对性按款限定作用域。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国务院其他有关部门", "在各自职责范围内负责", "有关原子能研究、开发和利用活动的管理和监督工作"] },
   fun otherStateCouncilDepartments withinRespectiveScopeOfDuties relatedManagementAndSupervision => if (otherStateCouncilDepartments).and (withinRespectiveScopeOfDuties) = .established then relatedManagementAndSupervision else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的核反应种类、环节、方式、方面、政策措施、管理制度与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 县级以上地方人民政府及其有关部门对本行政区域内的原子能研究、开发和利用活动予以支持，按照法律、行政法规的规定履行相应的管理和监督职责 -/
@[legal_model] def art5LocalGovernmentDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_025", "2026-01-15"⟩ (.ordinary 5) "3"
       "县级以上地方人民政府及其有关部门对本行政区域内的原子能研究、开发和利用活动予以支持，按照法律、行政法规的规定履行相应的管理和监督职责。"
     methods := [.literal, .systematic]
     conclusion := "县级以上地方人民政府及其有关部门对本行政区域内的原子能研究、开发和利用活动予以支持，按照法律、行政法规的规定履行相应的管理和监督职责"
     scopeNote := "第5条第3款为羁束义务：以县级以上地方人民政府及其有关部门与本行政区域内支持两项合取作失败关闭门控，触发按照法律、行政法规的规定履行相应的管理和监督职责；转致由外部事实核定，不臆造地方性管理目录或权限层级，不把支持弱化为无义务的政策宣示。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["县级以上地方人民政府及其有关部门", "对本行政区域内的原子能研究、开发和利用活动予以支持", "按照法律、行政法规的规定履行相应的管理和监督职责"] },
   fun localGovernmentsAndDepartments supportWithinAdministrativeRegion dutiesAccordingToLawsAndRegulations => if (localGovernmentsAndDepartments).and (supportWithinAdministrativeRegion) = .established then dutiesAccordingToLawsAndRegulations else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的核反应种类、环节、方式、方面、政策措施、管理制度与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 有关行政机关、企业事业单位应当依法做好原子能研究、开发和利用活动中安全监督管理、环境影响评价等方面的信息公开工作 -/
@[legal_model] def art7InformationDisclosureDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_025", "2026-01-15"⟩ (.ordinary 7) "1"
       "有关行政机关、企业事业单位应当依法做好原子能研究、开发和利用活动中安全监督管理、环境影响评价等方面的信息公开工作。"
     methods := [.literal, .systematic]
     conclusion := "有关行政机关、企业事业单位应当依法做好原子能研究、开发和利用活动中安全监督管理、环境影响评价等方面的信息公开工作"
     scopeNote := "第7条第1款为羁束义务：以有关行政机关、企业事业单位与依法两项合取作失败关闭门控，触发做好安全监督管理、环境影响评价等方面的信息公开工作；依法为必要条、未获确证时返回未定、不越级，「等方面」为开放列举由外部核定、不臆断穷尽。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["有关行政机关、企业事业单位", "应当依法做好", "原子能研究、开发和利用活动中安全监督管理、环境影响评价等方面的信息公开工作"] },
   fun relevantAdministrativeOrgansAndEnterprises accordingToLaw informationDisclosureInSafetyAndEia => if (relevantAdministrativeOrgansAndEnterprises).and (accordingToLaw) = .established then informationDisclosureInSafetyAndEia else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的核反应种类、环节、方式、方面、政策措施、管理制度与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 对原子能研究、开发和利用活动中影响公众利益的重大事项，有关行政机关、企业事业单位应当加强与公众的沟通，征求利益相关方的意见，并以适当形式反馈 -/
@[legal_model] def art7PublicParticipationDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_025", "2026-01-15"⟩ (.ordinary 7) "2"
       "对原子能研究、开发和利用活动中影响公众利益的重大事项，有关行政机关、企业事业单位应当加强与公众的沟通，征求利益相关方的意见，并以适当形式反馈。"
     methods := [.literal, .systematic]
     conclusion := "对原子能研究、开发和利用活动中影响公众利益的重大事项，有关行政机关、企业事业单位应当加强与公众的沟通，征求利益相关方的意见，并以适当形式反馈"
     scopeNote := "第7条第2款为羁束义务：以影响公众利益的重大事项为失败关闭门控，触发加强与公众的沟通、征求利益相关方的意见与以适当形式反馈三项并列、由 negated 主导合取；不据重大事项表述推断具体程序、期限或反馈形式，不把应当弱化为可以。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["对原子能研究、开发和利用活动中影响公众利益的重大事项", "应当加强与公众的沟通，征求利益相关方的意见", "并以适当形式反馈"] },
   fun majorMattersAffectingPublicInterest communicationAndSolicitOpinions feedbackInAppropriateForm => if majorMattersAffectingPublicInterest = .established then (communicationAndSolicitOpinions).and (feedbackInAppropriateForm) else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的核反应种类、环节、方式、方面、政策措施、管理制度与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 前两款规定的信息公开和公众参与涉及国家秘密、商业秘密、个人信息的，按照国家有关规定执行 -/
@[legal_model] def art7SecrecyExemption : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_025", "2026-01-15"⟩ (.ordinary 7) "3"
       "前两款规定的信息公开和公众参与涉及国家秘密、商业秘密、个人信息的，按照国家有关规定执行。"
     methods := [.literal, .systematic]
     conclusion := "前两款规定的信息公开和公众参与涉及国家秘密、商业秘密、个人信息的，按照国家有关规定执行"
     scopeNote := "第7条第3款为法定例外独立门控：涉及国家秘密、商业秘密、个人信息的，按照国家有关规定执行；例外不否定前两款信息公开与公众参与的一般规则，不以 .not 倒置含义，与前两款门控互不推导，国家有关规定为转致由外部事实核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["前两款规定的信息公开和公众参与涉及国家秘密、商业秘密、个人信息的", "按照国家有关规定执行"] },
   fun stateSecretsTradeSecretsPersonalInformation accordingToRelevantStateProvisions => if stateSecretsTradeSecretsPersonalInformation = .established then accordingToRelevantStateProvisions else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的核反应种类、环节、方式、方面、政策措施、管理制度与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 有关行政机关、企业事业单位应当依法做好原子能研究、开发和利用活动中安全监督管理、环境影响评价等方面的信息公开工作 -/
@[legal_model] def art7DisclosureAndParticipationTwoComponents : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_025", "2026-01-15"⟩ (.ordinary 7) "1"
       "有关行政机关、企业事业单位应当依法做好原子能研究、开发和利用活动中安全监督管理、环境影响评价等方面的信息公开工作。"
     methods := [.literal, .systematic]
     conclusion := "有关行政机关、企业事业单位应当依法做好原子能研究、开发和利用活动中安全监督管理、环境影响评价等方面的信息公开工作"
     scopeNote := "第7条前两款按二分量逐分量锁死：以有关行政机关、企业事业单位为门控，第一分量锁定依法信息公开义务，第二分量锁定重大事项下的公众参与义务，两个分量互不推导；第3款国家秘密、商业秘密、个人信息的法定例外以独立门控表达，不否定两个分量、不以 .not 倒置。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["有关行政机关、企业事业单位", "安全监督管理、环境影响评价等方面的信息公开工作", "影响公众利益的重大事项，应当加强与公众的沟通，征求利益相关方的意见，并以适当形式反馈"] },
   fun relevantAdministrativeOrgansAndEnterprises informationDisclosureDutyComponent publicParticipationDutyComponent => (if relevantAdministrativeOrgansAndEnterprises = .established then informationDisclosureDutyComponent else .undetermined, if relevantAdministrativeOrgansAndEnterprises = .established then publicParticipationDutyComponent else .undetermined)⟩

-- anti-false-negative-ok: 本条引文中的核反应种类、环节、方式、方面、政策措施、管理制度与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 中华人民共和国履行缔结或者参加的国际条约所规定的义务，反对和禁止一切形式的核扩散活动，防范和应对核恐怖主义威胁，推动构建公平、合作、共赢的国际核安全体系 -/
@[legal_model] def art9TreatyObligationsDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_025", "2026-01-15"⟩ (.ordinary 9) "2"
       "中华人民共和国履行缔结或者参加的国际条约所规定的义务，反对和禁止一切形式的核扩散活动，防范和应对核恐怖主义威胁，推动构建公平、合作、共赢的国际核安全体系。"
     methods := [.literal, .systematic]
     conclusion := "中华人民共和国履行缔结或者参加的国际条约所规定的义务，反对和禁止一切形式的核扩散活动，防范和应对核恐怖主义威胁，推动构建公平、合作、共赢的国际核安全体系"
     scopeNote := "第9条第2款为羁束义务：以中华人民共和国履行缔结或者参加的国际条约所规定的义务为门控，触发反对和禁止一切形式的核扩散活动、防范和应对核恐怖主义威胁与推动构建国际核安全体系的并列合取、由 negated 主导；条约义务为转致由外部核定，不臆造条约清单或义务内容。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["中华人民共和国履行缔结或者参加的国际条约所规定的义务", "反对和禁止一切形式的核扩散活动", "防范和应对核恐怖主义威胁，推动构建公平、合作、共赢的国际核安全体系"] },
   fun treatiesConcludedOrAccededTo fulfillObligationsAndOpposeProliferation preventNuclearTerrorismAndIntlSecuritySystem => if treatiesConcludedOrAccededTo = .established then (fulfillObligationsAndOpposeProliferation).and (preventNuclearTerrorismAndIntlSecuritySystem) else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的核反应种类、环节、方式、方面、政策措施、管理制度与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 对在原子能研究、开发和利用活动中做出突出贡献的单位和个人，按照国家有关规定给予表彰、奖励 -/
@[legal_model] def art11CommendationReward : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_025", "2026-01-15"⟩ (.ordinary 11) "1"
       "对在原子能研究、开发和利用活动中做出突出贡献的单位和个人，按照国家有关规定给予表彰、奖励。"
     methods := [.literal, .systematic]
     conclusion := "对在原子能研究、开发和利用活动中做出突出贡献的单位和个人，按照国家有关规定给予表彰、奖励"
     scopeNote := "第11条为表彰奖励规范：以做出突出贡献的单位和个人与按照国家有关规定两项合取作失败关闭门控，触发给予表彰、奖励；按照国家有关规定为转致必要条由外部核定，不臆造奖励条件、等级或数额，不把授权升格为羁束义务。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["对在原子能研究、开发和利用活动中做出突出贡献的单位和个人", "按照国家有关规定给予表彰、奖励"] },
   fun unitsAndIndividualsWithOutstandingContributions accordingToRelevantStateProvisions commendationAndReward => if (unitsAndIndividualsWithOutstandingContributions).and (accordingToRelevantStateProvisions) = .established then commendationAndReward else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的核反应种类、环节、方式、方面、政策措施、管理制度与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 原子能领域专业人才应当坚持立德为先、诚信为本，弘扬科学家精神，遵守学术和伦理规范，恪守职业道德 -/
@[legal_model] def art12ProfessionalEthicsDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_025", "2026-01-15"⟩ (.ordinary 12) "2"
       "原子能领域专业人才应当坚持立德为先、诚信为本，弘扬科学家精神，遵守学术和伦理规范，恪守职业道德。"
     methods := [.literal, .systematic]
     conclusion := "原子能领域专业人才应当坚持立德为先、诚信为本，弘扬科学家精神，遵守学术和伦理规范，恪守职业道德"
     scopeNote := "第12条第2款为羁束义务：以原子能领域专业人才与坚持立德为先、诚信为本两项合取作失败关闭门控，触发弘扬科学家精神、遵守学术和伦理规范、恪守职业道德的并列内容；不据职业道德表述推断具体资格认定、处分种类或责任后果。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["原子能领域专业人才", "应当坚持立德为先、诚信为本", "弘扬科学家精神，遵守学术和伦理规范，恪守职业道德"] },
   fun professionalsInAtomicEnergyField moralityAndIntegrityFirst academicEthicsAndProfessionalConduct => if (professionalsInAtomicEnergyField).and (moralityAndIntegrityFirst) = .established then academicEthicsAndProfessionalConduct else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的核反应种类、环节、方式、方面、政策措施、管理制度与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 原子能科学研究与技术开发专项规划应当统筹基础理论、前沿领域、市场应用类研究项目，兼顾原子能行业相关发展需求，提高原子能产业的安全性、经济性和可持续性 -/
@[legal_model] def art15SpecialPlanCoordinationDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_025", "2026-01-15"⟩ (.ordinary 15) "2"
       "原子能科学研究与技术开发专项规划应当统筹基础理论、前沿领域、市场应用类研究项目，兼顾原子能行业相关发展需求，提高原子能产业的安全性、经济性和可持续性。"
     methods := [.literal, .systematic]
     conclusion := "原子能科学研究与技术开发专项规划应当统筹基础理论、前沿领域、市场应用类研究项目，兼顾原子能行业相关发展需求，提高原子能产业的安全性、经济性和可持续性"
     scopeNote := "第15条第2款为羁束义务：以原子能科学研究与技术开发专项规划为门控，触发统筹基础理论、前沿领域、市场应用类研究项目，兼顾原子能行业相关发展需求与提高产业的安全性、经济性和可持续性的并列合取、由 negated 主导；不臆造项目分类标准或考核指标。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["原子能科学研究与技术开发专项规划应当统筹基础理论、前沿领域、市场应用类研究项目", "兼顾原子能行业相关发展需求", "提高原子能产业的安全性、经济性和可持续性"] },
   fun scienceAndTechDevelopmentSpecialPlan coordinateBasicFrontierAppliedResearch safetyEconomySustainability => if scienceAndTechDevelopmentSpecialPlan = .established then (coordinateBasicFrontierAppliedResearch).and (safetyEconomySustainability) else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的核反应种类、环节、方式、方面、政策措施、管理制度与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 核燃料循环体系包括铀（钍）矿勘查、开采冶炼、纯化转化、同位素分离、燃料元件制造、乏燃料后处理等环节 -/
@[legal_model] def art19FuelCycleDefinition : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_025", "2026-01-15"⟩ (.ordinary 19) "2"
       "核燃料循环体系包括铀（钍）矿勘查、开采冶炼、纯化转化、同位素分离、燃料元件制造、乏燃料后处理等环节。"
     methods := [.literal, .systematic]
     conclusion := "核燃料循环体系包括铀（钍）矿勘查、开采冶炼、纯化转化、同位素分离、燃料元件制造、乏燃料后处理等环节"
     scopeNote := "第19条第2款为定义规范：以核燃料循环体系与所列环节两项合取作失败关闭门控，锁定术语作用域；铀（钍）矿勘查、开采冶炼、纯化转化、同位素分离、燃料元件制造、乏燃料后处理等环节为含「等」的开放列举由外部核定，不臆断穷尽、不建有限枚举。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["核燃料循环体系包括", "铀（钍）矿勘查、开采冶炼、纯化转化、同位素分离、燃料元件制造、乏燃料后处理等环节"] },
   fun nuclearFuelCycleSystem listedFuelCycleStages openEnumerationOfStages => if (nuclearFuelCycleSystem).and (listedFuelCycleStages) = .established then openEnumerationOfStages else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的核反应种类、环节、方式、方面、政策措施、管理制度与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 国务院核工业主管部门负责组织编制核燃料循环中长期发展专项规划，统筹核燃料生产能力和布局 -/
@[legal_model] def art20FuelCyclePlanAuthority : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_025", "2026-01-15"⟩ (.ordinary 20) "1"
       "国务院核工业主管部门负责组织编制核燃料循环中长期发展专项规划，统筹核燃料生产能力和布局。"
     methods := [.literal, .systematic]
     conclusion := "国务院核工业主管部门负责组织编制核燃料循环中长期发展专项规划，统筹核燃料生产能力和布局"
     scopeNote := "第20条为组织编制权限规范：以国务院核工业主管部门为门控，触发负责组织编制核燃料循环中长期发展专项规划与统筹核燃料生产能力和布局两项并列合取、由 negated 主导；权限不升格为行政许可权或羁束义务，不臆造规划内容、期限或布局标准。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国务院核工业主管部门负责组织编制核燃料循环中长期发展专项规划", "统筹核燃料生产能力和布局"] },
   fun stateCouncilNuclearIndustryDepartment organizeMidAndLongTermSpecialPlan coordinateCapacityAndLayout => if stateCouncilNuclearIndustryDepartment = .established then (organizeMidAndLongTermSpecialPlan).and (coordinateCapacityAndLayout) else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的核反应种类、环节、方式、方面、政策措施、管理制度与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 在确保国家安全的前提下，国家允许核燃料循环产业相关企业有效利用资本市场，逐步形成核燃料循环产业多元化投入机制 -/
@[legal_model] def art26CapitalMarketPermission : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_025", "2026-01-15"⟩ (.ordinary 26) "1"
       "在确保国家安全的前提下，国家允许核燃料循环产业相关企业有效利用资本市场，逐步形成核燃料循环产业多元化投入机制。"
     methods := [.literal, .systematic]
     conclusion := "在确保国家安全的前提下，国家允许核燃料循环产业相关企业有效利用资本市场，逐步形成核燃料循环产业多元化投入机制"
     scopeNote := "第26条为许可性授权：以在确保国家安全的前提下与核燃料循环产业相关企业两项合取作许可性质失败关闭门控，触发国家允许有效利用资本市场、逐步形成核燃料循环产业多元化投入机制；国家安全前提未获确证时返回未定、不越级，不把允许编码为羁束义务，不臆造资本市场工具、准入条件或投入比例。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["在确保国家安全的前提下", "国家允许核燃料循环产业相关企业有效利用资本市场", "逐步形成核燃料循环产业多元化投入机制"] },
   fun ensuringNationalSecurityPremise nuclearFuelCycleEnterprises effectiveUseOfCapitalMarketsAndDiversifiedInvestment => if (ensuringNationalSecurityPremise).and (nuclearFuelCycleEnterprises) = .established then effectiveUseOfCapitalMarketsAndDiversifiedInvestment else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的核反应种类、环节、方式、方面、政策措施、管理制度与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 国务院能源主管部门负责核电管理，组织编制国家核电发展规划 -/
@[legal_model] def art28NuclearPowerManagementAuthority : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_025", "2026-01-15"⟩ (.ordinary 28) "1"
       "国务院能源主管部门负责核电管理，组织编制国家核电发展规划。"
     methods := [.literal, .systematic]
     conclusion := "国务院能源主管部门负责核电管理，组织编制国家核电发展规划"
     scopeNote := "第28条第1款前段为权限规范：以国务院能源主管部门为门控，触发负责核电管理与组织编制国家核电发展规划两项并列合取、由 negated 主导；不外推为核电项目核准权或核安全监督管理权，不臆造规划内容或期限。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国务院能源主管部门负责核电管理", "组织编制国家核电发展规划"] },
   fun stateCouncilEnergyDepartment nuclearPowerManagement organizeNationalNuclearPowerDevelopmentPlan => if stateCouncilEnergyDepartment = .established then (nuclearPowerManagement).and (organizeNationalNuclearPowerDevelopmentPlan) else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的核反应种类、环节、方式、方面、政策措施、管理制度与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 核电发展规划按照规定的程序报国务院批准 -/
@[legal_model] def art28PlanApprovalProcedure : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_025", "2026-01-15"⟩ (.ordinary 28) "1"
       "核电发展规划按照规定的程序报国务院批准。"
     methods := [.literal, .systematic]
     conclusion := "核电发展规划按照规定的程序报国务院批准"
     scopeNote := "第28条第1款中段为程序规范：以核电发展规划与按照规定的程序两项合取作必要条失败关闭门控，触发报国务院批准；程序未获确证时返回未定、不越级，不把未批准编码为禁止，规定的程序为转致由外部核定、不臆造审批层级或期限。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["核电发展规划", "按照规定的程序报国务院批准"] },
   fun nuclearPowerDevelopmentPlan accordingToPrescribedProcedures submitToStateCouncilForApproval => if (nuclearPowerDevelopmentPlan).and (accordingToPrescribedProcedures) = .established then submitToStateCouncilForApproval else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的核反应种类、环节、方式、方面、政策措施、管理制度与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 核电站建设项目由国务院核准 -/
@[legal_model] def art28PlantProjectApproval : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_025", "2026-01-15"⟩ (.ordinary 28) "1"
       "核电站建设项目由国务院核准。"
     methods := [.literal, .systematic]
     conclusion := "核电站建设项目由国务院核准"
     scopeNote := "第28条第1款后段为核准权限归属规范：以核电站建设项目为门控，触发由国务院核准；只锁定核准主体，不折算核准条件、程序、期限或项目范围，不把核准权限编码为项目单位的羁束义务或自动获批效果。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["核电站建设项目由国务院核准"] },
   fun nuclearPowerPlantConstructionProject approvalByStateCouncil => if nuclearPowerPlantConstructionProject = .established then approvalByStateCouncil else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的核反应种类、环节、方式、方面、政策措施、管理制度与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 国务院能源主管部门负责核电管理，组织编制国家核电发展规划 -/
@[legal_model] def art28NuclearPowerTwoComponents : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_025", "2026-01-15"⟩ (.ordinary 28) "1"
       "国务院能源主管部门负责核电管理，组织编制国家核电发展规划。"
     methods := [.literal, .systematic]
     conclusion := "国务院能源主管部门负责核电管理，组织编制国家核电发展规划"
     scopeNote := "第28条第1款前段权限与后段核准按二分量逐分量锁死：以国务院能源主管部门为门控，第一分量锁定核电管理与组织编制国家核电发展规划，第二分量锁定核电站建设项目由国务院核准，两个分量互不推导；中段报国务院批准程序以独立必要条门控表达，不与两个分量互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国务院能源主管部门", "负责核电管理，组织编制国家核电发展规划", "核电站建设项目由国务院核准"] },
   fun stateCouncilEnergyDepartment managementAndPlanComponent plantProjectApprovalComponent => (if stateCouncilEnergyDepartment = .established then managementAndPlanComponent else .undetermined, if stateCouncilEnergyDepartment = .established then plantProjectApprovalComponent else .undetermined)⟩

-- anti-false-negative-ok: 本条引文中的核反应种类、环节、方式、方面、政策措施、管理制度与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 核反应堆的选址、设计、建造、调试、运行和管理等应当遵守有关法律、行政法规的规定 -/
@[legal_model] def art30ReactorComplianceDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_025", "2026-01-15"⟩ (.ordinary 30) "1"
       "核反应堆的选址、设计、建造、调试、运行和管理等应当遵守有关法律、行政法规的规定。"
     methods := [.literal, .systematic]
     conclusion := "核反应堆的选址、设计、建造、调试、运行和管理等应当遵守有关法律、行政法规的规定"
     scopeNote := "第30条为羁束义务：以核反应堆的选址、设计、建造、调试、运行和管理等活动与有关法律、行政法规的规定两项合取作失败关闭门控，触发遵守义务；「等」为开放列举、有关规定为转致，均由外部事实核定，不臆造许可条件、技术标准或责任后果。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["核反应堆的选址、设计、建造、调试、运行和管理等", "应当遵守有关法律、行政法规的规定"] },
   fun reactorSitingDesignConstructionCommissioningOperationManagement accordingToRelevantLawsAndRegulations complianceDuty => if (reactorSitingDesignConstructionCommissioningOperationManagement).and (accordingToRelevantLawsAndRegulations) = .established then complianceDuty else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的核反应种类、环节、方式、方面、政策措施、管理制度与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 核设施营运单位应当按照国家规定预提核设施退役费用、放射性废物处置费用，列入投资概算、生产成本，专门用于核设施退役、放射性废物处置 -/
@[legal_model] def art31DecommissioningCostDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_025", "2026-01-15"⟩ (.ordinary 31) "1"
       "核设施营运单位应当按照国家规定预提核设施退役费用、放射性废物处置费用，列入投资概算、生产成本，专门用于核设施退役、放射性废物处置。"
     methods := [.literal, .systematic]
     conclusion := "核设施营运单位应当按照国家规定预提核设施退役费用、放射性废物处置费用，列入投资概算、生产成本，专门用于核设施退役、放射性废物处置"
     scopeNote := "第31条第1款为羁束义务：以核设施营运单位与按照国家规定预提核设施退役费用、放射性废物处置费用两项合取作失败关闭门控，触发列入投资概算、生产成本与专门用于核设施退役、放射性废物处置的并列合取、由 negated 主导；不臆造数额、比例、计提周期或账户规则。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["核设施营运单位应当按照国家规定预提核设施退役费用、放射性废物处置费用", "列入投资概算、生产成本", "专门用于核设施退役、放射性废物处置"] },
   fun nuclearFacilityOperatingUnit setAsideDecommissioningAndWasteDisposalCosts includedInEstimateCostAndDedicatedUse => if (nuclearFacilityOperatingUnit).and (setAsideDecommissioningAndWasteDisposalCosts) = .established then includedInEstimateCostAndDedicatedUse else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的核反应种类、环节、方式、方面、政策措施、管理制度与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 承担非营利性任务的核设施退役费用，按照财政事权和支出责任划分原则，由中央和地方财政承担 -/
@[legal_model] def art31NonprofitCostFiscalDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_025", "2026-01-15"⟩ (.ordinary 31) "2"
       "承担非营利性任务的核设施退役费用，按照财政事权和支出责任划分原则，由中央和地方财政承担。"
     methods := [.literal, .systematic]
     conclusion := "承担非营利性任务的核设施退役费用，按照财政事权和支出责任划分原则，由中央和地方财政承担"
     scopeNote := "第31条第2款为独立例外门控：以承担非营利性任务的核设施退役费用与按照财政事权和支出责任划分原则两项合取作失败关闭门控，触发由中央和地方财政承担；例外不否定第1款营运单位预提义务的一般规则，不以 .not 倒置含义，两款互不推导，不臆造分担比例或预算科目。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["承担非营利性任务的核设施退役费用", "按照财政事权和支出责任划分原则", "由中央和地方财政承担"] },
   fun nonprofitTaskDecommissioningCosts fiscalAuthorityAndExpenditureResponsibilityDivision borneByCentralAndLocalFinance => if (nonprofitTaskDecommissioningCosts).and (fiscalAuthorityAndExpenditureResponsibilityDivision) = .established then borneByCentralAndLocalFinance else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的核反应种类、环节、方式、方面、政策措施、管理制度与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 国务院核工业、生态环境、公安、卫生健康、疾病预防控制等主管部门按照职责分工加强对核技术应用活动的管理和监督 -/
@[legal_model] def art33NuclearTechSupervisionAuthority : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_025", "2026-01-15"⟩ (.ordinary 33) "1"
       "国务院核工业、生态环境、公安、卫生健康、疾病预防控制等主管部门按照职责分工加强对核技术应用活动的管理和监督。"
     methods := [.literal, .systematic]
     conclusion := "国务院核工业、生态环境、公安、卫生健康、疾病预防控制等主管部门按照职责分工加强对核技术应用活动的管理和监督"
     scopeNote := "第33条为部门权限规范：以国务院核工业、生态环境、公安、卫生健康、疾病预防控制等主管部门与按照职责分工两项合取作失败关闭门控，触发加强对核技术应用活动的管理和监督；「等」为含开放列举、职责分工相对性按本条限定，均不臆断穷尽或外推为专属职权。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国务院核工业、生态环境、公安、卫生健康、疾病预防控制等主管部门", "按照职责分工加强对核技术应用活动的管理和监督"] },
   fun fiveStateCouncilDepartments accordingToRespectiveDivisionOfDuties strengthenManagementAndSupervisionOfNuclearTechApplication => if (fiveStateCouncilDepartments).and (accordingToRespectiveDivisionOfDuties) = .established then strengthenManagementAndSupervisionOfNuclearTechApplication else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的核反应种类、环节、方式、方面、政策措施、管理制度与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 国务院核工业主管部门会同有关部门制定核技术应用产业发展指导意见 -/
@[legal_model] def art34GuidanceAuthority : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_025", "2026-01-15"⟩ (.ordinary 34) "1"
       "国务院核工业主管部门会同有关部门制定核技术应用产业发展指导意见。"
     methods := [.literal, .systematic]
     conclusion := "国务院核工业主管部门会同有关部门制定核技术应用产业发展指导意见"
     scopeNote := "第34条第1款为权限规范：以国务院核工业主管部门与会同有关部门两项合取作失败关闭门控，触发制定核技术应用产业发展指导意见；会同主体为法定必要条、未获确证时返回未定、不越级，不臆造指导意见内容、效力层级或发布程序。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国务院核工业主管部门会同有关部门", "制定核技术应用产业发展指导意见"] },
   fun stateCouncilNuclearIndustryDepartment jointlyWithRelevantDepartments formulateGuidanceForNuclearTechIndustry => if (stateCouncilNuclearIndustryDepartment).and (jointlyWithRelevantDepartments) = .established then formulateGuidanceForNuclearTechIndustry else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的核反应种类、环节、方式、方面、政策措施、管理制度与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 县级以上地方人民政府及其有关部门应当采取措施，鼓励核技术应用领域先进技术研发、知识产权保护、成果转化示范应用，引导核技术应用生产经营单位有序、公平参与市场竞争 -/
@[legal_model] def art34LocalMeasuresDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_025", "2026-01-15"⟩ (.ordinary 34) "2"
       "县级以上地方人民政府及其有关部门应当采取措施，鼓励核技术应用领域先进技术研发、知识产权保护、成果转化示范应用，引导核技术应用生产经营单位有序、公平参与市场竞争。"
     methods := [.literal, .systematic]
     conclusion := "县级以上地方人民政府及其有关部门应当采取措施，鼓励核技术应用领域先进技术研发、知识产权保护、成果转化示范应用，引导核技术应用生产经营单位有序、公平参与市场竞争"
     scopeNote := "第34条第2款为羁束义务：以县级以上地方人民政府及其有关部门与应当采取措施两项合取作失败关闭门控，触发鼓励先进技术研发、知识产权保护、成果转化示范应用与引导生产经营单位有序公平参与市场竞争的并列合取、由 negated 主导；不臆造措施种类、资质要求或责任后果。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["县级以上地方人民政府及其有关部门应当采取措施", "鼓励核技术应用领域先进技术研发、知识产权保护、成果转化示范应用", "引导核技术应用生产经营单位有序、公平参与市场竞争"] },
   fun localGovernmentsAndDepartments takeMeasures encourageRAndDIpProtectionDemonstrationAndFairCompetition => if (localGovernmentsAndDepartments).and (takeMeasures) = .established then encourageRAndDIpProtectionDemonstrationAndFairCompetition else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的核反应种类、环节、方式、方面、政策措施、管理制度与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 国家对放射源、射线装置实行分类管理，具体分类办法由国务院有关部门制定 -/
@[legal_model] def art35SourceClassificationProcedure : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_025", "2026-01-15"⟩ (.ordinary 35) "1"
       "国家对放射源、射线装置实行分类管理，具体分类办法由国务院有关部门制定。"
     methods := [.literal, .systematic]
     conclusion := "国家对放射源、射线装置实行分类管理，具体分类办法由国务院有关部门制定"
     scopeNote := "第35条为程序规范：以国家为门控，触发对放射源、射线装置实行分类管理与具体分类办法由国务院有关部门制定两项并列合取、由 negated 主导；办法制定为转致由外部事实核定，不臆造分类等级、类别名称或办法内容，不把分类管理编码为行政许可。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国家对放射源、射线装置实行分类管理", "具体分类办法由国务院有关部门制定"] },
   fun state classifiedManagementOfRadiationSourcesAndRayDevices classificationMeasuresFormulatedByStateCouncilDepartments => if state = .established then (classifiedManagementOfRadiationSourcesAndRayDevices).and (classificationMeasuresFormulatedByStateCouncilDepartments) else .undetermined⟩

theorem art2_atomic_energy_definition_states :
    art2AtomicEnergyDefinition.expected .established .established .established = .established ∧
    art2AtomicEnergyDefinition.expected .established .established .negated = .negated ∧
    art2AtomicEnergyDefinition.expected .established .established .undetermined = .undetermined := by decide

theorem art2_atomic_energy_definition_established_iff (nuclearReactionEnergyRelease : FactStatus) (fissionFusionDecayOpenEnumeration : FactStatus) (atomicEnergyTermScope : FactStatus) :
    art2AtomicEnergyDefinition.expected nuclearReactionEnergyRelease fissionFusionDecayOpenEnumeration atomicEnergyTermScope = .established ↔ ((nuclearReactionEnergyRelease = .established ∧ fissionFusionDecayOpenEnumeration = .established) ∧ atomicEnergyTermScope = .established) := by
  cases nuclearReactionEnergyRelease <;> cases fissionFusionDecayOpenEnumeration <;> cases atomicEnergyTermScope <;> decide

theorem art2_atomic_energy_definition_negated_iff (nuclearReactionEnergyRelease : FactStatus) (fissionFusionDecayOpenEnumeration : FactStatus) (atomicEnergyTermScope : FactStatus) :
    art2AtomicEnergyDefinition.expected nuclearReactionEnergyRelease fissionFusionDecayOpenEnumeration atomicEnergyTermScope = .negated ↔ ((nuclearReactionEnergyRelease = .established ∧ fissionFusionDecayOpenEnumeration = .established) ∧ atomicEnergyTermScope = .negated) := by
  cases nuclearReactionEnergyRelease <;> cases fissionFusionDecayOpenEnumeration <;> cases atomicEnergyTermScope <;> decide

theorem art2_atomic_energy_definition_gate_undetermined_witness :
    art2AtomicEnergyDefinition.expected .established .undetermined .established = .undetermined ∧
    art2AtomicEnergyDefinition.expected .undetermined .established .established = .undetermined ∧
    art2AtomicEnergyDefinition.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art2_atomic_energy_definition_provision_article : art2AtomicEnergyDefinition.provision.article = .ordinary 2 := by decide

theorem art5_three_departments_authority_states :
    art5ThreeDepartmentsAuthority.expected .established .established .established = .established ∧
    art5ThreeDepartmentsAuthority.expected .established .established .negated = .negated ∧
    art5ThreeDepartmentsAuthority.expected .established .established .undetermined = .undetermined := by decide

theorem art5_three_departments_authority_established_iff (threeStateCouncilDepartments : FactStatus) (accordingToRespectiveDivisionOfDuties : FactStatus) (managementAndSupervisionAuthority : FactStatus) :
    art5ThreeDepartmentsAuthority.expected threeStateCouncilDepartments accordingToRespectiveDivisionOfDuties managementAndSupervisionAuthority = .established ↔ ((threeStateCouncilDepartments = .established ∧ accordingToRespectiveDivisionOfDuties = .established) ∧ managementAndSupervisionAuthority = .established) := by
  cases threeStateCouncilDepartments <;> cases accordingToRespectiveDivisionOfDuties <;> cases managementAndSupervisionAuthority <;> decide

theorem art5_three_departments_authority_negated_iff (threeStateCouncilDepartments : FactStatus) (accordingToRespectiveDivisionOfDuties : FactStatus) (managementAndSupervisionAuthority : FactStatus) :
    art5ThreeDepartmentsAuthority.expected threeStateCouncilDepartments accordingToRespectiveDivisionOfDuties managementAndSupervisionAuthority = .negated ↔ ((threeStateCouncilDepartments = .established ∧ accordingToRespectiveDivisionOfDuties = .established) ∧ managementAndSupervisionAuthority = .negated) := by
  cases threeStateCouncilDepartments <;> cases accordingToRespectiveDivisionOfDuties <;> cases managementAndSupervisionAuthority <;> decide

theorem art5_three_departments_authority_gate_undetermined_witness :
    art5ThreeDepartmentsAuthority.expected .established .undetermined .established = .undetermined ∧
    art5ThreeDepartmentsAuthority.expected .undetermined .established .established = .undetermined ∧
    art5ThreeDepartmentsAuthority.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art5_three_departments_authority_provision_article : art5ThreeDepartmentsAuthority.provision.article = .ordinary 5 := by decide

theorem art5_other_departments_authority_states :
    art5OtherDepartmentsAuthority.expected .established .established .established = .established ∧
    art5OtherDepartmentsAuthority.expected .established .established .negated = .negated ∧
    art5OtherDepartmentsAuthority.expected .established .established .undetermined = .undetermined := by decide

theorem art5_other_departments_authority_established_iff (otherStateCouncilDepartments : FactStatus) (withinRespectiveScopeOfDuties : FactStatus) (relatedManagementAndSupervision : FactStatus) :
    art5OtherDepartmentsAuthority.expected otherStateCouncilDepartments withinRespectiveScopeOfDuties relatedManagementAndSupervision = .established ↔ ((otherStateCouncilDepartments = .established ∧ withinRespectiveScopeOfDuties = .established) ∧ relatedManagementAndSupervision = .established) := by
  cases otherStateCouncilDepartments <;> cases withinRespectiveScopeOfDuties <;> cases relatedManagementAndSupervision <;> decide

theorem art5_other_departments_authority_negated_iff (otherStateCouncilDepartments : FactStatus) (withinRespectiveScopeOfDuties : FactStatus) (relatedManagementAndSupervision : FactStatus) :
    art5OtherDepartmentsAuthority.expected otherStateCouncilDepartments withinRespectiveScopeOfDuties relatedManagementAndSupervision = .negated ↔ ((otherStateCouncilDepartments = .established ∧ withinRespectiveScopeOfDuties = .established) ∧ relatedManagementAndSupervision = .negated) := by
  cases otherStateCouncilDepartments <;> cases withinRespectiveScopeOfDuties <;> cases relatedManagementAndSupervision <;> decide

theorem art5_other_departments_authority_gate_undetermined_witness :
    art5OtherDepartmentsAuthority.expected .undetermined .established .established = .undetermined ∧
    art5OtherDepartmentsAuthority.expected .established .undetermined .established = .undetermined ∧
    art5OtherDepartmentsAuthority.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art5_other_departments_authority_provision_article : art5OtherDepartmentsAuthority.provision.article = .ordinary 5 := by decide

theorem art5_local_government_duty_states :
    art5LocalGovernmentDuty.expected .established .established .established = .established ∧
    art5LocalGovernmentDuty.expected .established .established .negated = .negated ∧
    art5LocalGovernmentDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art5_local_government_duty_established_iff (localGovernmentsAndDepartments : FactStatus) (supportWithinAdministrativeRegion : FactStatus) (dutiesAccordingToLawsAndRegulations : FactStatus) :
    art5LocalGovernmentDuty.expected localGovernmentsAndDepartments supportWithinAdministrativeRegion dutiesAccordingToLawsAndRegulations = .established ↔ ((localGovernmentsAndDepartments = .established ∧ supportWithinAdministrativeRegion = .established) ∧ dutiesAccordingToLawsAndRegulations = .established) := by
  cases localGovernmentsAndDepartments <;> cases supportWithinAdministrativeRegion <;> cases dutiesAccordingToLawsAndRegulations <;> decide

theorem art5_local_government_duty_negated_iff (localGovernmentsAndDepartments : FactStatus) (supportWithinAdministrativeRegion : FactStatus) (dutiesAccordingToLawsAndRegulations : FactStatus) :
    art5LocalGovernmentDuty.expected localGovernmentsAndDepartments supportWithinAdministrativeRegion dutiesAccordingToLawsAndRegulations = .negated ↔ ((localGovernmentsAndDepartments = .established ∧ supportWithinAdministrativeRegion = .established) ∧ dutiesAccordingToLawsAndRegulations = .negated) := by
  cases localGovernmentsAndDepartments <;> cases supportWithinAdministrativeRegion <;> cases dutiesAccordingToLawsAndRegulations <;> decide

theorem art5_local_government_duty_gate_undetermined_witness :
    art5LocalGovernmentDuty.expected .undetermined .established .established = .undetermined ∧
    art5LocalGovernmentDuty.expected .established .undetermined .established = .undetermined ∧
    art5LocalGovernmentDuty.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art5_local_government_duty_provision_article : art5LocalGovernmentDuty.provision.article = .ordinary 5 := by decide

theorem art7_information_disclosure_duty_states :
    art7InformationDisclosureDuty.expected .established .established .established = .established ∧
    art7InformationDisclosureDuty.expected .established .established .negated = .negated ∧
    art7InformationDisclosureDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art7_information_disclosure_duty_established_iff (relevantAdministrativeOrgansAndEnterprises : FactStatus) (accordingToLaw : FactStatus) (informationDisclosureInSafetyAndEia : FactStatus) :
    art7InformationDisclosureDuty.expected relevantAdministrativeOrgansAndEnterprises accordingToLaw informationDisclosureInSafetyAndEia = .established ↔ ((relevantAdministrativeOrgansAndEnterprises = .established ∧ accordingToLaw = .established) ∧ informationDisclosureInSafetyAndEia = .established) := by
  cases relevantAdministrativeOrgansAndEnterprises <;> cases accordingToLaw <;> cases informationDisclosureInSafetyAndEia <;> decide

theorem art7_information_disclosure_duty_negated_iff (relevantAdministrativeOrgansAndEnterprises : FactStatus) (accordingToLaw : FactStatus) (informationDisclosureInSafetyAndEia : FactStatus) :
    art7InformationDisclosureDuty.expected relevantAdministrativeOrgansAndEnterprises accordingToLaw informationDisclosureInSafetyAndEia = .negated ↔ ((relevantAdministrativeOrgansAndEnterprises = .established ∧ accordingToLaw = .established) ∧ informationDisclosureInSafetyAndEia = .negated) := by
  cases relevantAdministrativeOrgansAndEnterprises <;> cases accordingToLaw <;> cases informationDisclosureInSafetyAndEia <;> decide

theorem art7_information_disclosure_duty_gate_undetermined_witness :
    art7InformationDisclosureDuty.expected .established .undetermined .established = .undetermined ∧
    art7InformationDisclosureDuty.expected .undetermined .established .established = .undetermined ∧
    art7InformationDisclosureDuty.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art7_information_disclosure_duty_provision_article : art7InformationDisclosureDuty.provision.article = .ordinary 7 := by decide

theorem art7_public_participation_duty_states :
    art7PublicParticipationDuty.expected .established .established .established = .established ∧
    art7PublicParticipationDuty.expected .established .established .negated = .negated ∧
    art7PublicParticipationDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art7_public_participation_duty_established_iff (majorMattersAffectingPublicInterest : FactStatus) (communicationAndSolicitOpinions : FactStatus) (feedbackInAppropriateForm : FactStatus) :
    art7PublicParticipationDuty.expected majorMattersAffectingPublicInterest communicationAndSolicitOpinions feedbackInAppropriateForm = .established ↔ (majorMattersAffectingPublicInterest = .established ∧ (communicationAndSolicitOpinions = .established ∧ feedbackInAppropriateForm = .established)) := by
  cases majorMattersAffectingPublicInterest <;> cases communicationAndSolicitOpinions <;> cases feedbackInAppropriateForm <;> decide

theorem art7_public_participation_duty_negated_iff (majorMattersAffectingPublicInterest : FactStatus) (communicationAndSolicitOpinions : FactStatus) (feedbackInAppropriateForm : FactStatus) :
    art7PublicParticipationDuty.expected majorMattersAffectingPublicInterest communicationAndSolicitOpinions feedbackInAppropriateForm = .negated ↔ (majorMattersAffectingPublicInterest = .established ∧ (communicationAndSolicitOpinions = .negated ∨ feedbackInAppropriateForm = .negated)) := by
  cases majorMattersAffectingPublicInterest <;> cases communicationAndSolicitOpinions <;> cases feedbackInAppropriateForm <;> decide

theorem art7_public_participation_duty_gate_undetermined_witness :
    art7PublicParticipationDuty.expected .undetermined .established .established = .undetermined := by decide

theorem art7_public_participation_duty_provision_article : art7PublicParticipationDuty.provision.article = .ordinary 7 := by decide

theorem art7_secrecy_exemption_states :
    art7SecrecyExemption.expected .established .established = .established ∧
    art7SecrecyExemption.expected .established .negated = .negated ∧
    art7SecrecyExemption.expected .established .undetermined = .undetermined := by decide

theorem art7_secrecy_exemption_established_iff (stateSecretsTradeSecretsPersonalInformation : FactStatus) (accordingToRelevantStateProvisions : FactStatus) :
    art7SecrecyExemption.expected stateSecretsTradeSecretsPersonalInformation accordingToRelevantStateProvisions = .established ↔ (stateSecretsTradeSecretsPersonalInformation = .established ∧ accordingToRelevantStateProvisions = .established) := by
  cases stateSecretsTradeSecretsPersonalInformation <;> cases accordingToRelevantStateProvisions <;> decide

theorem art7_secrecy_exemption_negated_iff (stateSecretsTradeSecretsPersonalInformation : FactStatus) (accordingToRelevantStateProvisions : FactStatus) :
    art7SecrecyExemption.expected stateSecretsTradeSecretsPersonalInformation accordingToRelevantStateProvisions = .negated ↔ (stateSecretsTradeSecretsPersonalInformation = .established ∧ accordingToRelevantStateProvisions = .negated) := by
  cases stateSecretsTradeSecretsPersonalInformation <;> cases accordingToRelevantStateProvisions <;> decide

theorem art7_secrecy_exemption_gate_undetermined_witness :
    art7SecrecyExemption.expected .undetermined .established = .undetermined := by decide

theorem art7_secrecy_exemption_provision_article : art7SecrecyExemption.provision.article = .ordinary 7 := by decide

theorem art7_disclosure_and_participation_two_components_states :
    (art7DisclosureAndParticipationTwoComponents.expected .established .established .established).1 = .established ∧ (art7DisclosureAndParticipationTwoComponents.expected .established .established .established).2 = .established ∧
    (art7DisclosureAndParticipationTwoComponents.expected .established .negated .established).1 = .negated ∧ (art7DisclosureAndParticipationTwoComponents.expected .established .negated .established).2 = .established ∧
    (art7DisclosureAndParticipationTwoComponents.expected .established .undetermined .established).1 = .undetermined ∧ (art7DisclosureAndParticipationTwoComponents.expected .established .undetermined .established).2 = .established ∧
    (art7DisclosureAndParticipationTwoComponents.expected .established .established .undetermined).1 = .established ∧ (art7DisclosureAndParticipationTwoComponents.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art7_disclosure_and_participation_two_components_components_distinct :
    (art7DisclosureAndParticipationTwoComponents.expected .established .established .negated).1 = .established ∧ (art7DisclosureAndParticipationTwoComponents.expected .established .established .negated).2 = .negated := by decide

theorem art7_disclosure_and_participation_two_components_gate_undetermined_witness :
    (art7DisclosureAndParticipationTwoComponents.expected .undetermined .established .established).1 = .undetermined ∧ (art7DisclosureAndParticipationTwoComponents.expected .undetermined .established .established).2 = .undetermined := by decide

theorem art7_disclosure_and_participation_two_components_provision_article : art7DisclosureAndParticipationTwoComponents.provision.article = .ordinary 7 := by decide

theorem art9_treaty_obligations_duty_states :
    art9TreatyObligationsDuty.expected .established .established .established = .established ∧
    art9TreatyObligationsDuty.expected .established .established .negated = .negated ∧
    art9TreatyObligationsDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art9_treaty_obligations_duty_established_iff (treatiesConcludedOrAccededTo : FactStatus) (fulfillObligationsAndOpposeProliferation : FactStatus) (preventNuclearTerrorismAndIntlSecuritySystem : FactStatus) :
    art9TreatyObligationsDuty.expected treatiesConcludedOrAccededTo fulfillObligationsAndOpposeProliferation preventNuclearTerrorismAndIntlSecuritySystem = .established ↔ (treatiesConcludedOrAccededTo = .established ∧ (fulfillObligationsAndOpposeProliferation = .established ∧ preventNuclearTerrorismAndIntlSecuritySystem = .established)) := by
  cases treatiesConcludedOrAccededTo <;> cases fulfillObligationsAndOpposeProliferation <;> cases preventNuclearTerrorismAndIntlSecuritySystem <;> decide

theorem art9_treaty_obligations_duty_negated_iff (treatiesConcludedOrAccededTo : FactStatus) (fulfillObligationsAndOpposeProliferation : FactStatus) (preventNuclearTerrorismAndIntlSecuritySystem : FactStatus) :
    art9TreatyObligationsDuty.expected treatiesConcludedOrAccededTo fulfillObligationsAndOpposeProliferation preventNuclearTerrorismAndIntlSecuritySystem = .negated ↔ (treatiesConcludedOrAccededTo = .established ∧ (fulfillObligationsAndOpposeProliferation = .negated ∨ preventNuclearTerrorismAndIntlSecuritySystem = .negated)) := by
  cases treatiesConcludedOrAccededTo <;> cases fulfillObligationsAndOpposeProliferation <;> cases preventNuclearTerrorismAndIntlSecuritySystem <;> decide

theorem art9_treaty_obligations_duty_gate_undetermined_witness :
    art9TreatyObligationsDuty.expected .undetermined .established .established = .undetermined := by decide

theorem art9_treaty_obligations_duty_provision_article : art9TreatyObligationsDuty.provision.article = .ordinary 9 := by decide

theorem art11_commendation_reward_states :
    art11CommendationReward.expected .established .established .established = .established ∧
    art11CommendationReward.expected .established .established .negated = .negated ∧
    art11CommendationReward.expected .established .established .undetermined = .undetermined := by decide

theorem art11_commendation_reward_established_iff (unitsAndIndividualsWithOutstandingContributions : FactStatus) (accordingToRelevantStateProvisions : FactStatus) (commendationAndReward : FactStatus) :
    art11CommendationReward.expected unitsAndIndividualsWithOutstandingContributions accordingToRelevantStateProvisions commendationAndReward = .established ↔ ((unitsAndIndividualsWithOutstandingContributions = .established ∧ accordingToRelevantStateProvisions = .established) ∧ commendationAndReward = .established) := by
  cases unitsAndIndividualsWithOutstandingContributions <;> cases accordingToRelevantStateProvisions <;> cases commendationAndReward <;> decide

theorem art11_commendation_reward_negated_iff (unitsAndIndividualsWithOutstandingContributions : FactStatus) (accordingToRelevantStateProvisions : FactStatus) (commendationAndReward : FactStatus) :
    art11CommendationReward.expected unitsAndIndividualsWithOutstandingContributions accordingToRelevantStateProvisions commendationAndReward = .negated ↔ ((unitsAndIndividualsWithOutstandingContributions = .established ∧ accordingToRelevantStateProvisions = .established) ∧ commendationAndReward = .negated) := by
  cases unitsAndIndividualsWithOutstandingContributions <;> cases accordingToRelevantStateProvisions <;> cases commendationAndReward <;> decide

theorem art11_commendation_reward_gate_undetermined_witness :
    art11CommendationReward.expected .established .undetermined .established = .undetermined ∧
    art11CommendationReward.expected .undetermined .established .established = .undetermined ∧
    art11CommendationReward.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art11_commendation_reward_provision_article : art11CommendationReward.provision.article = .ordinary 11 := by decide

theorem art12_professional_ethics_duty_states :
    art12ProfessionalEthicsDuty.expected .established .established .established = .established ∧
    art12ProfessionalEthicsDuty.expected .established .established .negated = .negated ∧
    art12ProfessionalEthicsDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art12_professional_ethics_duty_established_iff (professionalsInAtomicEnergyField : FactStatus) (moralityAndIntegrityFirst : FactStatus) (academicEthicsAndProfessionalConduct : FactStatus) :
    art12ProfessionalEthicsDuty.expected professionalsInAtomicEnergyField moralityAndIntegrityFirst academicEthicsAndProfessionalConduct = .established ↔ ((professionalsInAtomicEnergyField = .established ∧ moralityAndIntegrityFirst = .established) ∧ academicEthicsAndProfessionalConduct = .established) := by
  cases professionalsInAtomicEnergyField <;> cases moralityAndIntegrityFirst <;> cases academicEthicsAndProfessionalConduct <;> decide

theorem art12_professional_ethics_duty_negated_iff (professionalsInAtomicEnergyField : FactStatus) (moralityAndIntegrityFirst : FactStatus) (academicEthicsAndProfessionalConduct : FactStatus) :
    art12ProfessionalEthicsDuty.expected professionalsInAtomicEnergyField moralityAndIntegrityFirst academicEthicsAndProfessionalConduct = .negated ↔ ((professionalsInAtomicEnergyField = .established ∧ moralityAndIntegrityFirst = .established) ∧ academicEthicsAndProfessionalConduct = .negated) := by
  cases professionalsInAtomicEnergyField <;> cases moralityAndIntegrityFirst <;> cases academicEthicsAndProfessionalConduct <;> decide

theorem art12_professional_ethics_duty_gate_undetermined_witness :
    art12ProfessionalEthicsDuty.expected .established .undetermined .established = .undetermined ∧
    art12ProfessionalEthicsDuty.expected .undetermined .established .established = .undetermined ∧
    art12ProfessionalEthicsDuty.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art12_professional_ethics_duty_provision_article : art12ProfessionalEthicsDuty.provision.article = .ordinary 12 := by decide

theorem art15_special_plan_coordination_duty_states :
    art15SpecialPlanCoordinationDuty.expected .established .established .established = .established ∧
    art15SpecialPlanCoordinationDuty.expected .established .established .negated = .negated ∧
    art15SpecialPlanCoordinationDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art15_special_plan_coordination_duty_established_iff (scienceAndTechDevelopmentSpecialPlan : FactStatus) (coordinateBasicFrontierAppliedResearch : FactStatus) (safetyEconomySustainability : FactStatus) :
    art15SpecialPlanCoordinationDuty.expected scienceAndTechDevelopmentSpecialPlan coordinateBasicFrontierAppliedResearch safetyEconomySustainability = .established ↔ (scienceAndTechDevelopmentSpecialPlan = .established ∧ (coordinateBasicFrontierAppliedResearch = .established ∧ safetyEconomySustainability = .established)) := by
  cases scienceAndTechDevelopmentSpecialPlan <;> cases coordinateBasicFrontierAppliedResearch <;> cases safetyEconomySustainability <;> decide

theorem art15_special_plan_coordination_duty_negated_iff (scienceAndTechDevelopmentSpecialPlan : FactStatus) (coordinateBasicFrontierAppliedResearch : FactStatus) (safetyEconomySustainability : FactStatus) :
    art15SpecialPlanCoordinationDuty.expected scienceAndTechDevelopmentSpecialPlan coordinateBasicFrontierAppliedResearch safetyEconomySustainability = .negated ↔ (scienceAndTechDevelopmentSpecialPlan = .established ∧ (coordinateBasicFrontierAppliedResearch = .negated ∨ safetyEconomySustainability = .negated)) := by
  cases scienceAndTechDevelopmentSpecialPlan <;> cases coordinateBasicFrontierAppliedResearch <;> cases safetyEconomySustainability <;> decide

theorem art15_special_plan_coordination_duty_gate_undetermined_witness :
    art15SpecialPlanCoordinationDuty.expected .undetermined .established .established = .undetermined := by decide

theorem art15_special_plan_coordination_duty_provision_article : art15SpecialPlanCoordinationDuty.provision.article = .ordinary 15 := by decide

theorem art19_fuel_cycle_definition_states :
    art19FuelCycleDefinition.expected .established .established .established = .established ∧
    art19FuelCycleDefinition.expected .established .established .negated = .negated ∧
    art19FuelCycleDefinition.expected .established .established .undetermined = .undetermined := by decide

theorem art19_fuel_cycle_definition_established_iff (nuclearFuelCycleSystem : FactStatus) (listedFuelCycleStages : FactStatus) (openEnumerationOfStages : FactStatus) :
    art19FuelCycleDefinition.expected nuclearFuelCycleSystem listedFuelCycleStages openEnumerationOfStages = .established ↔ ((nuclearFuelCycleSystem = .established ∧ listedFuelCycleStages = .established) ∧ openEnumerationOfStages = .established) := by
  cases nuclearFuelCycleSystem <;> cases listedFuelCycleStages <;> cases openEnumerationOfStages <;> decide

theorem art19_fuel_cycle_definition_negated_iff (nuclearFuelCycleSystem : FactStatus) (listedFuelCycleStages : FactStatus) (openEnumerationOfStages : FactStatus) :
    art19FuelCycleDefinition.expected nuclearFuelCycleSystem listedFuelCycleStages openEnumerationOfStages = .negated ↔ ((nuclearFuelCycleSystem = .established ∧ listedFuelCycleStages = .established) ∧ openEnumerationOfStages = .negated) := by
  cases nuclearFuelCycleSystem <;> cases listedFuelCycleStages <;> cases openEnumerationOfStages <;> decide

theorem art19_fuel_cycle_definition_gate_undetermined_witness :
    art19FuelCycleDefinition.expected .established .undetermined .established = .undetermined ∧
    art19FuelCycleDefinition.expected .undetermined .established .established = .undetermined ∧
    art19FuelCycleDefinition.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art19_fuel_cycle_definition_provision_article : art19FuelCycleDefinition.provision.article = .ordinary 19 := by decide

theorem art20_fuel_cycle_plan_authority_states :
    art20FuelCyclePlanAuthority.expected .established .established .established = .established ∧
    art20FuelCyclePlanAuthority.expected .established .established .negated = .negated ∧
    art20FuelCyclePlanAuthority.expected .established .established .undetermined = .undetermined := by decide

theorem art20_fuel_cycle_plan_authority_established_iff (stateCouncilNuclearIndustryDepartment : FactStatus) (organizeMidAndLongTermSpecialPlan : FactStatus) (coordinateCapacityAndLayout : FactStatus) :
    art20FuelCyclePlanAuthority.expected stateCouncilNuclearIndustryDepartment organizeMidAndLongTermSpecialPlan coordinateCapacityAndLayout = .established ↔ (stateCouncilNuclearIndustryDepartment = .established ∧ (organizeMidAndLongTermSpecialPlan = .established ∧ coordinateCapacityAndLayout = .established)) := by
  cases stateCouncilNuclearIndustryDepartment <;> cases organizeMidAndLongTermSpecialPlan <;> cases coordinateCapacityAndLayout <;> decide

theorem art20_fuel_cycle_plan_authority_negated_iff (stateCouncilNuclearIndustryDepartment : FactStatus) (organizeMidAndLongTermSpecialPlan : FactStatus) (coordinateCapacityAndLayout : FactStatus) :
    art20FuelCyclePlanAuthority.expected stateCouncilNuclearIndustryDepartment organizeMidAndLongTermSpecialPlan coordinateCapacityAndLayout = .negated ↔ (stateCouncilNuclearIndustryDepartment = .established ∧ (organizeMidAndLongTermSpecialPlan = .negated ∨ coordinateCapacityAndLayout = .negated)) := by
  cases stateCouncilNuclearIndustryDepartment <;> cases organizeMidAndLongTermSpecialPlan <;> cases coordinateCapacityAndLayout <;> decide

theorem art20_fuel_cycle_plan_authority_gate_undetermined_witness :
    art20FuelCyclePlanAuthority.expected .undetermined .established .established = .undetermined := by decide

theorem art20_fuel_cycle_plan_authority_provision_article : art20FuelCyclePlanAuthority.provision.article = .ordinary 20 := by decide

theorem art26_capital_market_permission_states :
    art26CapitalMarketPermission.expected .established .established .established = .established ∧
    art26CapitalMarketPermission.expected .established .established .negated = .negated ∧
    art26CapitalMarketPermission.expected .established .established .undetermined = .undetermined := by decide

theorem art26_capital_market_permission_established_iff (ensuringNationalSecurityPremise : FactStatus) (nuclearFuelCycleEnterprises : FactStatus) (effectiveUseOfCapitalMarketsAndDiversifiedInvestment : FactStatus) :
    art26CapitalMarketPermission.expected ensuringNationalSecurityPremise nuclearFuelCycleEnterprises effectiveUseOfCapitalMarketsAndDiversifiedInvestment = .established ↔ ((ensuringNationalSecurityPremise = .established ∧ nuclearFuelCycleEnterprises = .established) ∧ effectiveUseOfCapitalMarketsAndDiversifiedInvestment = .established) := by
  cases ensuringNationalSecurityPremise <;> cases nuclearFuelCycleEnterprises <;> cases effectiveUseOfCapitalMarketsAndDiversifiedInvestment <;> decide

theorem art26_capital_market_permission_negated_iff (ensuringNationalSecurityPremise : FactStatus) (nuclearFuelCycleEnterprises : FactStatus) (effectiveUseOfCapitalMarketsAndDiversifiedInvestment : FactStatus) :
    art26CapitalMarketPermission.expected ensuringNationalSecurityPremise nuclearFuelCycleEnterprises effectiveUseOfCapitalMarketsAndDiversifiedInvestment = .negated ↔ ((ensuringNationalSecurityPremise = .established ∧ nuclearFuelCycleEnterprises = .established) ∧ effectiveUseOfCapitalMarketsAndDiversifiedInvestment = .negated) := by
  cases ensuringNationalSecurityPremise <;> cases nuclearFuelCycleEnterprises <;> cases effectiveUseOfCapitalMarketsAndDiversifiedInvestment <;> decide

theorem art26_capital_market_permission_gate_undetermined_witness :
    art26CapitalMarketPermission.expected .undetermined .established .established = .undetermined ∧
    art26CapitalMarketPermission.expected .established .undetermined .established = .undetermined ∧
    art26CapitalMarketPermission.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art26_capital_market_permission_provision_article : art26CapitalMarketPermission.provision.article = .ordinary 26 := by decide

theorem art28_nuclear_power_management_authority_states :
    art28NuclearPowerManagementAuthority.expected .established .established .established = .established ∧
    art28NuclearPowerManagementAuthority.expected .established .established .negated = .negated ∧
    art28NuclearPowerManagementAuthority.expected .established .established .undetermined = .undetermined := by decide

theorem art28_nuclear_power_management_authority_established_iff (stateCouncilEnergyDepartment : FactStatus) (nuclearPowerManagement : FactStatus) (organizeNationalNuclearPowerDevelopmentPlan : FactStatus) :
    art28NuclearPowerManagementAuthority.expected stateCouncilEnergyDepartment nuclearPowerManagement organizeNationalNuclearPowerDevelopmentPlan = .established ↔ (stateCouncilEnergyDepartment = .established ∧ (nuclearPowerManagement = .established ∧ organizeNationalNuclearPowerDevelopmentPlan = .established)) := by
  cases stateCouncilEnergyDepartment <;> cases nuclearPowerManagement <;> cases organizeNationalNuclearPowerDevelopmentPlan <;> decide

theorem art28_nuclear_power_management_authority_negated_iff (stateCouncilEnergyDepartment : FactStatus) (nuclearPowerManagement : FactStatus) (organizeNationalNuclearPowerDevelopmentPlan : FactStatus) :
    art28NuclearPowerManagementAuthority.expected stateCouncilEnergyDepartment nuclearPowerManagement organizeNationalNuclearPowerDevelopmentPlan = .negated ↔ (stateCouncilEnergyDepartment = .established ∧ (nuclearPowerManagement = .negated ∨ organizeNationalNuclearPowerDevelopmentPlan = .negated)) := by
  cases stateCouncilEnergyDepartment <;> cases nuclearPowerManagement <;> cases organizeNationalNuclearPowerDevelopmentPlan <;> decide

theorem art28_nuclear_power_management_authority_gate_undetermined_witness :
    art28NuclearPowerManagementAuthority.expected .undetermined .established .established = .undetermined := by decide

theorem art28_nuclear_power_management_authority_provision_article : art28NuclearPowerManagementAuthority.provision.article = .ordinary 28 := by decide

theorem art28_plan_approval_procedure_states :
    art28PlanApprovalProcedure.expected .established .established .established = .established ∧
    art28PlanApprovalProcedure.expected .established .established .negated = .negated ∧
    art28PlanApprovalProcedure.expected .established .established .undetermined = .undetermined := by decide

theorem art28_plan_approval_procedure_established_iff (nuclearPowerDevelopmentPlan : FactStatus) (accordingToPrescribedProcedures : FactStatus) (submitToStateCouncilForApproval : FactStatus) :
    art28PlanApprovalProcedure.expected nuclearPowerDevelopmentPlan accordingToPrescribedProcedures submitToStateCouncilForApproval = .established ↔ ((nuclearPowerDevelopmentPlan = .established ∧ accordingToPrescribedProcedures = .established) ∧ submitToStateCouncilForApproval = .established) := by
  cases nuclearPowerDevelopmentPlan <;> cases accordingToPrescribedProcedures <;> cases submitToStateCouncilForApproval <;> decide

theorem art28_plan_approval_procedure_negated_iff (nuclearPowerDevelopmentPlan : FactStatus) (accordingToPrescribedProcedures : FactStatus) (submitToStateCouncilForApproval : FactStatus) :
    art28PlanApprovalProcedure.expected nuclearPowerDevelopmentPlan accordingToPrescribedProcedures submitToStateCouncilForApproval = .negated ↔ ((nuclearPowerDevelopmentPlan = .established ∧ accordingToPrescribedProcedures = .established) ∧ submitToStateCouncilForApproval = .negated) := by
  cases nuclearPowerDevelopmentPlan <;> cases accordingToPrescribedProcedures <;> cases submitToStateCouncilForApproval <;> decide

theorem art28_plan_approval_procedure_gate_undetermined_witness :
    art28PlanApprovalProcedure.expected .established .undetermined .established = .undetermined ∧
    art28PlanApprovalProcedure.expected .undetermined .established .established = .undetermined ∧
    art28PlanApprovalProcedure.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art28_plan_approval_procedure_provision_article : art28PlanApprovalProcedure.provision.article = .ordinary 28 := by decide

theorem art28_plant_project_approval_states :
    art28PlantProjectApproval.expected .established .established = .established ∧
    art28PlantProjectApproval.expected .established .negated = .negated ∧
    art28PlantProjectApproval.expected .established .undetermined = .undetermined := by decide

theorem art28_plant_project_approval_established_iff (nuclearPowerPlantConstructionProject : FactStatus) (approvalByStateCouncil : FactStatus) :
    art28PlantProjectApproval.expected nuclearPowerPlantConstructionProject approvalByStateCouncil = .established ↔ (nuclearPowerPlantConstructionProject = .established ∧ approvalByStateCouncil = .established) := by
  cases nuclearPowerPlantConstructionProject <;> cases approvalByStateCouncil <;> decide

theorem art28_plant_project_approval_negated_iff (nuclearPowerPlantConstructionProject : FactStatus) (approvalByStateCouncil : FactStatus) :
    art28PlantProjectApproval.expected nuclearPowerPlantConstructionProject approvalByStateCouncil = .negated ↔ (nuclearPowerPlantConstructionProject = .established ∧ approvalByStateCouncil = .negated) := by
  cases nuclearPowerPlantConstructionProject <;> cases approvalByStateCouncil <;> decide

theorem art28_plant_project_approval_gate_undetermined_witness :
    art28PlantProjectApproval.expected .undetermined .established = .undetermined := by decide

theorem art28_plant_project_approval_provision_article : art28PlantProjectApproval.provision.article = .ordinary 28 := by decide

theorem art28_nuclear_power_two_components_states :
    (art28NuclearPowerTwoComponents.expected .established .established .established).1 = .established ∧ (art28NuclearPowerTwoComponents.expected .established .established .established).2 = .established ∧
    (art28NuclearPowerTwoComponents.expected .established .negated .established).1 = .negated ∧ (art28NuclearPowerTwoComponents.expected .established .negated .established).2 = .established ∧
    (art28NuclearPowerTwoComponents.expected .established .undetermined .established).1 = .undetermined ∧ (art28NuclearPowerTwoComponents.expected .established .undetermined .established).2 = .established ∧
    (art28NuclearPowerTwoComponents.expected .established .established .undetermined).1 = .established ∧ (art28NuclearPowerTwoComponents.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art28_nuclear_power_two_components_components_distinct :
    (art28NuclearPowerTwoComponents.expected .established .established .negated).1 = .established ∧ (art28NuclearPowerTwoComponents.expected .established .established .negated).2 = .negated := by decide

theorem art28_nuclear_power_two_components_gate_undetermined_witness :
    (art28NuclearPowerTwoComponents.expected .undetermined .established .established).1 = .undetermined ∧ (art28NuclearPowerTwoComponents.expected .undetermined .established .established).2 = .undetermined := by decide

theorem art28_nuclear_power_two_components_provision_article : art28NuclearPowerTwoComponents.provision.article = .ordinary 28 := by decide

theorem art30_reactor_compliance_duty_states :
    art30ReactorComplianceDuty.expected .established .established .established = .established ∧
    art30ReactorComplianceDuty.expected .established .established .negated = .negated ∧
    art30ReactorComplianceDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art30_reactor_compliance_duty_established_iff (reactorSitingDesignConstructionCommissioningOperationManagement : FactStatus) (accordingToRelevantLawsAndRegulations : FactStatus) (complianceDuty : FactStatus) :
    art30ReactorComplianceDuty.expected reactorSitingDesignConstructionCommissioningOperationManagement accordingToRelevantLawsAndRegulations complianceDuty = .established ↔ ((reactorSitingDesignConstructionCommissioningOperationManagement = .established ∧ accordingToRelevantLawsAndRegulations = .established) ∧ complianceDuty = .established) := by
  cases reactorSitingDesignConstructionCommissioningOperationManagement <;> cases accordingToRelevantLawsAndRegulations <;> cases complianceDuty <;> decide

theorem art30_reactor_compliance_duty_negated_iff (reactorSitingDesignConstructionCommissioningOperationManagement : FactStatus) (accordingToRelevantLawsAndRegulations : FactStatus) (complianceDuty : FactStatus) :
    art30ReactorComplianceDuty.expected reactorSitingDesignConstructionCommissioningOperationManagement accordingToRelevantLawsAndRegulations complianceDuty = .negated ↔ ((reactorSitingDesignConstructionCommissioningOperationManagement = .established ∧ accordingToRelevantLawsAndRegulations = .established) ∧ complianceDuty = .negated) := by
  cases reactorSitingDesignConstructionCommissioningOperationManagement <;> cases accordingToRelevantLawsAndRegulations <;> cases complianceDuty <;> decide

theorem art30_reactor_compliance_duty_gate_undetermined_witness :
    art30ReactorComplianceDuty.expected .established .undetermined .established = .undetermined ∧
    art30ReactorComplianceDuty.expected .undetermined .established .established = .undetermined ∧
    art30ReactorComplianceDuty.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art30_reactor_compliance_duty_provision_article : art30ReactorComplianceDuty.provision.article = .ordinary 30 := by decide

theorem art31_decommissioning_cost_duty_states :
    art31DecommissioningCostDuty.expected .established .established .established = .established ∧
    art31DecommissioningCostDuty.expected .established .established .negated = .negated ∧
    art31DecommissioningCostDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art31_decommissioning_cost_duty_established_iff (nuclearFacilityOperatingUnit : FactStatus) (setAsideDecommissioningAndWasteDisposalCosts : FactStatus) (includedInEstimateCostAndDedicatedUse : FactStatus) :
    art31DecommissioningCostDuty.expected nuclearFacilityOperatingUnit setAsideDecommissioningAndWasteDisposalCosts includedInEstimateCostAndDedicatedUse = .established ↔ ((nuclearFacilityOperatingUnit = .established ∧ setAsideDecommissioningAndWasteDisposalCosts = .established) ∧ includedInEstimateCostAndDedicatedUse = .established) := by
  cases nuclearFacilityOperatingUnit <;> cases setAsideDecommissioningAndWasteDisposalCosts <;> cases includedInEstimateCostAndDedicatedUse <;> decide

theorem art31_decommissioning_cost_duty_negated_iff (nuclearFacilityOperatingUnit : FactStatus) (setAsideDecommissioningAndWasteDisposalCosts : FactStatus) (includedInEstimateCostAndDedicatedUse : FactStatus) :
    art31DecommissioningCostDuty.expected nuclearFacilityOperatingUnit setAsideDecommissioningAndWasteDisposalCosts includedInEstimateCostAndDedicatedUse = .negated ↔ ((nuclearFacilityOperatingUnit = .established ∧ setAsideDecommissioningAndWasteDisposalCosts = .established) ∧ includedInEstimateCostAndDedicatedUse = .negated) := by
  cases nuclearFacilityOperatingUnit <;> cases setAsideDecommissioningAndWasteDisposalCosts <;> cases includedInEstimateCostAndDedicatedUse <;> decide

theorem art31_decommissioning_cost_duty_gate_undetermined_witness :
    art31DecommissioningCostDuty.expected .undetermined .established .established = .undetermined ∧
    art31DecommissioningCostDuty.expected .established .undetermined .established = .undetermined ∧
    art31DecommissioningCostDuty.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art31_decommissioning_cost_duty_provision_article : art31DecommissioningCostDuty.provision.article = .ordinary 31 := by decide

theorem art31_nonprofit_cost_fiscal_duty_states :
    art31NonprofitCostFiscalDuty.expected .established .established .established = .established ∧
    art31NonprofitCostFiscalDuty.expected .established .established .negated = .negated ∧
    art31NonprofitCostFiscalDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art31_nonprofit_cost_fiscal_duty_established_iff (nonprofitTaskDecommissioningCosts : FactStatus) (fiscalAuthorityAndExpenditureResponsibilityDivision : FactStatus) (borneByCentralAndLocalFinance : FactStatus) :
    art31NonprofitCostFiscalDuty.expected nonprofitTaskDecommissioningCosts fiscalAuthorityAndExpenditureResponsibilityDivision borneByCentralAndLocalFinance = .established ↔ ((nonprofitTaskDecommissioningCosts = .established ∧ fiscalAuthorityAndExpenditureResponsibilityDivision = .established) ∧ borneByCentralAndLocalFinance = .established) := by
  cases nonprofitTaskDecommissioningCosts <;> cases fiscalAuthorityAndExpenditureResponsibilityDivision <;> cases borneByCentralAndLocalFinance <;> decide

theorem art31_nonprofit_cost_fiscal_duty_negated_iff (nonprofitTaskDecommissioningCosts : FactStatus) (fiscalAuthorityAndExpenditureResponsibilityDivision : FactStatus) (borneByCentralAndLocalFinance : FactStatus) :
    art31NonprofitCostFiscalDuty.expected nonprofitTaskDecommissioningCosts fiscalAuthorityAndExpenditureResponsibilityDivision borneByCentralAndLocalFinance = .negated ↔ ((nonprofitTaskDecommissioningCosts = .established ∧ fiscalAuthorityAndExpenditureResponsibilityDivision = .established) ∧ borneByCentralAndLocalFinance = .negated) := by
  cases nonprofitTaskDecommissioningCosts <;> cases fiscalAuthorityAndExpenditureResponsibilityDivision <;> cases borneByCentralAndLocalFinance <;> decide

theorem art31_nonprofit_cost_fiscal_duty_gate_undetermined_witness :
    art31NonprofitCostFiscalDuty.expected .established .undetermined .established = .undetermined ∧
    art31NonprofitCostFiscalDuty.expected .undetermined .established .established = .undetermined ∧
    art31NonprofitCostFiscalDuty.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art31_nonprofit_cost_fiscal_duty_provision_article : art31NonprofitCostFiscalDuty.provision.article = .ordinary 31 := by decide

theorem art33_nuclear_tech_supervision_authority_states :
    art33NuclearTechSupervisionAuthority.expected .established .established .established = .established ∧
    art33NuclearTechSupervisionAuthority.expected .established .established .negated = .negated ∧
    art33NuclearTechSupervisionAuthority.expected .established .established .undetermined = .undetermined := by decide

theorem art33_nuclear_tech_supervision_authority_established_iff (fiveStateCouncilDepartments : FactStatus) (accordingToRespectiveDivisionOfDuties : FactStatus) (strengthenManagementAndSupervisionOfNuclearTechApplication : FactStatus) :
    art33NuclearTechSupervisionAuthority.expected fiveStateCouncilDepartments accordingToRespectiveDivisionOfDuties strengthenManagementAndSupervisionOfNuclearTechApplication = .established ↔ ((fiveStateCouncilDepartments = .established ∧ accordingToRespectiveDivisionOfDuties = .established) ∧ strengthenManagementAndSupervisionOfNuclearTechApplication = .established) := by
  cases fiveStateCouncilDepartments <;> cases accordingToRespectiveDivisionOfDuties <;> cases strengthenManagementAndSupervisionOfNuclearTechApplication <;> decide

theorem art33_nuclear_tech_supervision_authority_negated_iff (fiveStateCouncilDepartments : FactStatus) (accordingToRespectiveDivisionOfDuties : FactStatus) (strengthenManagementAndSupervisionOfNuclearTechApplication : FactStatus) :
    art33NuclearTechSupervisionAuthority.expected fiveStateCouncilDepartments accordingToRespectiveDivisionOfDuties strengthenManagementAndSupervisionOfNuclearTechApplication = .negated ↔ ((fiveStateCouncilDepartments = .established ∧ accordingToRespectiveDivisionOfDuties = .established) ∧ strengthenManagementAndSupervisionOfNuclearTechApplication = .negated) := by
  cases fiveStateCouncilDepartments <;> cases accordingToRespectiveDivisionOfDuties <;> cases strengthenManagementAndSupervisionOfNuclearTechApplication <;> decide

theorem art33_nuclear_tech_supervision_authority_gate_undetermined_witness :
    art33NuclearTechSupervisionAuthority.expected .established .undetermined .established = .undetermined ∧
    art33NuclearTechSupervisionAuthority.expected .undetermined .established .established = .undetermined ∧
    art33NuclearTechSupervisionAuthority.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art33_nuclear_tech_supervision_authority_provision_article : art33NuclearTechSupervisionAuthority.provision.article = .ordinary 33 := by decide

theorem art34_guidance_authority_states :
    art34GuidanceAuthority.expected .established .established .established = .established ∧
    art34GuidanceAuthority.expected .established .established .negated = .negated ∧
    art34GuidanceAuthority.expected .established .established .undetermined = .undetermined := by decide

theorem art34_guidance_authority_established_iff (stateCouncilNuclearIndustryDepartment : FactStatus) (jointlyWithRelevantDepartments : FactStatus) (formulateGuidanceForNuclearTechIndustry : FactStatus) :
    art34GuidanceAuthority.expected stateCouncilNuclearIndustryDepartment jointlyWithRelevantDepartments formulateGuidanceForNuclearTechIndustry = .established ↔ ((stateCouncilNuclearIndustryDepartment = .established ∧ jointlyWithRelevantDepartments = .established) ∧ formulateGuidanceForNuclearTechIndustry = .established) := by
  cases stateCouncilNuclearIndustryDepartment <;> cases jointlyWithRelevantDepartments <;> cases formulateGuidanceForNuclearTechIndustry <;> decide

theorem art34_guidance_authority_negated_iff (stateCouncilNuclearIndustryDepartment : FactStatus) (jointlyWithRelevantDepartments : FactStatus) (formulateGuidanceForNuclearTechIndustry : FactStatus) :
    art34GuidanceAuthority.expected stateCouncilNuclearIndustryDepartment jointlyWithRelevantDepartments formulateGuidanceForNuclearTechIndustry = .negated ↔ ((stateCouncilNuclearIndustryDepartment = .established ∧ jointlyWithRelevantDepartments = .established) ∧ formulateGuidanceForNuclearTechIndustry = .negated) := by
  cases stateCouncilNuclearIndustryDepartment <;> cases jointlyWithRelevantDepartments <;> cases formulateGuidanceForNuclearTechIndustry <;> decide

theorem art34_guidance_authority_gate_undetermined_witness :
    art34GuidanceAuthority.expected .established .undetermined .established = .undetermined ∧
    art34GuidanceAuthority.expected .undetermined .established .established = .undetermined ∧
    art34GuidanceAuthority.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art34_guidance_authority_provision_article : art34GuidanceAuthority.provision.article = .ordinary 34 := by decide

theorem art34_local_measures_duty_states :
    art34LocalMeasuresDuty.expected .established .established .established = .established ∧
    art34LocalMeasuresDuty.expected .established .established .negated = .negated ∧
    art34LocalMeasuresDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art34_local_measures_duty_established_iff (localGovernmentsAndDepartments : FactStatus) (takeMeasures : FactStatus) (encourageRAndDIpProtectionDemonstrationAndFairCompetition : FactStatus) :
    art34LocalMeasuresDuty.expected localGovernmentsAndDepartments takeMeasures encourageRAndDIpProtectionDemonstrationAndFairCompetition = .established ↔ ((localGovernmentsAndDepartments = .established ∧ takeMeasures = .established) ∧ encourageRAndDIpProtectionDemonstrationAndFairCompetition = .established) := by
  cases localGovernmentsAndDepartments <;> cases takeMeasures <;> cases encourageRAndDIpProtectionDemonstrationAndFairCompetition <;> decide

theorem art34_local_measures_duty_negated_iff (localGovernmentsAndDepartments : FactStatus) (takeMeasures : FactStatus) (encourageRAndDIpProtectionDemonstrationAndFairCompetition : FactStatus) :
    art34LocalMeasuresDuty.expected localGovernmentsAndDepartments takeMeasures encourageRAndDIpProtectionDemonstrationAndFairCompetition = .negated ↔ ((localGovernmentsAndDepartments = .established ∧ takeMeasures = .established) ∧ encourageRAndDIpProtectionDemonstrationAndFairCompetition = .negated) := by
  cases localGovernmentsAndDepartments <;> cases takeMeasures <;> cases encourageRAndDIpProtectionDemonstrationAndFairCompetition <;> decide

theorem art34_local_measures_duty_gate_undetermined_witness :
    art34LocalMeasuresDuty.expected .undetermined .established .established = .undetermined ∧
    art34LocalMeasuresDuty.expected .established .undetermined .established = .undetermined ∧
    art34LocalMeasuresDuty.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art34_local_measures_duty_provision_article : art34LocalMeasuresDuty.provision.article = .ordinary 34 := by decide

theorem art35_source_classification_procedure_states :
    art35SourceClassificationProcedure.expected .established .established .established = .established ∧
    art35SourceClassificationProcedure.expected .established .established .negated = .negated ∧
    art35SourceClassificationProcedure.expected .established .established .undetermined = .undetermined := by decide

theorem art35_source_classification_procedure_established_iff (state : FactStatus) (classifiedManagementOfRadiationSourcesAndRayDevices : FactStatus) (classificationMeasuresFormulatedByStateCouncilDepartments : FactStatus) :
    art35SourceClassificationProcedure.expected state classifiedManagementOfRadiationSourcesAndRayDevices classificationMeasuresFormulatedByStateCouncilDepartments = .established ↔ (state = .established ∧ (classifiedManagementOfRadiationSourcesAndRayDevices = .established ∧ classificationMeasuresFormulatedByStateCouncilDepartments = .established)) := by
  cases state <;> cases classifiedManagementOfRadiationSourcesAndRayDevices <;> cases classificationMeasuresFormulatedByStateCouncilDepartments <;> decide

theorem art35_source_classification_procedure_negated_iff (state : FactStatus) (classifiedManagementOfRadiationSourcesAndRayDevices : FactStatus) (classificationMeasuresFormulatedByStateCouncilDepartments : FactStatus) :
    art35SourceClassificationProcedure.expected state classifiedManagementOfRadiationSourcesAndRayDevices classificationMeasuresFormulatedByStateCouncilDepartments = .negated ↔ (state = .established ∧ (classifiedManagementOfRadiationSourcesAndRayDevices = .negated ∨ classificationMeasuresFormulatedByStateCouncilDepartments = .negated)) := by
  cases state <;> cases classifiedManagementOfRadiationSourcesAndRayDevices <;> cases classificationMeasuresFormulatedByStateCouncilDepartments <;> decide

theorem art35_source_classification_procedure_gate_undetermined_witness :
    art35SourceClassificationProcedure.expected .undetermined .established .established = .undetermined := by decide

theorem art35_source_classification_procedure_provision_article : art35SourceClassificationProcedure.provision.article = .ordinary 35 := by decide

end CnLaw.Semantics.Ecology.AtomicEnergy.GeneralPrinciplesAndFuelCycle
