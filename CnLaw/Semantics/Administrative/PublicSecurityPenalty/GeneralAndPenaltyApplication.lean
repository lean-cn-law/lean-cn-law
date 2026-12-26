import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Administrative.CrossReferenceRenumber.RenumberedCitations

/-!
# 《中华人民共和国治安管理处罚法》第1—26条：总则与处罚的种类和适用

本文件核对 2005年8月28日第十届全国人民代表大会常务委员会第十七次会议通过、2012年10月26日修正、
2025年6月27日第十四届全国人民代表大会常务委员会第十六次会议修订（中华人民共和国主席令第四十九号公布）、
自2026年1月1日起施行的《中华人民共和国治安管理处罚法》（cn_04_046）第1条至第26条，共6章144条。
版别身份取自既有集中版别家族 CnLaw.Semantics.CrossReferenceRenumber.securityFamily 的
v2025 版本（登记参考键为施行日 2026-01-01）；同目录 DecisionProcedure.lean、
FineCollectionDetentionSuspension.lean 等既有模块采用版别内绑定，本模块按集中家族门禁
要求改用 .fromFamily 绑定，不写字面版别身份；source.json edition 2025-06-27、effective 2026-01-01、
kind consolidated_edition、mirror_commit 8cfb75cf，与 reports/national_300_skeleton_index.json
的 pinned_mirror_commit 一致。**旧版（2012年修正）为119条，2025年修订后为144条，条号体系整体重排，
本专题一律以2026年1月1日施行的现行版条号为准，旧版条号陷阱已排除**；#2637 已就重排后的
条号错位援引作专题核验，本专题不改动其结论，只在自身条文范围内使用现行条号。

逐字基准三方核对：官方现行全文（中国人大网 npc.gov.cn 2025-06-27 公布全文，含通过/修正/修订沿革、
主席令第四十九号与目录六章）、仓库固定镜像 CnLawNational.N.Administrative.S046
（233 款规范节点／297 条霍菲尔德规范，i_0—i_42 对应 s_1—s_26，54 条逐字引文）
与 corpus/national/cn_04_046/articles 逐条语料；54 条镜像引文全部为逐条语料归一化子串，
每条 source.quotation 均为镜像真实逐字引文，不虚构镜像不存在的字句。第10条第1款引导句、
第12条两句分号引文、第13条各分项引文与第20/22/23/26条引导句存在镜像截断或分项拼合，
其余字句只在范围说明、externalFacts、中英映射与 PR 正文披露，不写入镜像外引文。

纯宣示性、倡导性与鼓励性条款（第1条立法目的、第2条第1款政治原则与第2款综合治理职责）
不立语义模型，只在模块注释、中英映射与信源状态表披露。其余 51 条镜像真实逐字引文
逐引文一一对应建立实质语义模型。

反隐藏冲突铁律：范围外返回未定、不编码为禁止；「可以」裁量授权与「应当」羁束义务分列、
授权不编码为羁束义务；许可、审批、批准与必要条作失败关闭门控，必要条未获确证时返回未定、不越级；
禁止规范以被禁止事实成立为触发作恒等映射、不以 .not 倒置含义（本专题 .not 仅用于第4条
「本法没有规定的」与第5条两款「除法律有特别规定的外」三项明确否定必要条件）；
法定但书、转致与择一授权作独立门控、独立分量或 established 主导择一析取，不否定一般规则；
开放列举、兜底与开放概念由外部事实核定，不臆断穷尽、不建有限枚举；
术语相对性按法按条按款限定作用域；多分量输出逐分量锁死且互不推导。
三值语义复用 CnLaw.Kernel.Organization 的 FactStatus 强克莱尼（合取 negated 主导、析取 established 主导）。
期限（六个月、二十日、五日以上十日以下、一年以内、至酒醒等）、金额（五百元、一千元、二千元）、
倍数与比例措辞由外部核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核，不硬编码天数、月数、
年数、金额整数分或周期，不以裸 Nat 表达日期。

架构：全部实质定义均标记语义模型属性并直接绑定 LegalModel 与 LawSource.SourceText，
source 用集中版别家族 .fromFamily 绑定 v2025 版别与普通条号（不写字面版别身份）；
本模块不导入国家语料层、规范核验层或生成层模块；
不含任何未证成的占位声明、公理声明与模块顶层递归上限放宽。
按 article_dedup_index.py --lookup 落入唯一权威目录 CnLaw/Semantics/Administrative/PublicSecurityPenalty；
同法既有登记仅第27、47—60、90—95、102—107、111—116、123—130 条，本区间零覆盖；
在审同法专题零命中，同题 CLOSED 未合并 PR（#2944、#2943、#2946）不构成在审或已合并冲突，
按最新规范重做并统一现行条号；全量 3281 个 PR 标题与 100 个 OPEN PR 正文逐候选核查无隐性条款主张；
三层查重零冲突，未认领。
-/

namespace CnLaw.Semantics.Administrative.PublicSecurityPenalty.GeneralAndPenaltyApplication
open CnLaw CnLaw.Organization

/-- 尚不够刑事处罚的，由公安机关依照本法给予治安管理处罚 -/
@[legal_model] def art3NonCriminalPublicSecuritySanction : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 3) "1"
       "尚不够刑事处罚的，由公安机关依照本法给予治安管理处罚。"
     methods := [.literal, .systematic]
     conclusion := "尚不够刑事处罚的，由公安机关依照本法给予治安管理处罚"
     scopeNote := "第3条以扰乱公共秩序、妨害公共安全、侵犯人身权利财产权利、妨害社会管理且具有社会危害性而尚不够刑事处罚作失败关闭门控，触发由公安机关依照本法给予治安管理处罚；构成犯罪依法追究刑事责任为并列转致、由外部核定，不编码为本条处罚的否定，也不把尚不够刑事处罚误作禁止处罚。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否具有社会危害性且尚不够刑事处罚", "是否由公安机关依照本法给予治安管理处罚", "是否构成犯罪依法追究刑事责任"] },
   fun socialHarmAndNotCriminalPunishable publicSecuritySanctionUnderThisLaw => if socialHarmAndNotCriminalPunishable = .established then publicSecuritySanctionUnderThisLaw else .undetermined⟩

/-- 治安管理处罚的程序，适用本法的规定；本法没有规定的，适用《中华人民共和国行政处罚法》、《中华人民共和国行政强制法》的有关规定 -/
@[legal_model] def art4ProcedureReferralToPenaltyAndCoercionLaws : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 4) "1"
       "治安管理处罚的程序，适用本法的规定；本法没有规定的，适用《中华人民共和国行政处罚法》、《中华人民共和国行政强制法》的有关规定。"
     methods := [.literal, .systematic]
     conclusion := "治安管理处罚的程序，适用本法的规定；本法没有规定的，适用《中华人民共和国行政处罚法》、《中华人民共和国行政强制法》的有关规定"
     scopeNote := "第4条以治安管理处罚程序作门控，并以「本法没有规定的」为明确否定必要条件触发适用行政处罚法、行政强制法有关规定；两部法律的有关规定为转致由外部核定，不臆断具体条款，不外推为排除本法已有规定时的并行适用。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否属治安管理处罚程序", "本法是否没有规定", "行政处罚法、行政强制法有关规定"] },
   fun publicSecurityPunishmentProcedureCase thisLawProvides referralToAdministrativePenaltyAndCoercionLaws => if (publicSecurityPunishmentProcedureCase).and ((thisLawProvides).not) = .established then referralToAdministrativePenaltyAndCoercionLaws else .undetermined⟩

/-- 在中华人民共和国领域内发生的违反治安管理行为，除法律有特别规定的外，适用本法 -/
@[legal_model] def art5TerritorialApplication : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 5) "1"
       "在中华人民共和国领域内发生的违反治安管理行为，除法律有特别规定的外，适用本法。"
     methods := [.literal, .systematic]
     conclusion := "在中华人民共和国领域内发生的违反治安管理行为，除法律有特别规定的外，适用本法"
     scopeNote := "第5条第1款以在中华人民共和国领域内发生违反治安管理行为作门控，并以「除法律有特别规定的外」为明确否定必要条件触发适用本法；领域与特别规定为开放概念由外部核定，不臆造特别规定清单。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否在中华人民共和国领域内发生违反治安管理行为", "法律是否有特别规定", "是否适用本法"] },
   fun violationWithinPrcTerritory specialProvisionByLaw applicationOfThisLaw => if (violationWithinPrcTerritory).and ((specialProvisionByLaw).not) = .established then applicationOfThisLaw else .undetermined⟩

/-- 在中华人民共和国船舶和航空器内发生的违反治安管理行为，除法律有特别规定的外，适用本法 -/
@[legal_model] def art5ApplicationOnPrcShipsAndAircraft : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 5) "2"
       "在中华人民共和国船舶和航空器内发生的违反治安管理行为，除法律有特别规定的外，适用本法。"
     methods := [.literal, .systematic]
     conclusion := "在中华人民共和国船舶和航空器内发生的违反治安管理行为，除法律有特别规定的外，适用本法"
     scopeNote := "第5条第2款以在中华人民共和国船舶和航空器内发生违反治安管理行为作门控，并以「除法律有特别规定的外」为明确否定必要条件触发适用本法；船舶航空器范围由外部核定，与领域内适用按主体分列、不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否在中华人民共和国船舶和航空器内发生违反治安管理行为", "法律是否有特别规定", "是否适用本法"] },
   fun violationOnPrcShipOrAircraft specialProvisionByLaw applicationOfThisLaw => if (violationOnPrcShipOrAircraft).and ((specialProvisionByLaw).not) = .established then applicationOfThisLaw else .undetermined⟩

/-- 在外国船舶和航空器内发生的违反治安管理行为，依照中华人民共和国缔结或者参加的国际条约，中华人民共和国行使管辖权的，适用本法 -/
@[legal_model] def art5TreatyJurisdictionOnForeignShipsAndAircraft : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 5) "3"
       "在外国船舶和航空器内发生的违反治安管理行为，依照中华人民共和国缔结或者参加的国际条约，中华人民共和国行使管辖权的，适用本法。"
     methods := [.literal, .systematic]
     conclusion := "在外国船舶和航空器内发生的违反治安管理行为，依照中华人民共和国缔结或者参加的国际条约，中华人民共和国行使管辖权的，适用本法"
     scopeNote := "第5条第3款以在外国船舶和航空器内发生违反治安管理行为与依照中华人民共和国缔结或者参加的国际条约中华人民共和国行使管辖权两项合取作失败关闭门控，触发适用本法；条约清单与管辖权范围为转致由外部核定，不外推为无条约时仍适用本法。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否在外国船舶和航空器内发生违反治安管理行为", "是否依国际条约由中华人民共和国行使管辖权", "是否适用本法"] },
   fun violationOnForeignShipOrAircraft treatyBasedPrcJurisdiction applicationOfThisLaw => if (violationOnForeignShipOrAircraft).and (treatyBasedPrcJurisdiction) = .established then applicationOfThisLaw else .undetermined⟩

/-- 治安管理处罚必须以事实为依据，与违反治安管理的事实、性质、情节以及社会危害程度相当 -/
@[legal_model] def art6FactBasisAndProportionality : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 6) "1"
       "治安管理处罚必须以事实为依据，与违反治安管理的事实、性质、情节以及社会危害程度相当。"
     methods := [.literal, .systematic]
     conclusion := "治安管理处罚必须以事实为依据，与违反治安管理的事实、性质、情节以及社会危害程度相当"
     scopeNote := "第6条第1款以作出治安管理处罚作门控，触发必须以事实为依据并与违反治安管理的事实、性质、情节以及社会危害程度相当的羁束义务；相当性为开放概念由外部核定，不折算具体幅度。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否作出治安管理处罚", "是否以事实为依据并与事实性质情节及社会危害程度相当"] },
   fun publicSecurityPunishmentCase factBasisAndProportionalityDuty => if publicSecurityPunishmentCase = .established then factBasisAndProportionalityDuty else .undetermined⟩

/-- 实施治安管理处罚，应当公开、公正，尊重和保障人权，保护公民的人格尊严 -/
@[legal_model] def art6OpenFairAndHumanRightsDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 6) "2"
       "实施治安管理处罚，应当公开、公正，尊重和保障人权，保护公民的人格尊严。"
     methods := [.literal, .systematic]
     conclusion := "实施治安管理处罚，应当公开、公正，尊重和保障人权，保护公民的人格尊严"
     scopeNote := "第6条第2款以实施治安管理处罚作门控，触发公开、公正、尊重和保障人权、保护公民人格尊严的并列羁束义务；各项为开放概念由外部核定，不与同条其他款项互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否实施治安管理处罚", "是否公开公正并尊重和保障人权、保护人格尊严"] },
   fun publicSecurityPunishmentCase openFairHumanRightsAndDignityDuty => if publicSecurityPunishmentCase = .established then openFairHumanRightsAndDignityDuty else .undetermined⟩

/-- 办理治安案件应当坚持教育与处罚相结合的原则，充分释法说理，教育公民、法人或者其他组织自觉守法 -/
@[legal_model] def art6EducationAndPunishmentCombination : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 6) "3"
       "办理治安案件应当坚持教育与处罚相结合的原则，充分释法说理，教育公民、法人或者其他组织自觉守法。"
     methods := [.literal, .systematic]
     conclusion := "办理治安案件应当坚持教育与处罚相结合的原则，充分释法说理，教育公民、法人或者其他组织自觉守法"
     scopeNote := "第6条第3款以办理治安案件作门控，触发坚持教育与处罚相结合、充分释法说理、教育公民法人或者其他组织自觉守法的羁束义务；教育与释法说理方式为开放概念由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否办理治安案件", "是否坚持教育与处罚相结合并充分释法说理"] },
   fun handlingPublicSecurityCase educationAndPunishmentCombinationDuty => if handlingPublicSecurityCase = .established then educationAndPunishmentCombinationDuty else .undetermined⟩

/-- 国务院公安部门负责全国的治安管理工作 -/
@[legal_model] def art7StateCouncilPublicSecurityAuthority : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 7) "1"
       "国务院公安部门负责全国的治安管理工作。"
     methods := [.literal, .systematic]
     conclusion := "国务院公安部门负责全国的治安管理工作"
     scopeNote := "第7条第1款前段以国务院公安部门作门控，触发负责全国治安管理工作的权限；全国范围为开放概念由外部核定，权限不编码为羁束义务。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否国务院公安部门", "是否负责全国的治安管理工作"] },
   fun stateCouncilPublicSecurityDepartmentCase nationwidePublicSecurityAdministrationPower => if stateCouncilPublicSecurityDepartmentCase = .established then nationwidePublicSecurityAdministrationPower else .undetermined⟩

/-- 县级以上地方各级人民政府公安机关负责本行政区域内的治安管理工作 -/
@[legal_model] def art7LocalPublicSecurityAuthority : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 7) "1"
       "县级以上地方各级人民政府公安机关负责本行政区域内的治安管理工作。"
     methods := [.literal, .systematic]
     conclusion := "县级以上地方各级人民政府公安机关负责本行政区域内的治安管理工作"
     scopeNote := "第7条第1款后段以县级以上地方各级人民政府公安机关作门控，触发负责本行政区域内治安管理工作的权限；本行政区域由外部核定，与国务院公安部门权限按主体分列、不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否县级以上地方各级人民政府公安机关", "是否负责本行政区域内的治安管理工作"] },
   fun countyLevelLocalPublicSecurityOrganCase localPublicSecurityAdministrationPower => if countyLevelLocalPublicSecurityOrganCase = .established then localPublicSecurityAdministrationPower else .undetermined⟩

/-- 治安案件的管辖由国务院公安部门规定 -/
@[legal_model] def art7JurisdictionRuleDelegation : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 7) "2"
       "治安案件的管辖由国务院公安部门规定。"
     methods := [.literal, .systematic]
     conclusion := "治安案件的管辖由国务院公安部门规定"
     scopeNote := "第7条第2款以治安案件管辖事项作门控，触发由国务院公安部门规定的授权性规范；规定内容为转致由外部核定，不臆造管辖层级或地域划分。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否治安案件的管辖事项", "是否由国务院公安部门规定"] },
   fun publicSecurityCaseJurisdictionRule stateCouncilPublicSecurityDepartmentPrescribes => if publicSecurityCaseJurisdictionRule = .established then stateCouncilPublicSecurityDepartmentPrescribes else .undetermined⟩

/-- 违反治安管理行为对他人造成损害的，除依照本法给予治安管理处罚外，行为人或者其监护人还应当依法承担民事责任 -/
@[legal_model] def art8CivilLiabilityAlongsidePunishment : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 8) "1"
       "违反治安管理行为对他人造成损害的，除依照本法给予治安管理处罚外，行为人或者其监护人还应当依法承担民事责任。"
     methods := [.literal, .systematic]
     conclusion := "违反治安管理行为对他人造成损害的，除依照本法给予治安管理处罚外，行为人或者其监护人还应当依法承担民事责任"
     scopeNote := "第8条第1款以违反治安管理行为对他人造成损害作门控，触发行为人或者其监护人依法承担民事责任的羁束义务；民事责任范围为转致由外部核定，与治安管理处罚并列不互推、不折算赔偿数额。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["违反治安管理行为是否对他人造成损害", "行为人或者其监护人是否依法承担民事责任"] },
   fun violationCausingDamageToOthers civilLiabilityOfActorOrGuardian => if violationCausingDamageToOthers = .established then civilLiabilityOfActorOrGuardian else .undetermined⟩

/-- 违反治安管理行为构成犯罪，应当依法追究刑事责任的，不得以治安管理处罚代替刑事处罚 -/
@[legal_model] def art8NoSubstitutionForCriminalLiabilityBar : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 8) "2"
       "违反治安管理行为构成犯罪，应当依法追究刑事责任的，不得以治安管理处罚代替刑事处罚。"
     methods := [.literal, .systematic]
     conclusion := "违反治安管理行为构成犯罪，应当依法追究刑事责任的，不得以治安管理处罚代替刑事处罚"
     scopeNote := "第8条第2款以违反治安管理行为构成犯罪、应当依法追究刑事责任作门控，触发不得以治安管理处罚代替刑事处罚的禁止规范；禁止以被禁止事实成立为触发作恒等映射、不以 .not 倒置含义，不编码为不得给予治安管理处罚。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否构成犯罪且应当依法追究刑事责任", "是否以治安管理处罚代替刑事处罚"] },
   fun constitutesCrimeAndCriminalLiabilityOwed noPublicSecurityPunishmentSubstituteBar => if constitutesCrimeAndCriminalLiabilityOwed = .established then noPublicSecurityPunishmentSubstituteBar else .undetermined⟩

/-- 对于因民间纠纷引起的打架斗殴或者损毁他人财物等违反治安管理行为，情节较轻的，公安机关可以调解处理 -/
@[legal_model] def art9MediationPermissionForMinorDisputes : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 9) "1"
       "对于因民间纠纷引起的打架斗殴或者损毁他人财物等违反治安管理行为，情节较轻的，公安机关可以调解处理。"
     methods := [.literal, .systematic]
     conclusion := "对于因民间纠纷引起的打架斗殴或者损毁他人财物等违反治安管理行为，情节较轻的，公安机关可以调解处理"
     scopeNote := "第9条第1款以因民间纠纷引起打架斗殴或者损毁他人财物等违反治安管理行为与情节较轻两项合取作失败关闭门控，触发公安机关可以调解处理的裁量授权；可以授权不编码为羁束义务，行为清单与情节较轻为开放列举由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否因民间纠纷引起的打架斗殴或者损毁他人财物等行为", "是否情节较轻", "公安机关是否可以调解处理"] },
   fun minorDisputeCausedViolation lightCircumstances policeMediationPermission => if (minorDisputeCausedViolation).and (lightCircumstances) = .established then policeMediationPermission else .undetermined⟩

/-- 调解处理治安案件，应当查明事实，并遵循合法、公正、自愿、及时的原则，注重教育和疏导，促进化解矛盾纠纷 -/
@[legal_model] def art9MediationPrinciplesDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 9) "2"
       "调解处理治安案件，应当查明事实，并遵循合法、公正、自愿、及时的原则，注重教育和疏导，促进化解矛盾纠纷。"
     methods := [.literal, .systematic]
     conclusion := "调解处理治安案件，应当查明事实，并遵循合法、公正、自愿、及时的原则，注重教育和疏导，促进化解矛盾纠纷"
     scopeNote := "第9条第2款以调解处理治安案件作门控，触发查明事实并遵循合法、公正、自愿、及时原则、注重教育和疏导的羁束义务；各项原则为开放概念由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否调解处理治安案件", "是否查明事实并遵循合法公正自愿及时原则"] },
   fun mediatingPublicSecurityCase lawfulFairVoluntaryTimelyPrinciplesDuty => if mediatingPublicSecurityCase = .established then lawfulFairVoluntaryTimelyPrinciplesDuty else .undetermined⟩

/-- 经公安机关调解，当事人达成协议的，不予处罚 -/
@[legal_model] def art9AgreementExemptionFromPunishment : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 9) "3"
       "经公安机关调解，当事人达成协议的，不予处罚。"
     methods := [.literal, .systematic]
     conclusion := "经公安机关调解，当事人达成协议的，不予处罚"
     scopeNote := "第9条第3款前段以经公安机关调解当事人达成协议作门控，触发不予处罚的法定豁免；不予处罚只表示本条该项处罚豁免，不表示其他条文无相应义务或者权利。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否经公安机关调解当事人达成协议", "是否不予处罚"] },
   fun agreementReachedUnderPoliceMediation noPunishmentExemption => if agreementReachedUnderPoliceMediation = .established then noPunishmentExemption else .undetermined⟩

/-- 经调解未达成协议或者达成协议后不履行的，公安机关应当依照本法的规定对违反治安管理行为作出处理，并告知当事人可以就民事争议依法向人民法院提起民事诉讼 -/
@[legal_model] def art9FailedMediationHandlingAndCivilSuitNotice : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 9) "3"
       "经调解未达成协议或者达成协议后不履行的，公安机关应当依照本法的规定对违反治安管理行为作出处理，并告知当事人可以就民事争议依法向人民法院提起民事诉讼。"
     methods := [.literal, .systematic]
     conclusion := "经调解未达成协议或者达成协议后不履行的，公安机关应当依照本法的规定对违反治安管理行为作出处理，并告知当事人可以就民事争议依法向人民法院提起民事诉讼"
     scopeNote := "第9条第3款后段以经调解未达成协议或者达成协议后不履行作门控，触发公安机关依照本法作出处理并告知当事人可就民事争议依法向人民法院提起民事诉讼的并列羁束义务；民事争议范围为转致由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否经调解未达成协议或者达成协议后不履行", "是否依照本法作出处理并告知可提起民事诉讼"] },
   fun noAgreementOrNonPerformance handlingAndCivilSuitNoticeDuty => if noAgreementOrNonPerformance = .established then handlingAndCivilSuitNoticeDuty else .undetermined⟩

/-- 对属于第一款规定的调解范围的治安案件，公安机关作出处理决定前，当事人自行和解或者经人民调解委员会调解达成协议并履行，书面申请经公安机关认可的，不予处罚 -/
@[legal_model] def art9PrivateSettlementApprovalExemption : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 9) "4"
       "对属于第一款规定的调解范围的治安案件，公安机关作出处理决定前，当事人自行和解或者经人民调解委员会调解达成协议并履行，书面申请经公安机关认可的，不予处罚。"
     methods := [.literal, .systematic]
     conclusion := "对属于第一款规定的调解范围的治安案件，公安机关作出处理决定前，当事人自行和解或者经人民调解委员会调解达成协议并履行，书面申请经公安机关认可的，不予处罚"
     scopeNote := "第9条第4款以属于第一款调解范围、公安机关作出处理决定前当事人自行和解或者经人民调解委员会调解达成协议并履行、书面申请经公安机关认可三项合取作失败关闭门控，触发不予处罚；决定前时点与书面认可为独立必要条件，未获确证返回未定、不越级。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否属于第一款规定的调解范围", "是否自行和解或者经人民调解委员会调解达成协议并履行", "书面申请是否经公安机关认可", "是否不予处罚"] },
   fun withinFirstParagraphMediationScope settlementOrPeoplesMediationPerformed writtenApplicationApprovedByPolice noPunishmentExemption => if ((withinFirstParagraphMediationScope).and (settlementOrPeoplesMediationPerformed)).and (writtenApplicationApprovedByPolice) = .established then noPunishmentExemption else .undetermined⟩

/-- 治安管理处罚的种类分为 -/
@[legal_model] def art10PenaltyCategoriesDefinition : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 10) "1"
       "治安管理处罚的种类分为："
     methods := [.literal, .systematic]
     conclusion := "治安管理处罚的种类分为"
     scopeNote := "第10条第1款以治安管理处罚的种类分为作定义性规范门控，触发警告、罚款、行政拘留、吊销公安机关发放的许可证件四类法定划分；四项列举由外部核定，不臆断穷尽、不以 .not 倒置排除性定义，不折算具体幅度。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否治安管理处罚的种类划分", "警告、罚款、行政拘留、吊销公安机关发放的许可证件"] },
   fun publicSecurityPunishmentCategoriesCase fourStatutoryCategoriesDefinition => if publicSecurityPunishmentCategoriesCase = .established then fourStatutoryCategoriesDefinition else .undetermined⟩

/-- 对违反治安管理的外国人，可以附加适用限期出境或者驱逐出境 -/
@[legal_model] def art10AdditionalExitOrDeportationPermission : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 10) "2"
       "对违反治安管理的外国人，可以附加适用限期出境或者驱逐出境。"
     methods := [.literal, .systematic]
     conclusion := "对违反治安管理的外国人，可以附加适用限期出境或者驱逐出境"
     scopeNote := "第10条第2款以违反治安管理的外国人作门控，触发可以附加适用限期出境或者驱逐出境的裁量授权；两类措施为择一由外部核定，可以授权不编码为羁束义务，期限数值衔接公历期间内核、不以裸 Nat 表达。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否违反治安管理的外国人", "是否可以附加适用限期出境或者驱逐出境"] },
   fun foreignNationalViolatingPublicSecurity additionalTimeLimitedExitOrDeportationPermission => if foreignNationalViolatingPublicSecurity = .established then additionalTimeLimitedExitOrDeportationPermission else .undetermined⟩

/-- 办理治安案件所查获的毒品、淫秽物品等违禁品，赌具、赌资，吸食、注射毒品的用具以及直接用于实施违反治安管理行为的本人所有的工具，应当收缴，按照规定处理 -/
@[legal_model] def art11ConfiscationOfContrabandAndTools : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 11) "1"
       "办理治安案件所查获的毒品、淫秽物品等违禁品，赌具、赌资，吸食、注射毒品的用具以及直接用于实施违反治安管理行为的本人所有的工具，应当收缴，按照规定处理。"
     methods := [.literal, .systematic]
     conclusion := "办理治安案件所查获的毒品、淫秽物品等违禁品，赌具、赌资，吸食、注射毒品的用具以及直接用于实施违反治安管理行为的本人所有的工具，应当收缴，按照规定处理"
     scopeNote := "第11条第1款以办理治安案件所查获的毒品淫秽物品等违禁品、赌具赌资、吸食注射毒品用具以及直接用于实施违反治安管理行为的本人所有的工具作门控，触发应当收缴并按照规定处理的羁束义务；查获范围与按照规定为开放列举与转致由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否办理治安案件所查获的违禁品赌具赌资用具及本人所有工具", "是否应当收缴并按照规定处理"] },
   fun contrabandGamblingAndToolsSeizedInCase confiscationAndPrescribedHandlingDuty => if contrabandGamblingAndToolsSeizedInCase = .established then confiscationAndPrescribedHandlingDuty else .undetermined⟩

/-- 违反治安管理所得的财物，追缴退还被侵害人；没有被侵害人的，登记造册，公开拍卖或者按照国家有关规定处理，所得款项上缴国库 -/
@[legal_model] def art11RecoveryOfProceedsAndUnclaimedProperty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 11) "2"
       "违反治安管理所得的财物，追缴退还被侵害人；没有被侵害人的，登记造册，公开拍卖或者按照国家有关规定处理，所得款项上缴国库。"
     methods := [.literal, .systematic]
     conclusion := "违反治安管理所得的财物，追缴退还被侵害人；没有被侵害人的，登记造册，公开拍卖或者按照国家有关规定处理，所得款项上缴国库"
     scopeNote := "第11条第2款以违反治安管理所得的财物作门控，触发追缴退还被侵害人、没有被侵害人时登记造册公开拍卖或者按照国家有关规定处理并上缴国库的并列羁束义务；没有被侵害人作择一分支由外部核定，不建有限枚举、不折算金额。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否违反治安管理所得的财物", "是否追缴退还被侵害人或者按无被侵害人情形处理并上缴国库"] },
   fun proceedsFromViolation returnToVictimOrUnclaimedPropertyHandling => if proceedsFromViolation = .established then returnToVictimOrUnclaimedPropertyHandling else .undetermined⟩

-- anti-false-negative-ok: 第12条已满十四周岁不满十八周岁的年龄界线为法定周岁门槛，由外部事实核定并按 CnLaw.Kernel.TimePeriod.Ymd 合法性校验衔接；本声明仅核查从轻减轻处罚的触发要件，不擦除年龄边界。
/-- 已满十四周岁不满十八周岁的人违反治安管理的，从轻或者减轻处罚 -/
@[legal_model] def art12MitigatedPunishmentForFourteenToEighteen : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 12) "1"
       "已满十四周岁不满十八周岁的人违反治安管理的，从轻或者减轻处罚；"
     methods := [.literal, .systematic]
     conclusion := "已满十四周岁不满十八周岁的人违反治安管理的，从轻或者减轻处罚"
     scopeNote := "第12条前段以已满十四周岁不满十八周岁的人违反治安管理作门控，触发从轻或者减轻处罚；从轻与减轻为择一由外部核定，年龄界限为法定数值由外部核定，不与后段不予处罚互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否已满十四周岁不满十八周岁的人违反治安管理", "是否从轻或者减轻处罚"] },
   fun agedFourteenToEighteenViolation lighterOrReducedPunishment => if agedFourteenToEighteenViolation = .established then lighterOrReducedPunishment else .undetermined⟩

-- anti-false-negative-ok: 第12条不满十四周岁的年龄界线为法定周岁门槛，由外部事实核定并按 CnLaw.Kernel.TimePeriod.Ymd 合法性校验衔接；本声明仅核查不予处罚与责令管教二分量触发要件。
/-- 不满十四周岁的人违反治安管理的，不予处罚，但是应当责令其监护人严加管教 -/
@[legal_model] def art12UnderFourteenExemptionAndGuardianDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 12) "1"
       "不满十四周岁的人违反治安管理的，不予处罚，但是应当责令其监护人严加管教。"
     methods := [.literal, .systematic]
     conclusion := "不满十四周岁的人违反治安管理的，不予处罚，但是应当责令其监护人严加管教"
     scopeNote := "第12条后段以不满十四周岁的人违反治安管理作门控，二分量分别锁死不予处罚的法定豁免与应当责令其监护人严加管教的羁束义务；两分量互不推导，不因不予处罚而否定管教义务，年龄界限由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否不满十四周岁的人违反治安管理", "是否不予处罚", "是否责令其监护人严加管教"] },
   fun underFourteenViolation noPunishmentExemption guardianStrictSupervisionDuty => (if underFourteenViolation = .established then noPunishmentExemption else .undetermined, if underFourteenViolation = .established then guardianStrictSupervisionDuty else .undetermined)⟩

/-- 精神病人、智力残疾人在不能辨认或者不能控制自己行为的时候违反治安管理的，不予处罚 -/
@[legal_model] def art13IncapacityExemption : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 13) "1"
       "精神病人、智力残疾人在不能辨认或者不能控制自己行为的时候违反治安管理的，不予处罚"
     methods := [.literal, .systematic]
     conclusion := "精神病人、智力残疾人在不能辨认或者不能控制自己行为的时候违反治安管理的，不予处罚"
     scopeNote := "第13条前段以精神病人、智力残疾人在不能辨认或者不能控制自己行为的时候违反治安管理作门控，触发不予处罚；辨认控制能力为开放概念由外部核定，不与同条其他分项互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否在不能辨认或者不能控制自己行为的时候违反治安管理", "是否不予处罚"] },
   fun mentalOrIntellectualIncapacityAtViolation noPunishmentExemption => if mentalOrIntellectualIncapacityAtViolation = .established then noPunishmentExemption else .undetermined⟩

/-- 但是应当责令其监护人加强看护管理和治疗 -/
@[legal_model] def art13GuardianCareAndTreatmentDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 13) "1"
       "但是应当责令其监护人加强看护管理和治疗"
     methods := [.literal, .systematic]
     conclusion := "但是应当责令其监护人加强看护管理和治疗"
     scopeNote := "第13条但书以同一不能辨认或者不能控制自己行为状态作门控，触发应当责令其监护人加强看护管理和治疗的羁束义务；与不予处罚按主体与效果分列、不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否在不能辨认或者不能控制自己行为的时候违反治安管理", "是否责令其监护人加强看护管理和治疗"] },
   fun mentalOrIntellectualIncapacityAtViolation guardianCareManagementAndTreatmentDuty => if mentalOrIntellectualIncapacityAtViolation = .established then guardianCareManagementAndTreatmentDuty else .undetermined⟩

/-- 间歇性的精神病人在精神正常的时候违反治安管理的，应当给予处罚 -/
@[legal_model] def art13IntermittentMentalIllnessPunishment : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 13) "1"
       "间歇性的精神病人在精神正常的时候违反治安管理的，应当给予处罚"
     methods := [.literal, .systematic]
     conclusion := "间歇性的精神病人在精神正常的时候违反治安管理的，应当给予处罚"
     scopeNote := "第13条以间歇性的精神病人在精神正常的时候违反治安管理作门控，触发应当给予处罚的羁束规范；精神正常状态由外部核定，与不予处罚情形按分项分列、不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否间歇性的精神病人在精神正常的时候违反治安管理", "是否应当给予处罚"] },
   fun intermittentMentalPatientInNormalState shallBePunished => if intermittentMentalPatientInNormalState = .established then shallBePunished else .undetermined⟩

/-- 尚未完全丧失辨认或者控制自己行为能力的精神病人、智力残疾人违反治安管理的，应当给予处罚 -/
@[legal_model] def art13PartiallyImpairedCapacityPunishment : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 13) "1"
       "尚未完全丧失辨认或者控制自己行为能力的精神病人、智力残疾人违反治安管理的，应当给予处罚"
     methods := [.literal, .systematic]
     conclusion := "尚未完全丧失辨认或者控制自己行为能力的精神病人、智力残疾人违反治安管理的，应当给予处罚"
     scopeNote := "第13条以尚未完全丧失辨认或者控制自己行为能力的精神病人、智力残疾人违反治安管理作门控，触发应当给予处罚的羁束规范；能力程度由外部核定，与同条可以从轻减轻授权分列。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否尚未完全丧失辨认或者控制自己行为能力的精神病人、智力残疾人违反治安管理", "是否应当给予处罚"] },
   fun partiallyImpairedCapacityViolation shallBePunished => if partiallyImpairedCapacityViolation = .established then shallBePunished else .undetermined⟩

/-- 但是可以从轻或者减轻处罚 -/
@[legal_model] def art13PartiallyImpairedCapacityMitigationPermission : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 13) "1"
       "但是可以从轻或者减轻处罚"
     methods := [.literal, .systematic]
     conclusion := "但是可以从轻或者减轻处罚"
     scopeNote := "第13条末句以同一尚未完全丧失辨认或者控制自己行为能力的情形作门控，触发可以从轻或者减轻处罚的裁量授权；可以授权不编码为羁束义务，从轻与减轻择一由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否尚未完全丧失辨认或者控制自己行为能力的精神病人、智力残疾人违反治安管理", "是否可以从轻或者减轻处罚"] },
   fun partiallyImpairedCapacityViolation lighterOrReducedPunishmentPermission => if partiallyImpairedCapacityViolation = .established then lighterOrReducedPunishmentPermission else .undetermined⟩

/-- 盲人或者又聋又哑的人违反治安管理的，可以从轻、减轻或者不予处罚 -/
@[legal_model] def art14BlindOrDeafMuteMitigationPermission : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 14) "1"
       "盲人或者又聋又哑的人违反治安管理的，可以从轻、减轻或者不予处罚"
     methods := [.literal, .systematic]
     conclusion := "盲人或者又聋又哑的人违反治安管理的，可以从轻、减轻或者不予处罚"
     scopeNote := "第14条以盲人或者又聋又哑的人违反治安管理作门控，触发可以从轻、减轻或者不予处罚的裁量授权；三项为择一由外部核定、established 主导，可以授权不编码为羁束义务，主体身份由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否盲人或者又聋又哑的人违反治安管理", "是否可以从轻、减轻或者不予处罚"] },
   fun blindOrDeafMuteViolation lighterReducedOrNoPunishmentPermission => if blindOrDeafMuteViolation = .established then lighterReducedOrNoPunishmentPermission else .undetermined⟩

/-- 醉酒的人违反治安管理的，应当给予处罚 -/
@[legal_model] def art15DrunkenPersonShallBePunished : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 15) "1"
       "醉酒的人违反治安管理的，应当给予处罚"
     methods := [.literal, .systematic]
     conclusion := "醉酒的人违反治安管理的，应当给予处罚"
     scopeNote := "第15条第1款以醉酒的人违反治安管理作门控，触发应当给予处罚的羁束规范；醉酒状态由外部核定，不与同条第2款保护性约束互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否醉酒的人违反治安管理", "是否应当给予处罚"] },
   fun drunkenPersonViolation shallBePunished => if drunkenPersonViolation = .established then shallBePunished else .undetermined⟩

/-- 应当对其采取保护性措施约束至酒醒 -/
@[legal_model] def art15ProtectiveRestraintUntilSober : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 15) "2"
       "应当对其采取保护性措施约束至酒醒"
     methods := [.literal, .systematic]
     conclusion := "应当对其采取保护性措施约束至酒醒"
     scopeNote := "第15条第2款以醉酒的人在醉酒状态中对本人有危险或者对他人的人身财产或者公共安全有威胁作门控，触发应当采取保护性措施约束至酒醒的羁束义务；危险与威胁为开放概念由外部核定，至酒醒为状态性期限措辞衔接公历期间内核、不折算小时数。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["醉酒状态中是否对本人有危险或者对他人的人身财产公共安全有威胁", "是否采取保护性措施约束至酒醒"] },
   fun drunkenStateDangerToSelfOrOthers protectiveRestraintUntilSoberDuty => if drunkenStateDangerToSelfOrOthers = .established then protectiveRestraintUntilSoberDuty else .undetermined⟩

/-- 有两种以上违反治安管理行为的，分别决定，合并执行处罚 -/
@[legal_model] def art16SeparateDecisionsAndCombinedExecution : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 16) "1"
       "有两种以上违反治安管理行为的，分别决定，合并执行处罚"
     methods := [.literal, .systematic]
     conclusion := "有两种以上违反治安管理行为的，分别决定，合并执行处罚"
     scopeNote := "第16条前段以有两种以上违反治安管理行为作门控，触发分别决定、合并执行处罚的程序性羁束规范；行为计数由外部核定，不与后段拘留上限互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否有两种以上违反治安管理行为", "是否分别决定并合并执行处罚"] },
   fun twoOrMoreViolations separateDecisionsAndCombinedExecution => if twoOrMoreViolations = .established then separateDecisionsAndCombinedExecution else .undetermined⟩

/-- 行政拘留处罚合并执行的，最长不超过二十日 -/
@[legal_model] def art16CombinedDetentionTwentyDayCap : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 16) "1"
       "行政拘留处罚合并执行的，最长不超过二十日"
     methods := [.literal, .systematic]
     conclusion := "行政拘留处罚合并执行的，最长不超过二十日"
     scopeNote := "第16条后段以行政拘留处罚合并执行作门控，触发最长不超过二十日的法定上限；二十日为条文直写期限由外部核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核，不静默折算天数、不以裸 Nat 表达日期。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否行政拘留处罚合并执行", "是否最长不超过二十日"] },
   fun combinedExecutionOfAdministrativeDetention twentyDayMaximumCap => if combinedExecutionOfAdministrativeDetention = .established then twentyDayMaximumCap else .undetermined⟩

/-- 共同违反治安管理的，根据行为人在违反治安管理行为中所起的作用，分别处罚 -/
@[legal_model] def art17JointViolationSeparatePunishment : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 17) "1"
       "共同违反治安管理的，根据行为人在违反治安管理行为中所起的作用，分别处罚"
     methods := [.literal, .systematic]
     conclusion := "共同违反治安管理的，根据行为人在违反治安管理行为中所起的作用，分别处罚"
     scopeNote := "第17条第1款以共同违反治安管理作门控，触发根据行为人在违反治安管理行为中所起的作用分别处罚；作用大小为开放概念由外部核定，不与第2款教唆胁迫诱骗规则互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否共同违反治安管理", "是否根据所起作用分别处罚"] },
   fun jointViolationCase separatePunishmentByRole => if jointViolationCase = .established then separatePunishmentByRole else .undetermined⟩

/-- 教唆、胁迫、诱骗他人违反治安管理的，按照其教唆、胁迫、诱骗的行为处罚 -/
@[legal_model] def art17InstigationCoercionOrEnticementPunishment : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 17) "2"
       "教唆、胁迫、诱骗他人违反治安管理的，按照其教唆、胁迫、诱骗的行为处罚"
     methods := [.literal, .systematic]
     conclusion := "教唆、胁迫、诱骗他人违反治安管理的，按照其教唆、胁迫、诱骗的行为处罚"
     scopeNote := "第17条第2款以教唆、胁迫、诱骗他人违反治安管理作门控，触发按照其教唆、胁迫、诱骗的行为处罚；行为对应关系由外部核定，三类手段为择一由外部核定、不建有限枚举。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否教唆、胁迫、诱骗他人违反治安管理", "是否按照其教唆胁迫诱骗的行为处罚"] },
   fun instigationCoercionOrEnticementCase punishmentAccordingToInstigatedConduct => if instigationCoercionOrEnticementCase = .established then punishmentAccordingToInstigatedConduct else .undetermined⟩

/-- 单位违反治安管理的，对其直接负责的主管人员和其他直接责任人员依照本法的规定处罚 -/
@[legal_model] def art18UnitViolationResponsiblePersons : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 18) "1"
       "单位违反治安管理的，对其直接负责的主管人员和其他直接责任人员依照本法的规定处罚"
     methods := [.literal, .systematic]
     conclusion := "单位违反治安管理的，对其直接负责的主管人员和其他直接责任人员依照本法的规定处罚"
     scopeNote := "第18条前段以单位违反治安管理作门控，触发对其直接负责的主管人员和其他直接责任人员依照本法的规定处罚；人员范围为开放列举由外部核定，不臆断处罚种类。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否单位违反治安管理", "是否对直接负责的主管人员和其他直接责任人员依照本法处罚"] },
   fun unitViolationCase punishmentOfResponsiblePersons => if unitViolationCase = .established then punishmentOfResponsiblePersons else .undetermined⟩

/-- 其他法律、行政法规对同一行为规定给予单位处罚的，依照其规定处罚 -/
@[legal_model] def art18OtherLawsUnitPunishmentReferral : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 18) "1"
       "其他法律、行政法规对同一行为规定给予单位处罚的，依照其规定处罚"
     methods := [.literal, .systematic]
     conclusion := "其他法律、行政法规对同一行为规定给予单位处罚的，依照其规定处罚"
     scopeNote := "第18条后段以其他法律、行政法规对同一行为规定给予单位处罚作门控，触发依照其规定处罚的转致规范；转致法律与条款由外部核定，不外推为本法不处罚单位，也不与同条前段互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["其他法律、行政法规是否对同一行为规定给予单位处罚", "是否依照其规定处罚"] },
   fun otherLawOrRegulationProvidesUnitPunishment punishmentAccordingToThatLaw => if otherLawOrRegulationProvidesUnitPunishment = .established then punishmentAccordingToThatLaw else .undetermined⟩

/-- 为了免受正在进行的不法侵害而采取的制止行为，造成损害的，不属于违反治安管理行为，不受处罚 -/
@[legal_model] def art19LawfulDefensiveActExemption : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 19) "1"
       "为了免受正在进行的不法侵害而采取的制止行为，造成损害的，不属于违反治安管理行为，不受处罚"
     methods := [.literal, .systematic]
     conclusion := "为了免受正在进行的不法侵害而采取的制止行为，造成损害的，不属于违反治安管理行为，不受处罚"
     scopeNote := "第19条前段以为了免受正在进行的不法侵害而采取的制止行为造成损害作门控，触发不属于违反治安管理行为、不受处罚的法定豁免；正在进行与制止行为为开放概念由外部核定，不以 .not 倒置为处罚成立。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否为免受正在进行的不法侵害而采取的制止行为并造成损害", "是否不属于违反治安管理行为、不受处罚"] },
   fun stoppingOngoingUnlawfulInfringementCausingDamage notAViolationAndNoPunishment => if stoppingOngoingUnlawfulInfringementCausingDamage = .established then notAViolationAndNoPunishment else .undetermined⟩

/-- 制止行为明显超过必要限度，造成较大损害的，依法给予处罚，但是应当减轻处罚 -/
@[legal_model] def art19ExcessiveDefenceMitigatedPunishment : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 19) "1"
       "制止行为明显超过必要限度，造成较大损害的，依法给予处罚，但是应当减轻处罚"
     methods := [.literal, .systematic]
     conclusion := "制止行为明显超过必要限度，造成较大损害的，依法给予处罚，但是应当减轻处罚"
     scopeNote := "第19条中段以制止行为明显超过必要限度造成较大损害作门控，触发依法给予处罚但是应当减轻处罚；明显超过必要限度与较大损害为开放概念由外部核定，减轻为羁束义务而非裁量授权。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["制止行为是否明显超过必要限度并造成较大损害", "是否依法给予处罚但应当减轻处罚"] },
   fun stoppingActClearlyExceedsNecessaryLimitWithGreaterDamage punishmentWithMandatoryReduction => if stoppingActClearlyExceedsNecessaryLimitWithGreaterDamage = .established then punishmentWithMandatoryReduction else .undetermined⟩

/-- 情节较轻的，不予处罚 -/
@[legal_model] def art19LightCircumstancesExemption : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 19) "1"
       "情节较轻的，不予处罚"
     methods := [.literal, .systematic]
     conclusion := "情节较轻的，不予处罚"
     scopeNote := "第19条末句以情节较轻作门控，触发不予处罚；情节较轻为开放概念由外部核定，与中段减轻处罚按情节分列、不互推，不外推为其他情形一律处罚。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否情节较轻", "是否不予处罚"] },
   fun lightCircumstancesOfExcessiveDefence noPunishmentExemption => if lightCircumstancesOfExcessiveDefence = .established then noPunishmentExemption else .undetermined⟩

/-- 违反治安管理有下列情形之一的，从轻、减轻或者不予处罚 -/
@[legal_model] def art20MitigationOrExemptionGrounds : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 20) "1"
       "违反治安管理有下列情形之一的，从轻、减轻或者不予处罚"
     methods := [.literal, .systematic]
     conclusion := "违反治安管理有下列情形之一的，从轻、减轻或者不予处罚"
     scopeNote := "第20条以违反治安管理有情节轻微、主动消除或者减轻违法后果、取得被侵害人谅解、出于他人胁迫或者诱骗、主动投案如实陈述、有立功表现等情形之一作门控，触发从轻、减轻或者不予处罚；六项列举为开放列举由外部核定，三项处置择一由外部核定、不建有限枚举。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否有条文所列情形之一", "是否从轻、减轻或者不予处罚"] },
   fun oneOfStatutoryMitigationGrounds lighterReducedOrNoPunishment => if oneOfStatutoryMitigationGrounds = .established then lighterReducedOrNoPunishment else .undetermined⟩

/-- 违反治安管理行为人自愿向公安机关如实陈述自己的违法行为，承认违法事实，愿意接受处罚的，可以依法从宽处理 -/
@[legal_model] def art21VoluntaryConfessionLeniencyPermission : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 21) "1"
       "违反治安管理行为人自愿向公安机关如实陈述自己的违法行为，承认违法事实，愿意接受处罚的，可以依法从宽处理"
     methods := [.literal, .systematic]
     conclusion := "违反治安管理行为人自愿向公安机关如实陈述自己的违法行为，承认违法事实，愿意接受处罚的，可以依法从宽处理"
     scopeNote := "第21条以违反治安管理行为人自愿向公安机关如实陈述自己的违法行为、承认违法事实、愿意接受处罚三项合取作失败关闭门控，触发可以依法从宽处理的裁量授权；可以授权不编码为羁束义务，从宽方式为转致由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否自愿如实陈述、承认违法事实并愿意接受处罚", "是否可以依法从宽处理"] },
   fun voluntaryTruthfulStatementAndAcceptanceOfPunishment lenientHandlingPermission => if voluntaryTruthfulStatementAndAcceptanceOfPunishment = .established then lenientHandlingPermission else .undetermined⟩

/-- 违反治安管理有下列情形之一的，从重处罚 -/
@[legal_model] def art22AggravatedPunishmentGrounds : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 22) "1"
       "违反治安管理有下列情形之一的，从重处罚"
     methods := [.literal, .systematic]
     conclusion := "违反治安管理有下列情形之一的，从重处罚"
     scopeNote := "第22条以有较严重后果、教唆胁迫诱骗他人违反治安管理、对报案人控告人举报人证人打击报复、一年以内曾受过治安管理处罚等情形之一作门控，触发从重处罚；四项列举为开放列举由外部核定，一年以内为期限措辞衔接公历期间内核、不静默折算天数。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否有条文所列情形之一", "是否从重处罚"] },
   fun oneOfStatutoryAggravationGrounds heavierPunishment => if oneOfStatutoryAggravationGrounds = .established then heavierPunishment else .undetermined⟩

/-- 违反治安管理行为人有下列情形之一，依照本法应当给予行政拘留处罚的，不执行行政拘留处罚 -/
@[legal_model] def art23NonExecutionOfDetentionGrounds : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 23) "1"
       "违反治安管理行为人有下列情形之一，依照本法应当给予行政拘留处罚的，不执行行政拘留处罚"
     methods := [.literal, .systematic]
     conclusion := "违反治安管理行为人有下列情形之一，依照本法应当给予行政拘留处罚的，不执行行政拘留处罚"
     scopeNote := "第23条第1款以依照本法应当给予行政拘留处罚且已满十四周岁不满十六周岁、已满十六周岁不满十八周岁初次违反治安管理、七十周岁以上、怀孕或者哺乳自己不满一周岁婴儿四类情形之一作门控，触发不执行行政拘留处罚；不执行不等于不予处罚，四类情形为开放列举由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否应当给予行政拘留处罚且有条文所列情形之一", "是否不执行行政拘留处罚"] },
   fun detentionOwedAndOneOfFourStatutoryGrounds nonExecutionOfAdministrativeDetention => if detentionOwedAndOneOfFourStatutoryGrounds = .established then nonExecutionOfAdministrativeDetention else .undetermined⟩

-- anti-false-negative-ok: 第23条第2款一年以内二次以上为公历年期间与次数门槛，衔接 CnLaw.Kernel.TimePeriod 的 PeriodSpec 与 computePeriodEnd 由外部核定；本声明仅核查不受前款限制的择一门控。
/-- 前款第一项、第二项、第三项规定的行为人违反治安管理情节严重、影响恶劣的，或者第一项、第三项规定的行为人在一年以内二次以上违反治安管理的，不受前款规定的限制 -/
@[legal_model] def art23ExceptionToNonExecutionLimitation : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 23) "2"
       "前款第一项、第二项、第三项规定的行为人违反治安管理情节严重、影响恶劣的，或者第一项、第三项规定的行为人在一年以内二次以上违反治安管理的，不受前款规定的限制"
     methods := [.literal, .systematic]
     conclusion := "前款第一项、第二项、第三项规定的行为人违反治安管理情节严重、影响恶劣的，或者第一项、第三项规定的行为人在一年以内二次以上违反治安管理的，不受前款规定的限制"
     scopeNote := "第23条第2款以前款第一项第二项第三项规定的行为人违反治安管理情节严重、影响恶劣，或者第一项第三项规定的行为人在一年以内二次以上违反治安管理作择一门控，触发不受前款规定的限制；情节严重影响恶劣与一年以内二次以上为开放概念与期限措辞由外部核定并衔接公历期间内核。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否情节严重、影响恶劣或者一年以内二次以上违反治安管理", "是否不受前款规定的限制"] },
   fun seriousAggravatingCircumstancesOrRepeatedViolation notSubjectToPrecedingParagraphLimitation => if seriousAggravatingCircumstancesOrRepeatedViolation = .established then notSubjectToPrecedingParagraphLimitation else .undetermined⟩

/-- 对依照本法第十二条规定不予处罚或者依照本法第二十三条规定不执行行政拘留处罚的未成年人，公安机关依照《中华人民共和国预防未成年人犯罪法》的规定采取相应矫治教育等措施 -/
@[legal_model] def art24JuvenileCorrectionalEducationReferral : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 24) "1"
       "对依照本法第十二条规定不予处罚或者依照本法第二十三条规定不执行行政拘留处罚的未成年人，公安机关依照《中华人民共和国预防未成年人犯罪法》的规定采取相应矫治教育等措施"
     methods := [.literal, .systematic]
     conclusion := "对依照本法第十二条规定不予处罚或者依照本法第二十三条规定不执行行政拘留处罚的未成年人，公安机关依照《中华人民共和国预防未成年人犯罪法》的规定采取相应矫治教育等措施"
     scopeNote := "第24条以依照本法第十二条规定不予处罚或者依照本法第二十三条规定不执行行政拘留处罚的未成年人作择一门控，触发公安机关依照预防未成年人犯罪法的规定采取相应矫治教育等措施的羁束义务；措施清单为转致由外部核定，不臆造具体措施。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否属第12条不予处罚或第23条不执行行政拘留处罚的未成年人", "是否依照预防未成年人犯罪法采取相应矫治教育等措施"] },
   fun juvenileNotPunishedUnderArt12OrDetentionNotExecutedUnderArt23 correctionalEducationMeasuresDuty => if juvenileNotPunishedUnderArt12OrDetentionNotExecutedUnderArt23 = .established then correctionalEducationMeasuresDuty else .undetermined⟩

-- anti-false-negative-ok: 第25条六个月以内为公历月期间，衔接 CnLaw.Kernel.TimePeriod 的 PeriodSpec 与 computePeriodEnd 由外部核定且不静默折算一百八十日；本声明仅核查不再处罚的触发要件。
/-- 违反治安管理行为在六个月以内没有被公安机关发现的，不再处罚 -/
@[legal_model] def art25SixMonthLimitationBar : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 25) "1"
       "违反治安管理行为在六个月以内没有被公安机关发现的，不再处罚。"
     methods := [.literal, .systematic]
     conclusion := "违反治安管理行为在六个月以内没有被公安机关发现的，不再处罚"
     scopeNote := "第25条第1款以违反治安管理行为在六个月以内没有被公安机关发现作门控，触发不再处罚；六个月为公历月期间，衔接 CnLaw.Kernel.TimePeriod 的 PeriodSpec 与 computePeriodEnd 由外部核定，不静默硬编码一百八十日、不以裸 Nat 表达日期；不再处罚不编码为行为不构成违反治安管理。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["违反治安管理行为是否在六个月以内没有被公安机关发现", "是否不再处罚"] },
   fun notDiscoveredWithinSixMonths noFurtherPunishment => if notDiscoveredWithinSixMonths = .established then noFurtherPunishment else .undetermined⟩

/-- 前款规定的期限，从违反治安管理行为发生之日起计算；违反治安管理行为有连续或者继续状态的，从行为终了之日起计算 -/
@[legal_model] def art25LimitationCommencement : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 25) "2"
       "前款规定的期限，从违反治安管理行为发生之日起计算；违反治安管理行为有连续或者继续状态的，从行为终了之日起计算。"
     methods := [.literal, .systematic]
     conclusion := "前款规定的期限，从违反治安管理行为发生之日起计算；违反治安管理行为有连续或者继续状态的，从行为终了之日起计算"
     scopeNote := "第25条第2款以违反治安管理行为发生或者有连续或者继续状态作门控，触发期限从行为发生之日起计算、有连续或者继续状态的从行为终了之日起计算的起算规则；两种起算为择一由外部核定，日期统一复用 CnLaw.Kernel.TimePeriod 的 Ymd 合法性校验、不以裸 Nat 表达。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否行为发生或者有连续、继续状态", "是否从行为发生之日或者行为终了之日起计算"] },
   fun violationOccurredOrContinuousState commencementFromOccurrenceOrTerminationDate => if violationOccurredOrContinuousState = .established then commencementFromOccurrenceOrTerminationDate else .undetermined⟩

-- anti-false-negative-ok: 第26条第1款五百元以下、一千元以下罚款与五日以上十日以下拘留为法定数值档次，金额与期限由外部核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查扰乱公共秩序行为处罚档次触发要件。
/-- 有下列行为之一的，处警告或者五百元以下罚款；情节较重的，处五日以上十日以下拘留，可以并处一千元以下罚款 -/
@[legal_model] def art26PublicOrderViolationPenaltyTiers : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 26) "1"
       "有下列行为之一的，处警告或者五百元以下罚款；情节较重的，处五日以上十日以下拘留，可以并处一千元以下罚款："
     methods := [.literal, .systematic]
     conclusion := "有下列行为之一的，处警告或者五百元以下罚款；情节较重的，处五日以上十日以下拘留，可以并处一千元以下罚款"
     scopeNote := "第26条第1款以扰乱单位秩序、公共场所秩序、公共交通工具秩序、非法拦截强登扒乘交通工具、破坏依法进行的选举秩序五类行为之一作门控，触发处警告或者五百元以下罚款、情节较重的处五日以上十日以下拘留可以并处一千元以下罚款；五类行为为开放列举由外部核定，金额与期限档次由外部核定并衔接公历期间内核，不静默折算天数或金额整数分。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否有条文所列扰乱公共秩序行为之一", "是否按基本档次或者情节较重档次处罚"] },
   fun oneOfPublicOrderDisruptionActs warningOrFineOrAggravatedDetentionWithFine => if oneOfPublicOrderDisruptionActs = .established then warningOrFineOrAggravatedDetentionWithFine else .undetermined⟩

-- anti-false-negative-ok: 第26条第2款十日以上十五日以下拘留与二千元以下罚款为法定数值档次，金额与期限由外部核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查聚众首要分子加重处罚触发要件。
/-- 聚众实施前款行为的，对首要分子处十日以上十五日以下拘留，可以并处二千元以下罚款 -/
@[legal_model] def art26RingLeaderAggravatedPenalty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 26) "2"
       "聚众实施前款行为的，对首要分子处十日以上十五日以下拘留，可以并处二千元以下罚款。"
     methods := [.literal, .systematic]
     conclusion := "聚众实施前款行为的，对首要分子处十日以上十五日以下拘留，可以并处二千元以下罚款"
     scopeNote := "第26条第2款以聚众实施前款行为作门控，触发对首要分子处十日以上十五日以下拘留、可以并处二千元以下罚款；首要分子认定与聚众为开放概念由外部核定，可以并处罚款为裁量授权不编码为羁束义务，期限与金额由外部核定并衔接公历期间内核。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否聚众实施前款行为", "是否对首要分子处拘留并可以并处罚款"] },
   fun crowdImplementationOfPrecedingActs ringLeaderDetentionWithOptionalFine => if crowdImplementationOfPrecedingActs = .established then ringLeaderDetentionWithOptionalFine else .undetermined⟩

theorem art3_non_criminal_public_security_sanction_states :
    art3NonCriminalPublicSecuritySanction.expected .established .established = .established ∧
    art3NonCriminalPublicSecuritySanction.expected .established .negated = .negated ∧
    art3NonCriminalPublicSecuritySanction.expected .established .undetermined = .undetermined := by decide

theorem art3_non_criminal_public_security_sanction_established_iff (socialHarmAndNotCriminalPunishable : FactStatus) (publicSecuritySanctionUnderThisLaw : FactStatus) :
    art3NonCriminalPublicSecuritySanction.expected socialHarmAndNotCriminalPunishable publicSecuritySanctionUnderThisLaw = .established ↔ (socialHarmAndNotCriminalPunishable = .established ∧ publicSecuritySanctionUnderThisLaw = .established) := by
  cases socialHarmAndNotCriminalPunishable <;> cases publicSecuritySanctionUnderThisLaw <;> decide

theorem art3_non_criminal_public_security_sanction_negated_iff (socialHarmAndNotCriminalPunishable : FactStatus) (publicSecuritySanctionUnderThisLaw : FactStatus) :
    art3NonCriminalPublicSecuritySanction.expected socialHarmAndNotCriminalPunishable publicSecuritySanctionUnderThisLaw = .negated ↔ (socialHarmAndNotCriminalPunishable = .established ∧ publicSecuritySanctionUnderThisLaw = .negated) := by
  cases socialHarmAndNotCriminalPunishable <;> cases publicSecuritySanctionUnderThisLaw <;> decide

theorem art3_non_criminal_public_security_sanction_gate_undetermined_witness :
    art3NonCriminalPublicSecuritySanction.expected .undetermined .established = .undetermined := by decide

theorem art3_non_criminal_public_security_sanction_provision_article : art3NonCriminalPublicSecuritySanction.provision.article = .ordinary 3 := by decide

theorem art4_procedure_referral_to_penalty_and_coercion_laws_states :
    art4ProcedureReferralToPenaltyAndCoercionLaws.expected .established .negated .established = .established ∧
    art4ProcedureReferralToPenaltyAndCoercionLaws.expected .established .negated .negated = .negated ∧
    art4ProcedureReferralToPenaltyAndCoercionLaws.expected .established .established .established = .undetermined ∧
    art4ProcedureReferralToPenaltyAndCoercionLaws.expected .established .established .undetermined = .undetermined := by decide

theorem art4_procedure_referral_to_penalty_and_coercion_laws_established_iff (publicSecurityPunishmentProcedureCase : FactStatus) (thisLawProvides : FactStatus) (referralToAdministrativePenaltyAndCoercionLaws : FactStatus) :
    art4ProcedureReferralToPenaltyAndCoercionLaws.expected publicSecurityPunishmentProcedureCase thisLawProvides referralToAdministrativePenaltyAndCoercionLaws = .established ↔ ((publicSecurityPunishmentProcedureCase = .established ∧ thisLawProvides = .negated) ∧ referralToAdministrativePenaltyAndCoercionLaws = .established) := by
  cases publicSecurityPunishmentProcedureCase <;> cases thisLawProvides <;> cases referralToAdministrativePenaltyAndCoercionLaws <;> decide

theorem art4_procedure_referral_to_penalty_and_coercion_laws_negated_iff (publicSecurityPunishmentProcedureCase : FactStatus) (thisLawProvides : FactStatus) (referralToAdministrativePenaltyAndCoercionLaws : FactStatus) :
    art4ProcedureReferralToPenaltyAndCoercionLaws.expected publicSecurityPunishmentProcedureCase thisLawProvides referralToAdministrativePenaltyAndCoercionLaws = .negated ↔ ((publicSecurityPunishmentProcedureCase = .established ∧ thisLawProvides = .negated) ∧ referralToAdministrativePenaltyAndCoercionLaws = .negated) := by
  cases publicSecurityPunishmentProcedureCase <;> cases thisLawProvides <;> cases referralToAdministrativePenaltyAndCoercionLaws <;> decide

theorem art4_procedure_referral_to_penalty_and_coercion_laws_gate_undetermined_witness :
    art4ProcedureReferralToPenaltyAndCoercionLaws.expected .undetermined .established .established = .undetermined ∧
    art4ProcedureReferralToPenaltyAndCoercionLaws.expected .established .undetermined .established = .undetermined ∧
    art4ProcedureReferralToPenaltyAndCoercionLaws.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art4_procedure_referral_to_penalty_and_coercion_laws_provision_article : art4ProcedureReferralToPenaltyAndCoercionLaws.provision.article = .ordinary 4 := by decide

theorem art5_territorial_application_states :
    art5TerritorialApplication.expected .established .negated .established = .established ∧
    art5TerritorialApplication.expected .established .negated .negated = .negated ∧
    art5TerritorialApplication.expected .established .established .established = .undetermined ∧
    art5TerritorialApplication.expected .established .established .undetermined = .undetermined := by decide

theorem art5_territorial_application_established_iff (violationWithinPrcTerritory : FactStatus) (specialProvisionByLaw : FactStatus) (applicationOfThisLaw : FactStatus) :
    art5TerritorialApplication.expected violationWithinPrcTerritory specialProvisionByLaw applicationOfThisLaw = .established ↔ ((violationWithinPrcTerritory = .established ∧ specialProvisionByLaw = .negated) ∧ applicationOfThisLaw = .established) := by
  cases violationWithinPrcTerritory <;> cases specialProvisionByLaw <;> cases applicationOfThisLaw <;> decide

theorem art5_territorial_application_negated_iff (violationWithinPrcTerritory : FactStatus) (specialProvisionByLaw : FactStatus) (applicationOfThisLaw : FactStatus) :
    art5TerritorialApplication.expected violationWithinPrcTerritory specialProvisionByLaw applicationOfThisLaw = .negated ↔ ((violationWithinPrcTerritory = .established ∧ specialProvisionByLaw = .negated) ∧ applicationOfThisLaw = .negated) := by
  cases violationWithinPrcTerritory <;> cases specialProvisionByLaw <;> cases applicationOfThisLaw <;> decide

theorem art5_territorial_application_gate_undetermined_witness :
    art5TerritorialApplication.expected .established .undetermined .established = .undetermined ∧
    art5TerritorialApplication.expected .undetermined .established .established = .undetermined ∧
    art5TerritorialApplication.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art5_territorial_application_provision_article : art5TerritorialApplication.provision.article = .ordinary 5 := by decide

theorem art5_application_on_prc_ships_and_aircraft_states :
    art5ApplicationOnPrcShipsAndAircraft.expected .established .negated .established = .established ∧
    art5ApplicationOnPrcShipsAndAircraft.expected .established .negated .negated = .negated ∧
    art5ApplicationOnPrcShipsAndAircraft.expected .established .established .established = .undetermined ∧
    art5ApplicationOnPrcShipsAndAircraft.expected .established .established .undetermined = .undetermined := by decide

theorem art5_application_on_prc_ships_and_aircraft_established_iff (violationOnPrcShipOrAircraft : FactStatus) (specialProvisionByLaw : FactStatus) (applicationOfThisLaw : FactStatus) :
    art5ApplicationOnPrcShipsAndAircraft.expected violationOnPrcShipOrAircraft specialProvisionByLaw applicationOfThisLaw = .established ↔ ((violationOnPrcShipOrAircraft = .established ∧ specialProvisionByLaw = .negated) ∧ applicationOfThisLaw = .established) := by
  cases violationOnPrcShipOrAircraft <;> cases specialProvisionByLaw <;> cases applicationOfThisLaw <;> decide

theorem art5_application_on_prc_ships_and_aircraft_negated_iff (violationOnPrcShipOrAircraft : FactStatus) (specialProvisionByLaw : FactStatus) (applicationOfThisLaw : FactStatus) :
    art5ApplicationOnPrcShipsAndAircraft.expected violationOnPrcShipOrAircraft specialProvisionByLaw applicationOfThisLaw = .negated ↔ ((violationOnPrcShipOrAircraft = .established ∧ specialProvisionByLaw = .negated) ∧ applicationOfThisLaw = .negated) := by
  cases violationOnPrcShipOrAircraft <;> cases specialProvisionByLaw <;> cases applicationOfThisLaw <;> decide

theorem art5_application_on_prc_ships_and_aircraft_gate_undetermined_witness :
    art5ApplicationOnPrcShipsAndAircraft.expected .established .undetermined .established = .undetermined ∧
    art5ApplicationOnPrcShipsAndAircraft.expected .undetermined .established .established = .undetermined ∧
    art5ApplicationOnPrcShipsAndAircraft.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art5_application_on_prc_ships_and_aircraft_provision_article : art5ApplicationOnPrcShipsAndAircraft.provision.article = .ordinary 5 := by decide

theorem art5_treaty_jurisdiction_on_foreign_ships_and_aircraft_states :
    art5TreatyJurisdictionOnForeignShipsAndAircraft.expected .established .established .established = .established ∧
    art5TreatyJurisdictionOnForeignShipsAndAircraft.expected .established .established .negated = .negated ∧
    art5TreatyJurisdictionOnForeignShipsAndAircraft.expected .established .established .undetermined = .undetermined := by decide

theorem art5_treaty_jurisdiction_on_foreign_ships_and_aircraft_established_iff (violationOnForeignShipOrAircraft : FactStatus) (treatyBasedPrcJurisdiction : FactStatus) (applicationOfThisLaw : FactStatus) :
    art5TreatyJurisdictionOnForeignShipsAndAircraft.expected violationOnForeignShipOrAircraft treatyBasedPrcJurisdiction applicationOfThisLaw = .established ↔ ((violationOnForeignShipOrAircraft = .established ∧ treatyBasedPrcJurisdiction = .established) ∧ applicationOfThisLaw = .established) := by
  cases violationOnForeignShipOrAircraft <;> cases treatyBasedPrcJurisdiction <;> cases applicationOfThisLaw <;> decide

theorem art5_treaty_jurisdiction_on_foreign_ships_and_aircraft_negated_iff (violationOnForeignShipOrAircraft : FactStatus) (treatyBasedPrcJurisdiction : FactStatus) (applicationOfThisLaw : FactStatus) :
    art5TreatyJurisdictionOnForeignShipsAndAircraft.expected violationOnForeignShipOrAircraft treatyBasedPrcJurisdiction applicationOfThisLaw = .negated ↔ ((violationOnForeignShipOrAircraft = .established ∧ treatyBasedPrcJurisdiction = .established) ∧ applicationOfThisLaw = .negated) := by
  cases violationOnForeignShipOrAircraft <;> cases treatyBasedPrcJurisdiction <;> cases applicationOfThisLaw <;> decide

theorem art5_treaty_jurisdiction_on_foreign_ships_and_aircraft_gate_undetermined_witness :
    art5TreatyJurisdictionOnForeignShipsAndAircraft.expected .established .undetermined .established = .undetermined ∧
    art5TreatyJurisdictionOnForeignShipsAndAircraft.expected .undetermined .established .established = .undetermined ∧
    art5TreatyJurisdictionOnForeignShipsAndAircraft.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art5_treaty_jurisdiction_on_foreign_ships_and_aircraft_provision_article : art5TreatyJurisdictionOnForeignShipsAndAircraft.provision.article = .ordinary 5 := by decide

theorem art6_fact_basis_and_proportionality_states :
    art6FactBasisAndProportionality.expected .established .established = .established ∧
    art6FactBasisAndProportionality.expected .established .negated = .negated ∧
    art6FactBasisAndProportionality.expected .established .undetermined = .undetermined := by decide

theorem art6_fact_basis_and_proportionality_established_iff (publicSecurityPunishmentCase : FactStatus) (factBasisAndProportionalityDuty : FactStatus) :
    art6FactBasisAndProportionality.expected publicSecurityPunishmentCase factBasisAndProportionalityDuty = .established ↔ (publicSecurityPunishmentCase = .established ∧ factBasisAndProportionalityDuty = .established) := by
  cases publicSecurityPunishmentCase <;> cases factBasisAndProportionalityDuty <;> decide

theorem art6_fact_basis_and_proportionality_negated_iff (publicSecurityPunishmentCase : FactStatus) (factBasisAndProportionalityDuty : FactStatus) :
    art6FactBasisAndProportionality.expected publicSecurityPunishmentCase factBasisAndProportionalityDuty = .negated ↔ (publicSecurityPunishmentCase = .established ∧ factBasisAndProportionalityDuty = .negated) := by
  cases publicSecurityPunishmentCase <;> cases factBasisAndProportionalityDuty <;> decide

theorem art6_fact_basis_and_proportionality_gate_undetermined_witness :
    art6FactBasisAndProportionality.expected .undetermined .established = .undetermined := by decide

theorem art6_fact_basis_and_proportionality_provision_article : art6FactBasisAndProportionality.provision.article = .ordinary 6 := by decide

theorem art6_open_fair_and_human_rights_duty_states :
    art6OpenFairAndHumanRightsDuty.expected .established .established = .established ∧
    art6OpenFairAndHumanRightsDuty.expected .established .negated = .negated ∧
    art6OpenFairAndHumanRightsDuty.expected .established .undetermined = .undetermined := by decide

theorem art6_open_fair_and_human_rights_duty_established_iff (publicSecurityPunishmentCase : FactStatus) (openFairHumanRightsAndDignityDuty : FactStatus) :
    art6OpenFairAndHumanRightsDuty.expected publicSecurityPunishmentCase openFairHumanRightsAndDignityDuty = .established ↔ (publicSecurityPunishmentCase = .established ∧ openFairHumanRightsAndDignityDuty = .established) := by
  cases publicSecurityPunishmentCase <;> cases openFairHumanRightsAndDignityDuty <;> decide

theorem art6_open_fair_and_human_rights_duty_negated_iff (publicSecurityPunishmentCase : FactStatus) (openFairHumanRightsAndDignityDuty : FactStatus) :
    art6OpenFairAndHumanRightsDuty.expected publicSecurityPunishmentCase openFairHumanRightsAndDignityDuty = .negated ↔ (publicSecurityPunishmentCase = .established ∧ openFairHumanRightsAndDignityDuty = .negated) := by
  cases publicSecurityPunishmentCase <;> cases openFairHumanRightsAndDignityDuty <;> decide

theorem art6_open_fair_and_human_rights_duty_gate_undetermined_witness :
    art6OpenFairAndHumanRightsDuty.expected .undetermined .established = .undetermined := by decide

theorem art6_open_fair_and_human_rights_duty_provision_article : art6OpenFairAndHumanRightsDuty.provision.article = .ordinary 6 := by decide

theorem art6_education_and_punishment_combination_states :
    art6EducationAndPunishmentCombination.expected .established .established = .established ∧
    art6EducationAndPunishmentCombination.expected .established .negated = .negated ∧
    art6EducationAndPunishmentCombination.expected .established .undetermined = .undetermined := by decide

theorem art6_education_and_punishment_combination_established_iff (handlingPublicSecurityCase : FactStatus) (educationAndPunishmentCombinationDuty : FactStatus) :
    art6EducationAndPunishmentCombination.expected handlingPublicSecurityCase educationAndPunishmentCombinationDuty = .established ↔ (handlingPublicSecurityCase = .established ∧ educationAndPunishmentCombinationDuty = .established) := by
  cases handlingPublicSecurityCase <;> cases educationAndPunishmentCombinationDuty <;> decide

theorem art6_education_and_punishment_combination_negated_iff (handlingPublicSecurityCase : FactStatus) (educationAndPunishmentCombinationDuty : FactStatus) :
    art6EducationAndPunishmentCombination.expected handlingPublicSecurityCase educationAndPunishmentCombinationDuty = .negated ↔ (handlingPublicSecurityCase = .established ∧ educationAndPunishmentCombinationDuty = .negated) := by
  cases handlingPublicSecurityCase <;> cases educationAndPunishmentCombinationDuty <;> decide

theorem art6_education_and_punishment_combination_gate_undetermined_witness :
    art6EducationAndPunishmentCombination.expected .undetermined .established = .undetermined := by decide

theorem art6_education_and_punishment_combination_provision_article : art6EducationAndPunishmentCombination.provision.article = .ordinary 6 := by decide

theorem art7_state_council_public_security_authority_states :
    art7StateCouncilPublicSecurityAuthority.expected .established .established = .established ∧
    art7StateCouncilPublicSecurityAuthority.expected .established .negated = .negated ∧
    art7StateCouncilPublicSecurityAuthority.expected .established .undetermined = .undetermined := by decide

theorem art7_state_council_public_security_authority_established_iff (stateCouncilPublicSecurityDepartmentCase : FactStatus) (nationwidePublicSecurityAdministrationPower : FactStatus) :
    art7StateCouncilPublicSecurityAuthority.expected stateCouncilPublicSecurityDepartmentCase nationwidePublicSecurityAdministrationPower = .established ↔ (stateCouncilPublicSecurityDepartmentCase = .established ∧ nationwidePublicSecurityAdministrationPower = .established) := by
  cases stateCouncilPublicSecurityDepartmentCase <;> cases nationwidePublicSecurityAdministrationPower <;> decide

theorem art7_state_council_public_security_authority_negated_iff (stateCouncilPublicSecurityDepartmentCase : FactStatus) (nationwidePublicSecurityAdministrationPower : FactStatus) :
    art7StateCouncilPublicSecurityAuthority.expected stateCouncilPublicSecurityDepartmentCase nationwidePublicSecurityAdministrationPower = .negated ↔ (stateCouncilPublicSecurityDepartmentCase = .established ∧ nationwidePublicSecurityAdministrationPower = .negated) := by
  cases stateCouncilPublicSecurityDepartmentCase <;> cases nationwidePublicSecurityAdministrationPower <;> decide

theorem art7_state_council_public_security_authority_gate_undetermined_witness :
    art7StateCouncilPublicSecurityAuthority.expected .undetermined .established = .undetermined := by decide

theorem art7_state_council_public_security_authority_provision_article : art7StateCouncilPublicSecurityAuthority.provision.article = .ordinary 7 := by decide

theorem art7_local_public_security_authority_states :
    art7LocalPublicSecurityAuthority.expected .established .established = .established ∧
    art7LocalPublicSecurityAuthority.expected .established .negated = .negated ∧
    art7LocalPublicSecurityAuthority.expected .established .undetermined = .undetermined := by decide

theorem art7_local_public_security_authority_established_iff (countyLevelLocalPublicSecurityOrganCase : FactStatus) (localPublicSecurityAdministrationPower : FactStatus) :
    art7LocalPublicSecurityAuthority.expected countyLevelLocalPublicSecurityOrganCase localPublicSecurityAdministrationPower = .established ↔ (countyLevelLocalPublicSecurityOrganCase = .established ∧ localPublicSecurityAdministrationPower = .established) := by
  cases countyLevelLocalPublicSecurityOrganCase <;> cases localPublicSecurityAdministrationPower <;> decide

theorem art7_local_public_security_authority_negated_iff (countyLevelLocalPublicSecurityOrganCase : FactStatus) (localPublicSecurityAdministrationPower : FactStatus) :
    art7LocalPublicSecurityAuthority.expected countyLevelLocalPublicSecurityOrganCase localPublicSecurityAdministrationPower = .negated ↔ (countyLevelLocalPublicSecurityOrganCase = .established ∧ localPublicSecurityAdministrationPower = .negated) := by
  cases countyLevelLocalPublicSecurityOrganCase <;> cases localPublicSecurityAdministrationPower <;> decide

theorem art7_local_public_security_authority_gate_undetermined_witness :
    art7LocalPublicSecurityAuthority.expected .undetermined .established = .undetermined := by decide

theorem art7_local_public_security_authority_provision_article : art7LocalPublicSecurityAuthority.provision.article = .ordinary 7 := by decide

theorem art7_jurisdiction_rule_delegation_states :
    art7JurisdictionRuleDelegation.expected .established .established = .established ∧
    art7JurisdictionRuleDelegation.expected .established .negated = .negated ∧
    art7JurisdictionRuleDelegation.expected .established .undetermined = .undetermined := by decide

theorem art7_jurisdiction_rule_delegation_established_iff (publicSecurityCaseJurisdictionRule : FactStatus) (stateCouncilPublicSecurityDepartmentPrescribes : FactStatus) :
    art7JurisdictionRuleDelegation.expected publicSecurityCaseJurisdictionRule stateCouncilPublicSecurityDepartmentPrescribes = .established ↔ (publicSecurityCaseJurisdictionRule = .established ∧ stateCouncilPublicSecurityDepartmentPrescribes = .established) := by
  cases publicSecurityCaseJurisdictionRule <;> cases stateCouncilPublicSecurityDepartmentPrescribes <;> decide

theorem art7_jurisdiction_rule_delegation_negated_iff (publicSecurityCaseJurisdictionRule : FactStatus) (stateCouncilPublicSecurityDepartmentPrescribes : FactStatus) :
    art7JurisdictionRuleDelegation.expected publicSecurityCaseJurisdictionRule stateCouncilPublicSecurityDepartmentPrescribes = .negated ↔ (publicSecurityCaseJurisdictionRule = .established ∧ stateCouncilPublicSecurityDepartmentPrescribes = .negated) := by
  cases publicSecurityCaseJurisdictionRule <;> cases stateCouncilPublicSecurityDepartmentPrescribes <;> decide

theorem art7_jurisdiction_rule_delegation_gate_undetermined_witness :
    art7JurisdictionRuleDelegation.expected .undetermined .established = .undetermined := by decide

theorem art7_jurisdiction_rule_delegation_provision_article : art7JurisdictionRuleDelegation.provision.article = .ordinary 7 := by decide

theorem art8_civil_liability_alongside_punishment_states :
    art8CivilLiabilityAlongsidePunishment.expected .established .established = .established ∧
    art8CivilLiabilityAlongsidePunishment.expected .established .negated = .negated ∧
    art8CivilLiabilityAlongsidePunishment.expected .established .undetermined = .undetermined := by decide

theorem art8_civil_liability_alongside_punishment_established_iff (violationCausingDamageToOthers : FactStatus) (civilLiabilityOfActorOrGuardian : FactStatus) :
    art8CivilLiabilityAlongsidePunishment.expected violationCausingDamageToOthers civilLiabilityOfActorOrGuardian = .established ↔ (violationCausingDamageToOthers = .established ∧ civilLiabilityOfActorOrGuardian = .established) := by
  cases violationCausingDamageToOthers <;> cases civilLiabilityOfActorOrGuardian <;> decide

theorem art8_civil_liability_alongside_punishment_negated_iff (violationCausingDamageToOthers : FactStatus) (civilLiabilityOfActorOrGuardian : FactStatus) :
    art8CivilLiabilityAlongsidePunishment.expected violationCausingDamageToOthers civilLiabilityOfActorOrGuardian = .negated ↔ (violationCausingDamageToOthers = .established ∧ civilLiabilityOfActorOrGuardian = .negated) := by
  cases violationCausingDamageToOthers <;> cases civilLiabilityOfActorOrGuardian <;> decide

theorem art8_civil_liability_alongside_punishment_gate_undetermined_witness :
    art8CivilLiabilityAlongsidePunishment.expected .undetermined .established = .undetermined := by decide

theorem art8_civil_liability_alongside_punishment_provision_article : art8CivilLiabilityAlongsidePunishment.provision.article = .ordinary 8 := by decide

theorem art8_no_substitution_for_criminal_liability_bar_states :
    art8NoSubstitutionForCriminalLiabilityBar.expected .established .established = .established ∧
    art8NoSubstitutionForCriminalLiabilityBar.expected .established .negated = .negated ∧
    art8NoSubstitutionForCriminalLiabilityBar.expected .established .undetermined = .undetermined := by decide

theorem art8_no_substitution_for_criminal_liability_bar_established_iff (constitutesCrimeAndCriminalLiabilityOwed : FactStatus) (noPublicSecurityPunishmentSubstituteBar : FactStatus) :
    art8NoSubstitutionForCriminalLiabilityBar.expected constitutesCrimeAndCriminalLiabilityOwed noPublicSecurityPunishmentSubstituteBar = .established ↔ (constitutesCrimeAndCriminalLiabilityOwed = .established ∧ noPublicSecurityPunishmentSubstituteBar = .established) := by
  cases constitutesCrimeAndCriminalLiabilityOwed <;> cases noPublicSecurityPunishmentSubstituteBar <;> decide

theorem art8_no_substitution_for_criminal_liability_bar_negated_iff (constitutesCrimeAndCriminalLiabilityOwed : FactStatus) (noPublicSecurityPunishmentSubstituteBar : FactStatus) :
    art8NoSubstitutionForCriminalLiabilityBar.expected constitutesCrimeAndCriminalLiabilityOwed noPublicSecurityPunishmentSubstituteBar = .negated ↔ (constitutesCrimeAndCriminalLiabilityOwed = .established ∧ noPublicSecurityPunishmentSubstituteBar = .negated) := by
  cases constitutesCrimeAndCriminalLiabilityOwed <;> cases noPublicSecurityPunishmentSubstituteBar <;> decide

theorem art8_no_substitution_for_criminal_liability_bar_gate_undetermined_witness :
    art8NoSubstitutionForCriminalLiabilityBar.expected .undetermined .established = .undetermined := by decide

theorem art8_no_substitution_for_criminal_liability_bar_provision_article : art8NoSubstitutionForCriminalLiabilityBar.provision.article = .ordinary 8 := by decide

theorem art9_mediation_permission_for_minor_disputes_states :
    art9MediationPermissionForMinorDisputes.expected .established .established .established = .established ∧
    art9MediationPermissionForMinorDisputes.expected .established .established .negated = .negated ∧
    art9MediationPermissionForMinorDisputes.expected .established .established .undetermined = .undetermined := by decide

theorem art9_mediation_permission_for_minor_disputes_established_iff (minorDisputeCausedViolation : FactStatus) (lightCircumstances : FactStatus) (policeMediationPermission : FactStatus) :
    art9MediationPermissionForMinorDisputes.expected minorDisputeCausedViolation lightCircumstances policeMediationPermission = .established ↔ ((minorDisputeCausedViolation = .established ∧ lightCircumstances = .established) ∧ policeMediationPermission = .established) := by
  cases minorDisputeCausedViolation <;> cases lightCircumstances <;> cases policeMediationPermission <;> decide

theorem art9_mediation_permission_for_minor_disputes_negated_iff (minorDisputeCausedViolation : FactStatus) (lightCircumstances : FactStatus) (policeMediationPermission : FactStatus) :
    art9MediationPermissionForMinorDisputes.expected minorDisputeCausedViolation lightCircumstances policeMediationPermission = .negated ↔ ((minorDisputeCausedViolation = .established ∧ lightCircumstances = .established) ∧ policeMediationPermission = .negated) := by
  cases minorDisputeCausedViolation <;> cases lightCircumstances <;> cases policeMediationPermission <;> decide

theorem art9_mediation_permission_for_minor_disputes_gate_undetermined_witness :
    art9MediationPermissionForMinorDisputes.expected .established .undetermined .established = .undetermined ∧
    art9MediationPermissionForMinorDisputes.expected .undetermined .established .established = .undetermined ∧
    art9MediationPermissionForMinorDisputes.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art9_mediation_permission_for_minor_disputes_provision_article : art9MediationPermissionForMinorDisputes.provision.article = .ordinary 9 := by decide

theorem art9_mediation_principles_duty_states :
    art9MediationPrinciplesDuty.expected .established .established = .established ∧
    art9MediationPrinciplesDuty.expected .established .negated = .negated ∧
    art9MediationPrinciplesDuty.expected .established .undetermined = .undetermined := by decide

theorem art9_mediation_principles_duty_established_iff (mediatingPublicSecurityCase : FactStatus) (lawfulFairVoluntaryTimelyPrinciplesDuty : FactStatus) :
    art9MediationPrinciplesDuty.expected mediatingPublicSecurityCase lawfulFairVoluntaryTimelyPrinciplesDuty = .established ↔ (mediatingPublicSecurityCase = .established ∧ lawfulFairVoluntaryTimelyPrinciplesDuty = .established) := by
  cases mediatingPublicSecurityCase <;> cases lawfulFairVoluntaryTimelyPrinciplesDuty <;> decide

theorem art9_mediation_principles_duty_negated_iff (mediatingPublicSecurityCase : FactStatus) (lawfulFairVoluntaryTimelyPrinciplesDuty : FactStatus) :
    art9MediationPrinciplesDuty.expected mediatingPublicSecurityCase lawfulFairVoluntaryTimelyPrinciplesDuty = .negated ↔ (mediatingPublicSecurityCase = .established ∧ lawfulFairVoluntaryTimelyPrinciplesDuty = .negated) := by
  cases mediatingPublicSecurityCase <;> cases lawfulFairVoluntaryTimelyPrinciplesDuty <;> decide

theorem art9_mediation_principles_duty_gate_undetermined_witness :
    art9MediationPrinciplesDuty.expected .undetermined .established = .undetermined := by decide

theorem art9_mediation_principles_duty_provision_article : art9MediationPrinciplesDuty.provision.article = .ordinary 9 := by decide

theorem art9_agreement_exemption_from_punishment_states :
    art9AgreementExemptionFromPunishment.expected .established .established = .established ∧
    art9AgreementExemptionFromPunishment.expected .established .negated = .negated ∧
    art9AgreementExemptionFromPunishment.expected .established .undetermined = .undetermined := by decide

theorem art9_agreement_exemption_from_punishment_established_iff (agreementReachedUnderPoliceMediation : FactStatus) (noPunishmentExemption : FactStatus) :
    art9AgreementExemptionFromPunishment.expected agreementReachedUnderPoliceMediation noPunishmentExemption = .established ↔ (agreementReachedUnderPoliceMediation = .established ∧ noPunishmentExemption = .established) := by
  cases agreementReachedUnderPoliceMediation <;> cases noPunishmentExemption <;> decide

theorem art9_agreement_exemption_from_punishment_negated_iff (agreementReachedUnderPoliceMediation : FactStatus) (noPunishmentExemption : FactStatus) :
    art9AgreementExemptionFromPunishment.expected agreementReachedUnderPoliceMediation noPunishmentExemption = .negated ↔ (agreementReachedUnderPoliceMediation = .established ∧ noPunishmentExemption = .negated) := by
  cases agreementReachedUnderPoliceMediation <;> cases noPunishmentExemption <;> decide

theorem art9_agreement_exemption_from_punishment_gate_undetermined_witness :
    art9AgreementExemptionFromPunishment.expected .undetermined .established = .undetermined := by decide

theorem art9_agreement_exemption_from_punishment_provision_article : art9AgreementExemptionFromPunishment.provision.article = .ordinary 9 := by decide

theorem art9_failed_mediation_handling_and_civil_suit_notice_states :
    art9FailedMediationHandlingAndCivilSuitNotice.expected .established .established = .established ∧
    art9FailedMediationHandlingAndCivilSuitNotice.expected .established .negated = .negated ∧
    art9FailedMediationHandlingAndCivilSuitNotice.expected .established .undetermined = .undetermined := by decide

theorem art9_failed_mediation_handling_and_civil_suit_notice_established_iff (noAgreementOrNonPerformance : FactStatus) (handlingAndCivilSuitNoticeDuty : FactStatus) :
    art9FailedMediationHandlingAndCivilSuitNotice.expected noAgreementOrNonPerformance handlingAndCivilSuitNoticeDuty = .established ↔ (noAgreementOrNonPerformance = .established ∧ handlingAndCivilSuitNoticeDuty = .established) := by
  cases noAgreementOrNonPerformance <;> cases handlingAndCivilSuitNoticeDuty <;> decide

theorem art9_failed_mediation_handling_and_civil_suit_notice_negated_iff (noAgreementOrNonPerformance : FactStatus) (handlingAndCivilSuitNoticeDuty : FactStatus) :
    art9FailedMediationHandlingAndCivilSuitNotice.expected noAgreementOrNonPerformance handlingAndCivilSuitNoticeDuty = .negated ↔ (noAgreementOrNonPerformance = .established ∧ handlingAndCivilSuitNoticeDuty = .negated) := by
  cases noAgreementOrNonPerformance <;> cases handlingAndCivilSuitNoticeDuty <;> decide

theorem art9_failed_mediation_handling_and_civil_suit_notice_gate_undetermined_witness :
    art9FailedMediationHandlingAndCivilSuitNotice.expected .undetermined .established = .undetermined := by decide

theorem art9_failed_mediation_handling_and_civil_suit_notice_provision_article : art9FailedMediationHandlingAndCivilSuitNotice.provision.article = .ordinary 9 := by decide

theorem art9_private_settlement_approval_exemption_states :
    art9PrivateSettlementApprovalExemption.expected .established .established .established .established = .established ∧
    art9PrivateSettlementApprovalExemption.expected .established .established .established .negated = .negated ∧
    art9PrivateSettlementApprovalExemption.expected .established .established .established .undetermined = .undetermined := by decide

theorem art9_private_settlement_approval_exemption_established_iff (withinFirstParagraphMediationScope : FactStatus) (settlementOrPeoplesMediationPerformed : FactStatus) (writtenApplicationApprovedByPolice : FactStatus) (noPunishmentExemption : FactStatus) :
    art9PrivateSettlementApprovalExemption.expected withinFirstParagraphMediationScope settlementOrPeoplesMediationPerformed writtenApplicationApprovedByPolice noPunishmentExemption = .established ↔ (((withinFirstParagraphMediationScope = .established ∧ settlementOrPeoplesMediationPerformed = .established) ∧ writtenApplicationApprovedByPolice = .established) ∧ noPunishmentExemption = .established) := by
  cases withinFirstParagraphMediationScope <;> cases settlementOrPeoplesMediationPerformed <;> cases writtenApplicationApprovedByPolice <;> cases noPunishmentExemption <;> decide

theorem art9_private_settlement_approval_exemption_gate_undetermined_witness :
    art9PrivateSettlementApprovalExemption.expected .established .undetermined .established .established = .undetermined ∧
    art9PrivateSettlementApprovalExemption.expected .undetermined .established .established .established = .undetermined ∧
    art9PrivateSettlementApprovalExemption.expected .established .established .undetermined .established = .undetermined ∧
    art9PrivateSettlementApprovalExemption.expected .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art9_private_settlement_approval_exemption_provision_article : art9PrivateSettlementApprovalExemption.provision.article = .ordinary 9 := by decide

theorem art10_penalty_categories_definition_states :
    art10PenaltyCategoriesDefinition.expected .established .established = .established ∧
    art10PenaltyCategoriesDefinition.expected .established .negated = .negated ∧
    art10PenaltyCategoriesDefinition.expected .established .undetermined = .undetermined := by decide

theorem art10_penalty_categories_definition_established_iff (publicSecurityPunishmentCategoriesCase : FactStatus) (fourStatutoryCategoriesDefinition : FactStatus) :
    art10PenaltyCategoriesDefinition.expected publicSecurityPunishmentCategoriesCase fourStatutoryCategoriesDefinition = .established ↔ (publicSecurityPunishmentCategoriesCase = .established ∧ fourStatutoryCategoriesDefinition = .established) := by
  cases publicSecurityPunishmentCategoriesCase <;> cases fourStatutoryCategoriesDefinition <;> decide

theorem art10_penalty_categories_definition_negated_iff (publicSecurityPunishmentCategoriesCase : FactStatus) (fourStatutoryCategoriesDefinition : FactStatus) :
    art10PenaltyCategoriesDefinition.expected publicSecurityPunishmentCategoriesCase fourStatutoryCategoriesDefinition = .negated ↔ (publicSecurityPunishmentCategoriesCase = .established ∧ fourStatutoryCategoriesDefinition = .negated) := by
  cases publicSecurityPunishmentCategoriesCase <;> cases fourStatutoryCategoriesDefinition <;> decide

theorem art10_penalty_categories_definition_gate_undetermined_witness :
    art10PenaltyCategoriesDefinition.expected .undetermined .established = .undetermined := by decide

theorem art10_penalty_categories_definition_provision_article : art10PenaltyCategoriesDefinition.provision.article = .ordinary 10 := by decide

theorem art10_additional_exit_or_deportation_permission_states :
    art10AdditionalExitOrDeportationPermission.expected .established .established = .established ∧
    art10AdditionalExitOrDeportationPermission.expected .established .negated = .negated ∧
    art10AdditionalExitOrDeportationPermission.expected .established .undetermined = .undetermined := by decide

theorem art10_additional_exit_or_deportation_permission_established_iff (foreignNationalViolatingPublicSecurity : FactStatus) (additionalTimeLimitedExitOrDeportationPermission : FactStatus) :
    art10AdditionalExitOrDeportationPermission.expected foreignNationalViolatingPublicSecurity additionalTimeLimitedExitOrDeportationPermission = .established ↔ (foreignNationalViolatingPublicSecurity = .established ∧ additionalTimeLimitedExitOrDeportationPermission = .established) := by
  cases foreignNationalViolatingPublicSecurity <;> cases additionalTimeLimitedExitOrDeportationPermission <;> decide

theorem art10_additional_exit_or_deportation_permission_negated_iff (foreignNationalViolatingPublicSecurity : FactStatus) (additionalTimeLimitedExitOrDeportationPermission : FactStatus) :
    art10AdditionalExitOrDeportationPermission.expected foreignNationalViolatingPublicSecurity additionalTimeLimitedExitOrDeportationPermission = .negated ↔ (foreignNationalViolatingPublicSecurity = .established ∧ additionalTimeLimitedExitOrDeportationPermission = .negated) := by
  cases foreignNationalViolatingPublicSecurity <;> cases additionalTimeLimitedExitOrDeportationPermission <;> decide

theorem art10_additional_exit_or_deportation_permission_gate_undetermined_witness :
    art10AdditionalExitOrDeportationPermission.expected .undetermined .established = .undetermined := by decide

theorem art10_additional_exit_or_deportation_permission_provision_article : art10AdditionalExitOrDeportationPermission.provision.article = .ordinary 10 := by decide

theorem art11_confiscation_of_contraband_and_tools_states :
    art11ConfiscationOfContrabandAndTools.expected .established .established = .established ∧
    art11ConfiscationOfContrabandAndTools.expected .established .negated = .negated ∧
    art11ConfiscationOfContrabandAndTools.expected .established .undetermined = .undetermined := by decide

theorem art11_confiscation_of_contraband_and_tools_established_iff (contrabandGamblingAndToolsSeizedInCase : FactStatus) (confiscationAndPrescribedHandlingDuty : FactStatus) :
    art11ConfiscationOfContrabandAndTools.expected contrabandGamblingAndToolsSeizedInCase confiscationAndPrescribedHandlingDuty = .established ↔ (contrabandGamblingAndToolsSeizedInCase = .established ∧ confiscationAndPrescribedHandlingDuty = .established) := by
  cases contrabandGamblingAndToolsSeizedInCase <;> cases confiscationAndPrescribedHandlingDuty <;> decide

theorem art11_confiscation_of_contraband_and_tools_negated_iff (contrabandGamblingAndToolsSeizedInCase : FactStatus) (confiscationAndPrescribedHandlingDuty : FactStatus) :
    art11ConfiscationOfContrabandAndTools.expected contrabandGamblingAndToolsSeizedInCase confiscationAndPrescribedHandlingDuty = .negated ↔ (contrabandGamblingAndToolsSeizedInCase = .established ∧ confiscationAndPrescribedHandlingDuty = .negated) := by
  cases contrabandGamblingAndToolsSeizedInCase <;> cases confiscationAndPrescribedHandlingDuty <;> decide

theorem art11_confiscation_of_contraband_and_tools_gate_undetermined_witness :
    art11ConfiscationOfContrabandAndTools.expected .undetermined .established = .undetermined := by decide

theorem art11_confiscation_of_contraband_and_tools_provision_article : art11ConfiscationOfContrabandAndTools.provision.article = .ordinary 11 := by decide

theorem art11_recovery_of_proceeds_and_unclaimed_property_states :
    art11RecoveryOfProceedsAndUnclaimedProperty.expected .established .established = .established ∧
    art11RecoveryOfProceedsAndUnclaimedProperty.expected .established .negated = .negated ∧
    art11RecoveryOfProceedsAndUnclaimedProperty.expected .established .undetermined = .undetermined := by decide

theorem art11_recovery_of_proceeds_and_unclaimed_property_established_iff (proceedsFromViolation : FactStatus) (returnToVictimOrUnclaimedPropertyHandling : FactStatus) :
    art11RecoveryOfProceedsAndUnclaimedProperty.expected proceedsFromViolation returnToVictimOrUnclaimedPropertyHandling = .established ↔ (proceedsFromViolation = .established ∧ returnToVictimOrUnclaimedPropertyHandling = .established) := by
  cases proceedsFromViolation <;> cases returnToVictimOrUnclaimedPropertyHandling <;> decide

theorem art11_recovery_of_proceeds_and_unclaimed_property_negated_iff (proceedsFromViolation : FactStatus) (returnToVictimOrUnclaimedPropertyHandling : FactStatus) :
    art11RecoveryOfProceedsAndUnclaimedProperty.expected proceedsFromViolation returnToVictimOrUnclaimedPropertyHandling = .negated ↔ (proceedsFromViolation = .established ∧ returnToVictimOrUnclaimedPropertyHandling = .negated) := by
  cases proceedsFromViolation <;> cases returnToVictimOrUnclaimedPropertyHandling <;> decide

theorem art11_recovery_of_proceeds_and_unclaimed_property_gate_undetermined_witness :
    art11RecoveryOfProceedsAndUnclaimedProperty.expected .undetermined .established = .undetermined := by decide

theorem art11_recovery_of_proceeds_and_unclaimed_property_provision_article : art11RecoveryOfProceedsAndUnclaimedProperty.provision.article = .ordinary 11 := by decide

theorem art12_mitigated_punishment_for_fourteen_to_eighteen_states :
    art12MitigatedPunishmentForFourteenToEighteen.expected .established .established = .established ∧
    art12MitigatedPunishmentForFourteenToEighteen.expected .established .negated = .negated ∧
    art12MitigatedPunishmentForFourteenToEighteen.expected .established .undetermined = .undetermined := by decide

theorem art12_mitigated_punishment_for_fourteen_to_eighteen_established_iff (agedFourteenToEighteenViolation : FactStatus) (lighterOrReducedPunishment : FactStatus) :
    art12MitigatedPunishmentForFourteenToEighteen.expected agedFourteenToEighteenViolation lighterOrReducedPunishment = .established ↔ (agedFourteenToEighteenViolation = .established ∧ lighterOrReducedPunishment = .established) := by
  cases agedFourteenToEighteenViolation <;> cases lighterOrReducedPunishment <;> decide

theorem art12_mitigated_punishment_for_fourteen_to_eighteen_negated_iff (agedFourteenToEighteenViolation : FactStatus) (lighterOrReducedPunishment : FactStatus) :
    art12MitigatedPunishmentForFourteenToEighteen.expected agedFourteenToEighteenViolation lighterOrReducedPunishment = .negated ↔ (agedFourteenToEighteenViolation = .established ∧ lighterOrReducedPunishment = .negated) := by
  cases agedFourteenToEighteenViolation <;> cases lighterOrReducedPunishment <;> decide

theorem art12_mitigated_punishment_for_fourteen_to_eighteen_gate_undetermined_witness :
    art12MitigatedPunishmentForFourteenToEighteen.expected .undetermined .established = .undetermined := by decide

theorem art12_mitigated_punishment_for_fourteen_to_eighteen_provision_article : art12MitigatedPunishmentForFourteenToEighteen.provision.article = .ordinary 12 := by decide

theorem art12_under_fourteen_exemption_and_guardian_duty_states :
    (art12UnderFourteenExemptionAndGuardianDuty.expected .established .established .established).1 = .established ∧ (art12UnderFourteenExemptionAndGuardianDuty.expected .established .established .established).2 = .established ∧
    (art12UnderFourteenExemptionAndGuardianDuty.expected .established .negated .established).1 = .negated ∧ (art12UnderFourteenExemptionAndGuardianDuty.expected .established .negated .established).2 = .established ∧
    (art12UnderFourteenExemptionAndGuardianDuty.expected .established .undetermined .established).1 = .undetermined ∧ (art12UnderFourteenExemptionAndGuardianDuty.expected .established .undetermined .established).2 = .established ∧
    (art12UnderFourteenExemptionAndGuardianDuty.expected .established .established .undetermined).1 = .established ∧ (art12UnderFourteenExemptionAndGuardianDuty.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art12_under_fourteen_exemption_and_guardian_duty_components_distinct :
    (art12UnderFourteenExemptionAndGuardianDuty.expected .established .established .negated).1 = .established ∧ (art12UnderFourteenExemptionAndGuardianDuty.expected .established .established .negated).2 = .negated := by decide

theorem art12_under_fourteen_exemption_and_guardian_duty_gate_undetermined_witness :
    (art12UnderFourteenExemptionAndGuardianDuty.expected .undetermined .established .established).1 = .undetermined ∧ (art12UnderFourteenExemptionAndGuardianDuty.expected .undetermined .established .established).2 = .undetermined := by decide

theorem art12_under_fourteen_exemption_and_guardian_duty_provision_article : art12UnderFourteenExemptionAndGuardianDuty.provision.article = .ordinary 12 := by decide

theorem art13_incapacity_exemption_states :
    art13IncapacityExemption.expected .established .established = .established ∧
    art13IncapacityExemption.expected .established .negated = .negated ∧
    art13IncapacityExemption.expected .established .undetermined = .undetermined := by decide

theorem art13_incapacity_exemption_established_iff (mentalOrIntellectualIncapacityAtViolation : FactStatus) (noPunishmentExemption : FactStatus) :
    art13IncapacityExemption.expected mentalOrIntellectualIncapacityAtViolation noPunishmentExemption = .established ↔ (mentalOrIntellectualIncapacityAtViolation = .established ∧ noPunishmentExemption = .established) := by
  cases mentalOrIntellectualIncapacityAtViolation <;> cases noPunishmentExemption <;> decide

theorem art13_incapacity_exemption_negated_iff (mentalOrIntellectualIncapacityAtViolation : FactStatus) (noPunishmentExemption : FactStatus) :
    art13IncapacityExemption.expected mentalOrIntellectualIncapacityAtViolation noPunishmentExemption = .negated ↔ (mentalOrIntellectualIncapacityAtViolation = .established ∧ noPunishmentExemption = .negated) := by
  cases mentalOrIntellectualIncapacityAtViolation <;> cases noPunishmentExemption <;> decide

theorem art13_incapacity_exemption_gate_undetermined_witness :
    art13IncapacityExemption.expected .undetermined .established = .undetermined := by decide

theorem art13_incapacity_exemption_provision_article : art13IncapacityExemption.provision.article = .ordinary 13 := by decide

theorem art13_guardian_care_and_treatment_duty_states :
    art13GuardianCareAndTreatmentDuty.expected .established .established = .established ∧
    art13GuardianCareAndTreatmentDuty.expected .established .negated = .negated ∧
    art13GuardianCareAndTreatmentDuty.expected .established .undetermined = .undetermined := by decide

theorem art13_guardian_care_and_treatment_duty_established_iff (mentalOrIntellectualIncapacityAtViolation : FactStatus) (guardianCareManagementAndTreatmentDuty : FactStatus) :
    art13GuardianCareAndTreatmentDuty.expected mentalOrIntellectualIncapacityAtViolation guardianCareManagementAndTreatmentDuty = .established ↔ (mentalOrIntellectualIncapacityAtViolation = .established ∧ guardianCareManagementAndTreatmentDuty = .established) := by
  cases mentalOrIntellectualIncapacityAtViolation <;> cases guardianCareManagementAndTreatmentDuty <;> decide

theorem art13_guardian_care_and_treatment_duty_negated_iff (mentalOrIntellectualIncapacityAtViolation : FactStatus) (guardianCareManagementAndTreatmentDuty : FactStatus) :
    art13GuardianCareAndTreatmentDuty.expected mentalOrIntellectualIncapacityAtViolation guardianCareManagementAndTreatmentDuty = .negated ↔ (mentalOrIntellectualIncapacityAtViolation = .established ∧ guardianCareManagementAndTreatmentDuty = .negated) := by
  cases mentalOrIntellectualIncapacityAtViolation <;> cases guardianCareManagementAndTreatmentDuty <;> decide

theorem art13_guardian_care_and_treatment_duty_gate_undetermined_witness :
    art13GuardianCareAndTreatmentDuty.expected .undetermined .established = .undetermined := by decide

theorem art13_guardian_care_and_treatment_duty_provision_article : art13GuardianCareAndTreatmentDuty.provision.article = .ordinary 13 := by decide

theorem art13_intermittent_mental_illness_punishment_states :
    art13IntermittentMentalIllnessPunishment.expected .established .established = .established ∧
    art13IntermittentMentalIllnessPunishment.expected .established .negated = .negated ∧
    art13IntermittentMentalIllnessPunishment.expected .established .undetermined = .undetermined := by decide

theorem art13_intermittent_mental_illness_punishment_established_iff (intermittentMentalPatientInNormalState : FactStatus) (shallBePunished : FactStatus) :
    art13IntermittentMentalIllnessPunishment.expected intermittentMentalPatientInNormalState shallBePunished = .established ↔ (intermittentMentalPatientInNormalState = .established ∧ shallBePunished = .established) := by
  cases intermittentMentalPatientInNormalState <;> cases shallBePunished <;> decide

theorem art13_intermittent_mental_illness_punishment_negated_iff (intermittentMentalPatientInNormalState : FactStatus) (shallBePunished : FactStatus) :
    art13IntermittentMentalIllnessPunishment.expected intermittentMentalPatientInNormalState shallBePunished = .negated ↔ (intermittentMentalPatientInNormalState = .established ∧ shallBePunished = .negated) := by
  cases intermittentMentalPatientInNormalState <;> cases shallBePunished <;> decide

theorem art13_intermittent_mental_illness_punishment_gate_undetermined_witness :
    art13IntermittentMentalIllnessPunishment.expected .undetermined .established = .undetermined := by decide

theorem art13_intermittent_mental_illness_punishment_provision_article : art13IntermittentMentalIllnessPunishment.provision.article = .ordinary 13 := by decide

theorem art13_partially_impaired_capacity_punishment_states :
    art13PartiallyImpairedCapacityPunishment.expected .established .established = .established ∧
    art13PartiallyImpairedCapacityPunishment.expected .established .negated = .negated ∧
    art13PartiallyImpairedCapacityPunishment.expected .established .undetermined = .undetermined := by decide

theorem art13_partially_impaired_capacity_punishment_established_iff (partiallyImpairedCapacityViolation : FactStatus) (shallBePunished : FactStatus) :
    art13PartiallyImpairedCapacityPunishment.expected partiallyImpairedCapacityViolation shallBePunished = .established ↔ (partiallyImpairedCapacityViolation = .established ∧ shallBePunished = .established) := by
  cases partiallyImpairedCapacityViolation <;> cases shallBePunished <;> decide

theorem art13_partially_impaired_capacity_punishment_negated_iff (partiallyImpairedCapacityViolation : FactStatus) (shallBePunished : FactStatus) :
    art13PartiallyImpairedCapacityPunishment.expected partiallyImpairedCapacityViolation shallBePunished = .negated ↔ (partiallyImpairedCapacityViolation = .established ∧ shallBePunished = .negated) := by
  cases partiallyImpairedCapacityViolation <;> cases shallBePunished <;> decide

theorem art13_partially_impaired_capacity_punishment_gate_undetermined_witness :
    art13PartiallyImpairedCapacityPunishment.expected .undetermined .established = .undetermined := by decide

theorem art13_partially_impaired_capacity_punishment_provision_article : art13PartiallyImpairedCapacityPunishment.provision.article = .ordinary 13 := by decide

theorem art13_partially_impaired_capacity_mitigation_permission_states :
    art13PartiallyImpairedCapacityMitigationPermission.expected .established .established = .established ∧
    art13PartiallyImpairedCapacityMitigationPermission.expected .established .negated = .negated ∧
    art13PartiallyImpairedCapacityMitigationPermission.expected .established .undetermined = .undetermined := by decide

theorem art13_partially_impaired_capacity_mitigation_permission_established_iff (partiallyImpairedCapacityViolation : FactStatus) (lighterOrReducedPunishmentPermission : FactStatus) :
    art13PartiallyImpairedCapacityMitigationPermission.expected partiallyImpairedCapacityViolation lighterOrReducedPunishmentPermission = .established ↔ (partiallyImpairedCapacityViolation = .established ∧ lighterOrReducedPunishmentPermission = .established) := by
  cases partiallyImpairedCapacityViolation <;> cases lighterOrReducedPunishmentPermission <;> decide

theorem art13_partially_impaired_capacity_mitigation_permission_negated_iff (partiallyImpairedCapacityViolation : FactStatus) (lighterOrReducedPunishmentPermission : FactStatus) :
    art13PartiallyImpairedCapacityMitigationPermission.expected partiallyImpairedCapacityViolation lighterOrReducedPunishmentPermission = .negated ↔ (partiallyImpairedCapacityViolation = .established ∧ lighterOrReducedPunishmentPermission = .negated) := by
  cases partiallyImpairedCapacityViolation <;> cases lighterOrReducedPunishmentPermission <;> decide

theorem art13_partially_impaired_capacity_mitigation_permission_gate_undetermined_witness :
    art13PartiallyImpairedCapacityMitigationPermission.expected .undetermined .established = .undetermined := by decide

theorem art13_partially_impaired_capacity_mitigation_permission_provision_article : art13PartiallyImpairedCapacityMitigationPermission.provision.article = .ordinary 13 := by decide

theorem art14_blind_or_deaf_mute_mitigation_permission_states :
    art14BlindOrDeafMuteMitigationPermission.expected .established .established = .established ∧
    art14BlindOrDeafMuteMitigationPermission.expected .established .negated = .negated ∧
    art14BlindOrDeafMuteMitigationPermission.expected .established .undetermined = .undetermined := by decide

theorem art14_blind_or_deaf_mute_mitigation_permission_established_iff (blindOrDeafMuteViolation : FactStatus) (lighterReducedOrNoPunishmentPermission : FactStatus) :
    art14BlindOrDeafMuteMitigationPermission.expected blindOrDeafMuteViolation lighterReducedOrNoPunishmentPermission = .established ↔ (blindOrDeafMuteViolation = .established ∧ lighterReducedOrNoPunishmentPermission = .established) := by
  cases blindOrDeafMuteViolation <;> cases lighterReducedOrNoPunishmentPermission <;> decide

theorem art14_blind_or_deaf_mute_mitigation_permission_negated_iff (blindOrDeafMuteViolation : FactStatus) (lighterReducedOrNoPunishmentPermission : FactStatus) :
    art14BlindOrDeafMuteMitigationPermission.expected blindOrDeafMuteViolation lighterReducedOrNoPunishmentPermission = .negated ↔ (blindOrDeafMuteViolation = .established ∧ lighterReducedOrNoPunishmentPermission = .negated) := by
  cases blindOrDeafMuteViolation <;> cases lighterReducedOrNoPunishmentPermission <;> decide

theorem art14_blind_or_deaf_mute_mitigation_permission_gate_undetermined_witness :
    art14BlindOrDeafMuteMitigationPermission.expected .undetermined .established = .undetermined := by decide

theorem art14_blind_or_deaf_mute_mitigation_permission_provision_article : art14BlindOrDeafMuteMitigationPermission.provision.article = .ordinary 14 := by decide

theorem art15_drunken_person_shall_be_punished_states :
    art15DrunkenPersonShallBePunished.expected .established .established = .established ∧
    art15DrunkenPersonShallBePunished.expected .established .negated = .negated ∧
    art15DrunkenPersonShallBePunished.expected .established .undetermined = .undetermined := by decide

theorem art15_drunken_person_shall_be_punished_established_iff (drunkenPersonViolation : FactStatus) (shallBePunished : FactStatus) :
    art15DrunkenPersonShallBePunished.expected drunkenPersonViolation shallBePunished = .established ↔ (drunkenPersonViolation = .established ∧ shallBePunished = .established) := by
  cases drunkenPersonViolation <;> cases shallBePunished <;> decide

theorem art15_drunken_person_shall_be_punished_negated_iff (drunkenPersonViolation : FactStatus) (shallBePunished : FactStatus) :
    art15DrunkenPersonShallBePunished.expected drunkenPersonViolation shallBePunished = .negated ↔ (drunkenPersonViolation = .established ∧ shallBePunished = .negated) := by
  cases drunkenPersonViolation <;> cases shallBePunished <;> decide

theorem art15_drunken_person_shall_be_punished_gate_undetermined_witness :
    art15DrunkenPersonShallBePunished.expected .undetermined .established = .undetermined := by decide

theorem art15_drunken_person_shall_be_punished_provision_article : art15DrunkenPersonShallBePunished.provision.article = .ordinary 15 := by decide

theorem art15_protective_restraint_until_sober_states :
    art15ProtectiveRestraintUntilSober.expected .established .established = .established ∧
    art15ProtectiveRestraintUntilSober.expected .established .negated = .negated ∧
    art15ProtectiveRestraintUntilSober.expected .established .undetermined = .undetermined := by decide

theorem art15_protective_restraint_until_sober_established_iff (drunkenStateDangerToSelfOrOthers : FactStatus) (protectiveRestraintUntilSoberDuty : FactStatus) :
    art15ProtectiveRestraintUntilSober.expected drunkenStateDangerToSelfOrOthers protectiveRestraintUntilSoberDuty = .established ↔ (drunkenStateDangerToSelfOrOthers = .established ∧ protectiveRestraintUntilSoberDuty = .established) := by
  cases drunkenStateDangerToSelfOrOthers <;> cases protectiveRestraintUntilSoberDuty <;> decide

theorem art15_protective_restraint_until_sober_negated_iff (drunkenStateDangerToSelfOrOthers : FactStatus) (protectiveRestraintUntilSoberDuty : FactStatus) :
    art15ProtectiveRestraintUntilSober.expected drunkenStateDangerToSelfOrOthers protectiveRestraintUntilSoberDuty = .negated ↔ (drunkenStateDangerToSelfOrOthers = .established ∧ protectiveRestraintUntilSoberDuty = .negated) := by
  cases drunkenStateDangerToSelfOrOthers <;> cases protectiveRestraintUntilSoberDuty <;> decide

theorem art15_protective_restraint_until_sober_gate_undetermined_witness :
    art15ProtectiveRestraintUntilSober.expected .undetermined .established = .undetermined := by decide

theorem art15_protective_restraint_until_sober_provision_article : art15ProtectiveRestraintUntilSober.provision.article = .ordinary 15 := by decide

theorem art16_separate_decisions_and_combined_execution_states :
    art16SeparateDecisionsAndCombinedExecution.expected .established .established = .established ∧
    art16SeparateDecisionsAndCombinedExecution.expected .established .negated = .negated ∧
    art16SeparateDecisionsAndCombinedExecution.expected .established .undetermined = .undetermined := by decide

theorem art16_separate_decisions_and_combined_execution_established_iff (twoOrMoreViolations : FactStatus) (separateDecisionsAndCombinedExecution : FactStatus) :
    art16SeparateDecisionsAndCombinedExecution.expected twoOrMoreViolations separateDecisionsAndCombinedExecution = .established ↔ (twoOrMoreViolations = .established ∧ separateDecisionsAndCombinedExecution = .established) := by
  cases twoOrMoreViolations <;> cases separateDecisionsAndCombinedExecution <;> decide

theorem art16_separate_decisions_and_combined_execution_negated_iff (twoOrMoreViolations : FactStatus) (separateDecisionsAndCombinedExecution : FactStatus) :
    art16SeparateDecisionsAndCombinedExecution.expected twoOrMoreViolations separateDecisionsAndCombinedExecution = .negated ↔ (twoOrMoreViolations = .established ∧ separateDecisionsAndCombinedExecution = .negated) := by
  cases twoOrMoreViolations <;> cases separateDecisionsAndCombinedExecution <;> decide

theorem art16_separate_decisions_and_combined_execution_gate_undetermined_witness :
    art16SeparateDecisionsAndCombinedExecution.expected .undetermined .established = .undetermined := by decide

theorem art16_separate_decisions_and_combined_execution_provision_article : art16SeparateDecisionsAndCombinedExecution.provision.article = .ordinary 16 := by decide

theorem art16_combined_detention_twenty_day_cap_states :
    art16CombinedDetentionTwentyDayCap.expected .established .established = .established ∧
    art16CombinedDetentionTwentyDayCap.expected .established .negated = .negated ∧
    art16CombinedDetentionTwentyDayCap.expected .established .undetermined = .undetermined := by decide

theorem art16_combined_detention_twenty_day_cap_established_iff (combinedExecutionOfAdministrativeDetention : FactStatus) (twentyDayMaximumCap : FactStatus) :
    art16CombinedDetentionTwentyDayCap.expected combinedExecutionOfAdministrativeDetention twentyDayMaximumCap = .established ↔ (combinedExecutionOfAdministrativeDetention = .established ∧ twentyDayMaximumCap = .established) := by
  cases combinedExecutionOfAdministrativeDetention <;> cases twentyDayMaximumCap <;> decide

theorem art16_combined_detention_twenty_day_cap_negated_iff (combinedExecutionOfAdministrativeDetention : FactStatus) (twentyDayMaximumCap : FactStatus) :
    art16CombinedDetentionTwentyDayCap.expected combinedExecutionOfAdministrativeDetention twentyDayMaximumCap = .negated ↔ (combinedExecutionOfAdministrativeDetention = .established ∧ twentyDayMaximumCap = .negated) := by
  cases combinedExecutionOfAdministrativeDetention <;> cases twentyDayMaximumCap <;> decide

theorem art16_combined_detention_twenty_day_cap_gate_undetermined_witness :
    art16CombinedDetentionTwentyDayCap.expected .undetermined .established = .undetermined := by decide

theorem art16_combined_detention_twenty_day_cap_provision_article : art16CombinedDetentionTwentyDayCap.provision.article = .ordinary 16 := by decide

theorem art17_joint_violation_separate_punishment_states :
    art17JointViolationSeparatePunishment.expected .established .established = .established ∧
    art17JointViolationSeparatePunishment.expected .established .negated = .negated ∧
    art17JointViolationSeparatePunishment.expected .established .undetermined = .undetermined := by decide

theorem art17_joint_violation_separate_punishment_established_iff (jointViolationCase : FactStatus) (separatePunishmentByRole : FactStatus) :
    art17JointViolationSeparatePunishment.expected jointViolationCase separatePunishmentByRole = .established ↔ (jointViolationCase = .established ∧ separatePunishmentByRole = .established) := by
  cases jointViolationCase <;> cases separatePunishmentByRole <;> decide

theorem art17_joint_violation_separate_punishment_negated_iff (jointViolationCase : FactStatus) (separatePunishmentByRole : FactStatus) :
    art17JointViolationSeparatePunishment.expected jointViolationCase separatePunishmentByRole = .negated ↔ (jointViolationCase = .established ∧ separatePunishmentByRole = .negated) := by
  cases jointViolationCase <;> cases separatePunishmentByRole <;> decide

theorem art17_joint_violation_separate_punishment_gate_undetermined_witness :
    art17JointViolationSeparatePunishment.expected .undetermined .established = .undetermined := by decide

theorem art17_joint_violation_separate_punishment_provision_article : art17JointViolationSeparatePunishment.provision.article = .ordinary 17 := by decide

theorem art17_instigation_coercion_or_enticement_punishment_states :
    art17InstigationCoercionOrEnticementPunishment.expected .established .established = .established ∧
    art17InstigationCoercionOrEnticementPunishment.expected .established .negated = .negated ∧
    art17InstigationCoercionOrEnticementPunishment.expected .established .undetermined = .undetermined := by decide

theorem art17_instigation_coercion_or_enticement_punishment_established_iff (instigationCoercionOrEnticementCase : FactStatus) (punishmentAccordingToInstigatedConduct : FactStatus) :
    art17InstigationCoercionOrEnticementPunishment.expected instigationCoercionOrEnticementCase punishmentAccordingToInstigatedConduct = .established ↔ (instigationCoercionOrEnticementCase = .established ∧ punishmentAccordingToInstigatedConduct = .established) := by
  cases instigationCoercionOrEnticementCase <;> cases punishmentAccordingToInstigatedConduct <;> decide

theorem art17_instigation_coercion_or_enticement_punishment_negated_iff (instigationCoercionOrEnticementCase : FactStatus) (punishmentAccordingToInstigatedConduct : FactStatus) :
    art17InstigationCoercionOrEnticementPunishment.expected instigationCoercionOrEnticementCase punishmentAccordingToInstigatedConduct = .negated ↔ (instigationCoercionOrEnticementCase = .established ∧ punishmentAccordingToInstigatedConduct = .negated) := by
  cases instigationCoercionOrEnticementCase <;> cases punishmentAccordingToInstigatedConduct <;> decide

theorem art17_instigation_coercion_or_enticement_punishment_gate_undetermined_witness :
    art17InstigationCoercionOrEnticementPunishment.expected .undetermined .established = .undetermined := by decide

theorem art17_instigation_coercion_or_enticement_punishment_provision_article : art17InstigationCoercionOrEnticementPunishment.provision.article = .ordinary 17 := by decide

theorem art18_unit_violation_responsible_persons_states :
    art18UnitViolationResponsiblePersons.expected .established .established = .established ∧
    art18UnitViolationResponsiblePersons.expected .established .negated = .negated ∧
    art18UnitViolationResponsiblePersons.expected .established .undetermined = .undetermined := by decide

theorem art18_unit_violation_responsible_persons_established_iff (unitViolationCase : FactStatus) (punishmentOfResponsiblePersons : FactStatus) :
    art18UnitViolationResponsiblePersons.expected unitViolationCase punishmentOfResponsiblePersons = .established ↔ (unitViolationCase = .established ∧ punishmentOfResponsiblePersons = .established) := by
  cases unitViolationCase <;> cases punishmentOfResponsiblePersons <;> decide

theorem art18_unit_violation_responsible_persons_negated_iff (unitViolationCase : FactStatus) (punishmentOfResponsiblePersons : FactStatus) :
    art18UnitViolationResponsiblePersons.expected unitViolationCase punishmentOfResponsiblePersons = .negated ↔ (unitViolationCase = .established ∧ punishmentOfResponsiblePersons = .negated) := by
  cases unitViolationCase <;> cases punishmentOfResponsiblePersons <;> decide

theorem art18_unit_violation_responsible_persons_gate_undetermined_witness :
    art18UnitViolationResponsiblePersons.expected .undetermined .established = .undetermined := by decide

theorem art18_unit_violation_responsible_persons_provision_article : art18UnitViolationResponsiblePersons.provision.article = .ordinary 18 := by decide

theorem art18_other_laws_unit_punishment_referral_states :
    art18OtherLawsUnitPunishmentReferral.expected .established .established = .established ∧
    art18OtherLawsUnitPunishmentReferral.expected .established .negated = .negated ∧
    art18OtherLawsUnitPunishmentReferral.expected .established .undetermined = .undetermined := by decide

theorem art18_other_laws_unit_punishment_referral_established_iff (otherLawOrRegulationProvidesUnitPunishment : FactStatus) (punishmentAccordingToThatLaw : FactStatus) :
    art18OtherLawsUnitPunishmentReferral.expected otherLawOrRegulationProvidesUnitPunishment punishmentAccordingToThatLaw = .established ↔ (otherLawOrRegulationProvidesUnitPunishment = .established ∧ punishmentAccordingToThatLaw = .established) := by
  cases otherLawOrRegulationProvidesUnitPunishment <;> cases punishmentAccordingToThatLaw <;> decide

theorem art18_other_laws_unit_punishment_referral_negated_iff (otherLawOrRegulationProvidesUnitPunishment : FactStatus) (punishmentAccordingToThatLaw : FactStatus) :
    art18OtherLawsUnitPunishmentReferral.expected otherLawOrRegulationProvidesUnitPunishment punishmentAccordingToThatLaw = .negated ↔ (otherLawOrRegulationProvidesUnitPunishment = .established ∧ punishmentAccordingToThatLaw = .negated) := by
  cases otherLawOrRegulationProvidesUnitPunishment <;> cases punishmentAccordingToThatLaw <;> decide

theorem art18_other_laws_unit_punishment_referral_gate_undetermined_witness :
    art18OtherLawsUnitPunishmentReferral.expected .undetermined .established = .undetermined := by decide

theorem art18_other_laws_unit_punishment_referral_provision_article : art18OtherLawsUnitPunishmentReferral.provision.article = .ordinary 18 := by decide

theorem art19_lawful_defensive_act_exemption_states :
    art19LawfulDefensiveActExemption.expected .established .established = .established ∧
    art19LawfulDefensiveActExemption.expected .established .negated = .negated ∧
    art19LawfulDefensiveActExemption.expected .established .undetermined = .undetermined := by decide

theorem art19_lawful_defensive_act_exemption_established_iff (stoppingOngoingUnlawfulInfringementCausingDamage : FactStatus) (notAViolationAndNoPunishment : FactStatus) :
    art19LawfulDefensiveActExemption.expected stoppingOngoingUnlawfulInfringementCausingDamage notAViolationAndNoPunishment = .established ↔ (stoppingOngoingUnlawfulInfringementCausingDamage = .established ∧ notAViolationAndNoPunishment = .established) := by
  cases stoppingOngoingUnlawfulInfringementCausingDamage <;> cases notAViolationAndNoPunishment <;> decide

theorem art19_lawful_defensive_act_exemption_negated_iff (stoppingOngoingUnlawfulInfringementCausingDamage : FactStatus) (notAViolationAndNoPunishment : FactStatus) :
    art19LawfulDefensiveActExemption.expected stoppingOngoingUnlawfulInfringementCausingDamage notAViolationAndNoPunishment = .negated ↔ (stoppingOngoingUnlawfulInfringementCausingDamage = .established ∧ notAViolationAndNoPunishment = .negated) := by
  cases stoppingOngoingUnlawfulInfringementCausingDamage <;> cases notAViolationAndNoPunishment <;> decide

theorem art19_lawful_defensive_act_exemption_gate_undetermined_witness :
    art19LawfulDefensiveActExemption.expected .undetermined .established = .undetermined := by decide

theorem art19_lawful_defensive_act_exemption_provision_article : art19LawfulDefensiveActExemption.provision.article = .ordinary 19 := by decide

theorem art19_excessive_defence_mitigated_punishment_states :
    art19ExcessiveDefenceMitigatedPunishment.expected .established .established = .established ∧
    art19ExcessiveDefenceMitigatedPunishment.expected .established .negated = .negated ∧
    art19ExcessiveDefenceMitigatedPunishment.expected .established .undetermined = .undetermined := by decide

theorem art19_excessive_defence_mitigated_punishment_established_iff (stoppingActClearlyExceedsNecessaryLimitWithGreaterDamage : FactStatus) (punishmentWithMandatoryReduction : FactStatus) :
    art19ExcessiveDefenceMitigatedPunishment.expected stoppingActClearlyExceedsNecessaryLimitWithGreaterDamage punishmentWithMandatoryReduction = .established ↔ (stoppingActClearlyExceedsNecessaryLimitWithGreaterDamage = .established ∧ punishmentWithMandatoryReduction = .established) := by
  cases stoppingActClearlyExceedsNecessaryLimitWithGreaterDamage <;> cases punishmentWithMandatoryReduction <;> decide

theorem art19_excessive_defence_mitigated_punishment_negated_iff (stoppingActClearlyExceedsNecessaryLimitWithGreaterDamage : FactStatus) (punishmentWithMandatoryReduction : FactStatus) :
    art19ExcessiveDefenceMitigatedPunishment.expected stoppingActClearlyExceedsNecessaryLimitWithGreaterDamage punishmentWithMandatoryReduction = .negated ↔ (stoppingActClearlyExceedsNecessaryLimitWithGreaterDamage = .established ∧ punishmentWithMandatoryReduction = .negated) := by
  cases stoppingActClearlyExceedsNecessaryLimitWithGreaterDamage <;> cases punishmentWithMandatoryReduction <;> decide

theorem art19_excessive_defence_mitigated_punishment_gate_undetermined_witness :
    art19ExcessiveDefenceMitigatedPunishment.expected .undetermined .established = .undetermined := by decide

theorem art19_excessive_defence_mitigated_punishment_provision_article : art19ExcessiveDefenceMitigatedPunishment.provision.article = .ordinary 19 := by decide

theorem art19_light_circumstances_exemption_states :
    art19LightCircumstancesExemption.expected .established .established = .established ∧
    art19LightCircumstancesExemption.expected .established .negated = .negated ∧
    art19LightCircumstancesExemption.expected .established .undetermined = .undetermined := by decide

theorem art19_light_circumstances_exemption_established_iff (lightCircumstancesOfExcessiveDefence : FactStatus) (noPunishmentExemption : FactStatus) :
    art19LightCircumstancesExemption.expected lightCircumstancesOfExcessiveDefence noPunishmentExemption = .established ↔ (lightCircumstancesOfExcessiveDefence = .established ∧ noPunishmentExemption = .established) := by
  cases lightCircumstancesOfExcessiveDefence <;> cases noPunishmentExemption <;> decide

theorem art19_light_circumstances_exemption_negated_iff (lightCircumstancesOfExcessiveDefence : FactStatus) (noPunishmentExemption : FactStatus) :
    art19LightCircumstancesExemption.expected lightCircumstancesOfExcessiveDefence noPunishmentExemption = .negated ↔ (lightCircumstancesOfExcessiveDefence = .established ∧ noPunishmentExemption = .negated) := by
  cases lightCircumstancesOfExcessiveDefence <;> cases noPunishmentExemption <;> decide

theorem art19_light_circumstances_exemption_gate_undetermined_witness :
    art19LightCircumstancesExemption.expected .undetermined .established = .undetermined := by decide

theorem art19_light_circumstances_exemption_provision_article : art19LightCircumstancesExemption.provision.article = .ordinary 19 := by decide

theorem art20_mitigation_or_exemption_grounds_states :
    art20MitigationOrExemptionGrounds.expected .established .established = .established ∧
    art20MitigationOrExemptionGrounds.expected .established .negated = .negated ∧
    art20MitigationOrExemptionGrounds.expected .established .undetermined = .undetermined := by decide

theorem art20_mitigation_or_exemption_grounds_established_iff (oneOfStatutoryMitigationGrounds : FactStatus) (lighterReducedOrNoPunishment : FactStatus) :
    art20MitigationOrExemptionGrounds.expected oneOfStatutoryMitigationGrounds lighterReducedOrNoPunishment = .established ↔ (oneOfStatutoryMitigationGrounds = .established ∧ lighterReducedOrNoPunishment = .established) := by
  cases oneOfStatutoryMitigationGrounds <;> cases lighterReducedOrNoPunishment <;> decide

theorem art20_mitigation_or_exemption_grounds_negated_iff (oneOfStatutoryMitigationGrounds : FactStatus) (lighterReducedOrNoPunishment : FactStatus) :
    art20MitigationOrExemptionGrounds.expected oneOfStatutoryMitigationGrounds lighterReducedOrNoPunishment = .negated ↔ (oneOfStatutoryMitigationGrounds = .established ∧ lighterReducedOrNoPunishment = .negated) := by
  cases oneOfStatutoryMitigationGrounds <;> cases lighterReducedOrNoPunishment <;> decide

theorem art20_mitigation_or_exemption_grounds_gate_undetermined_witness :
    art20MitigationOrExemptionGrounds.expected .undetermined .established = .undetermined := by decide

theorem art20_mitigation_or_exemption_grounds_provision_article : art20MitigationOrExemptionGrounds.provision.article = .ordinary 20 := by decide

theorem art21_voluntary_confession_leniency_permission_states :
    art21VoluntaryConfessionLeniencyPermission.expected .established .established = .established ∧
    art21VoluntaryConfessionLeniencyPermission.expected .established .negated = .negated ∧
    art21VoluntaryConfessionLeniencyPermission.expected .established .undetermined = .undetermined := by decide

theorem art21_voluntary_confession_leniency_permission_established_iff (voluntaryTruthfulStatementAndAcceptanceOfPunishment : FactStatus) (lenientHandlingPermission : FactStatus) :
    art21VoluntaryConfessionLeniencyPermission.expected voluntaryTruthfulStatementAndAcceptanceOfPunishment lenientHandlingPermission = .established ↔ (voluntaryTruthfulStatementAndAcceptanceOfPunishment = .established ∧ lenientHandlingPermission = .established) := by
  cases voluntaryTruthfulStatementAndAcceptanceOfPunishment <;> cases lenientHandlingPermission <;> decide

theorem art21_voluntary_confession_leniency_permission_negated_iff (voluntaryTruthfulStatementAndAcceptanceOfPunishment : FactStatus) (lenientHandlingPermission : FactStatus) :
    art21VoluntaryConfessionLeniencyPermission.expected voluntaryTruthfulStatementAndAcceptanceOfPunishment lenientHandlingPermission = .negated ↔ (voluntaryTruthfulStatementAndAcceptanceOfPunishment = .established ∧ lenientHandlingPermission = .negated) := by
  cases voluntaryTruthfulStatementAndAcceptanceOfPunishment <;> cases lenientHandlingPermission <;> decide

theorem art21_voluntary_confession_leniency_permission_gate_undetermined_witness :
    art21VoluntaryConfessionLeniencyPermission.expected .undetermined .established = .undetermined := by decide

theorem art21_voluntary_confession_leniency_permission_provision_article : art21VoluntaryConfessionLeniencyPermission.provision.article = .ordinary 21 := by decide

theorem art22_aggravated_punishment_grounds_states :
    art22AggravatedPunishmentGrounds.expected .established .established = .established ∧
    art22AggravatedPunishmentGrounds.expected .established .negated = .negated ∧
    art22AggravatedPunishmentGrounds.expected .established .undetermined = .undetermined := by decide

theorem art22_aggravated_punishment_grounds_established_iff (oneOfStatutoryAggravationGrounds : FactStatus) (heavierPunishment : FactStatus) :
    art22AggravatedPunishmentGrounds.expected oneOfStatutoryAggravationGrounds heavierPunishment = .established ↔ (oneOfStatutoryAggravationGrounds = .established ∧ heavierPunishment = .established) := by
  cases oneOfStatutoryAggravationGrounds <;> cases heavierPunishment <;> decide

theorem art22_aggravated_punishment_grounds_negated_iff (oneOfStatutoryAggravationGrounds : FactStatus) (heavierPunishment : FactStatus) :
    art22AggravatedPunishmentGrounds.expected oneOfStatutoryAggravationGrounds heavierPunishment = .negated ↔ (oneOfStatutoryAggravationGrounds = .established ∧ heavierPunishment = .negated) := by
  cases oneOfStatutoryAggravationGrounds <;> cases heavierPunishment <;> decide

theorem art22_aggravated_punishment_grounds_gate_undetermined_witness :
    art22AggravatedPunishmentGrounds.expected .undetermined .established = .undetermined := by decide

theorem art22_aggravated_punishment_grounds_provision_article : art22AggravatedPunishmentGrounds.provision.article = .ordinary 22 := by decide

theorem art23_non_execution_of_detention_grounds_states :
    art23NonExecutionOfDetentionGrounds.expected .established .established = .established ∧
    art23NonExecutionOfDetentionGrounds.expected .established .negated = .negated ∧
    art23NonExecutionOfDetentionGrounds.expected .established .undetermined = .undetermined := by decide

theorem art23_non_execution_of_detention_grounds_established_iff (detentionOwedAndOneOfFourStatutoryGrounds : FactStatus) (nonExecutionOfAdministrativeDetention : FactStatus) :
    art23NonExecutionOfDetentionGrounds.expected detentionOwedAndOneOfFourStatutoryGrounds nonExecutionOfAdministrativeDetention = .established ↔ (detentionOwedAndOneOfFourStatutoryGrounds = .established ∧ nonExecutionOfAdministrativeDetention = .established) := by
  cases detentionOwedAndOneOfFourStatutoryGrounds <;> cases nonExecutionOfAdministrativeDetention <;> decide

theorem art23_non_execution_of_detention_grounds_negated_iff (detentionOwedAndOneOfFourStatutoryGrounds : FactStatus) (nonExecutionOfAdministrativeDetention : FactStatus) :
    art23NonExecutionOfDetentionGrounds.expected detentionOwedAndOneOfFourStatutoryGrounds nonExecutionOfAdministrativeDetention = .negated ↔ (detentionOwedAndOneOfFourStatutoryGrounds = .established ∧ nonExecutionOfAdministrativeDetention = .negated) := by
  cases detentionOwedAndOneOfFourStatutoryGrounds <;> cases nonExecutionOfAdministrativeDetention <;> decide

theorem art23_non_execution_of_detention_grounds_gate_undetermined_witness :
    art23NonExecutionOfDetentionGrounds.expected .undetermined .established = .undetermined := by decide

theorem art23_non_execution_of_detention_grounds_provision_article : art23NonExecutionOfDetentionGrounds.provision.article = .ordinary 23 := by decide

theorem art23_exception_to_non_execution_limitation_states :
    art23ExceptionToNonExecutionLimitation.expected .established .established = .established ∧
    art23ExceptionToNonExecutionLimitation.expected .established .negated = .negated ∧
    art23ExceptionToNonExecutionLimitation.expected .established .undetermined = .undetermined := by decide

theorem art23_exception_to_non_execution_limitation_established_iff (seriousAggravatingCircumstancesOrRepeatedViolation : FactStatus) (notSubjectToPrecedingParagraphLimitation : FactStatus) :
    art23ExceptionToNonExecutionLimitation.expected seriousAggravatingCircumstancesOrRepeatedViolation notSubjectToPrecedingParagraphLimitation = .established ↔ (seriousAggravatingCircumstancesOrRepeatedViolation = .established ∧ notSubjectToPrecedingParagraphLimitation = .established) := by
  cases seriousAggravatingCircumstancesOrRepeatedViolation <;> cases notSubjectToPrecedingParagraphLimitation <;> decide

theorem art23_exception_to_non_execution_limitation_negated_iff (seriousAggravatingCircumstancesOrRepeatedViolation : FactStatus) (notSubjectToPrecedingParagraphLimitation : FactStatus) :
    art23ExceptionToNonExecutionLimitation.expected seriousAggravatingCircumstancesOrRepeatedViolation notSubjectToPrecedingParagraphLimitation = .negated ↔ (seriousAggravatingCircumstancesOrRepeatedViolation = .established ∧ notSubjectToPrecedingParagraphLimitation = .negated) := by
  cases seriousAggravatingCircumstancesOrRepeatedViolation <;> cases notSubjectToPrecedingParagraphLimitation <;> decide

theorem art23_exception_to_non_execution_limitation_gate_undetermined_witness :
    art23ExceptionToNonExecutionLimitation.expected .undetermined .established = .undetermined := by decide

theorem art23_exception_to_non_execution_limitation_provision_article : art23ExceptionToNonExecutionLimitation.provision.article = .ordinary 23 := by decide

theorem art24_juvenile_correctional_education_referral_states :
    art24JuvenileCorrectionalEducationReferral.expected .established .established = .established ∧
    art24JuvenileCorrectionalEducationReferral.expected .established .negated = .negated ∧
    art24JuvenileCorrectionalEducationReferral.expected .established .undetermined = .undetermined := by decide

theorem art24_juvenile_correctional_education_referral_established_iff (juvenileNotPunishedUnderArt12OrDetentionNotExecutedUnderArt23 : FactStatus) (correctionalEducationMeasuresDuty : FactStatus) :
    art24JuvenileCorrectionalEducationReferral.expected juvenileNotPunishedUnderArt12OrDetentionNotExecutedUnderArt23 correctionalEducationMeasuresDuty = .established ↔ (juvenileNotPunishedUnderArt12OrDetentionNotExecutedUnderArt23 = .established ∧ correctionalEducationMeasuresDuty = .established) := by
  cases juvenileNotPunishedUnderArt12OrDetentionNotExecutedUnderArt23 <;> cases correctionalEducationMeasuresDuty <;> decide

theorem art24_juvenile_correctional_education_referral_negated_iff (juvenileNotPunishedUnderArt12OrDetentionNotExecutedUnderArt23 : FactStatus) (correctionalEducationMeasuresDuty : FactStatus) :
    art24JuvenileCorrectionalEducationReferral.expected juvenileNotPunishedUnderArt12OrDetentionNotExecutedUnderArt23 correctionalEducationMeasuresDuty = .negated ↔ (juvenileNotPunishedUnderArt12OrDetentionNotExecutedUnderArt23 = .established ∧ correctionalEducationMeasuresDuty = .negated) := by
  cases juvenileNotPunishedUnderArt12OrDetentionNotExecutedUnderArt23 <;> cases correctionalEducationMeasuresDuty <;> decide

theorem art24_juvenile_correctional_education_referral_gate_undetermined_witness :
    art24JuvenileCorrectionalEducationReferral.expected .undetermined .established = .undetermined := by decide

theorem art24_juvenile_correctional_education_referral_provision_article : art24JuvenileCorrectionalEducationReferral.provision.article = .ordinary 24 := by decide

theorem art25_six_month_limitation_bar_states :
    art25SixMonthLimitationBar.expected .established .established = .established ∧
    art25SixMonthLimitationBar.expected .established .negated = .negated ∧
    art25SixMonthLimitationBar.expected .established .undetermined = .undetermined := by decide

theorem art25_six_month_limitation_bar_established_iff (notDiscoveredWithinSixMonths : FactStatus) (noFurtherPunishment : FactStatus) :
    art25SixMonthLimitationBar.expected notDiscoveredWithinSixMonths noFurtherPunishment = .established ↔ (notDiscoveredWithinSixMonths = .established ∧ noFurtherPunishment = .established) := by
  cases notDiscoveredWithinSixMonths <;> cases noFurtherPunishment <;> decide

theorem art25_six_month_limitation_bar_negated_iff (notDiscoveredWithinSixMonths : FactStatus) (noFurtherPunishment : FactStatus) :
    art25SixMonthLimitationBar.expected notDiscoveredWithinSixMonths noFurtherPunishment = .negated ↔ (notDiscoveredWithinSixMonths = .established ∧ noFurtherPunishment = .negated) := by
  cases notDiscoveredWithinSixMonths <;> cases noFurtherPunishment <;> decide

theorem art25_six_month_limitation_bar_gate_undetermined_witness :
    art25SixMonthLimitationBar.expected .undetermined .established = .undetermined := by decide

theorem art25_six_month_limitation_bar_provision_article : art25SixMonthLimitationBar.provision.article = .ordinary 25 := by decide

theorem art25_limitation_commencement_states :
    art25LimitationCommencement.expected .established .established = .established ∧
    art25LimitationCommencement.expected .established .negated = .negated ∧
    art25LimitationCommencement.expected .established .undetermined = .undetermined := by decide

theorem art25_limitation_commencement_established_iff (violationOccurredOrContinuousState : FactStatus) (commencementFromOccurrenceOrTerminationDate : FactStatus) :
    art25LimitationCommencement.expected violationOccurredOrContinuousState commencementFromOccurrenceOrTerminationDate = .established ↔ (violationOccurredOrContinuousState = .established ∧ commencementFromOccurrenceOrTerminationDate = .established) := by
  cases violationOccurredOrContinuousState <;> cases commencementFromOccurrenceOrTerminationDate <;> decide

theorem art25_limitation_commencement_negated_iff (violationOccurredOrContinuousState : FactStatus) (commencementFromOccurrenceOrTerminationDate : FactStatus) :
    art25LimitationCommencement.expected violationOccurredOrContinuousState commencementFromOccurrenceOrTerminationDate = .negated ↔ (violationOccurredOrContinuousState = .established ∧ commencementFromOccurrenceOrTerminationDate = .negated) := by
  cases violationOccurredOrContinuousState <;> cases commencementFromOccurrenceOrTerminationDate <;> decide

theorem art25_limitation_commencement_gate_undetermined_witness :
    art25LimitationCommencement.expected .undetermined .established = .undetermined := by decide

theorem art25_limitation_commencement_provision_article : art25LimitationCommencement.provision.article = .ordinary 25 := by decide

theorem art26_public_order_violation_penalty_tiers_states :
    art26PublicOrderViolationPenaltyTiers.expected .established .established = .established ∧
    art26PublicOrderViolationPenaltyTiers.expected .established .negated = .negated ∧
    art26PublicOrderViolationPenaltyTiers.expected .established .undetermined = .undetermined := by decide

theorem art26_public_order_violation_penalty_tiers_established_iff (oneOfPublicOrderDisruptionActs : FactStatus) (warningOrFineOrAggravatedDetentionWithFine : FactStatus) :
    art26PublicOrderViolationPenaltyTiers.expected oneOfPublicOrderDisruptionActs warningOrFineOrAggravatedDetentionWithFine = .established ↔ (oneOfPublicOrderDisruptionActs = .established ∧ warningOrFineOrAggravatedDetentionWithFine = .established) := by
  cases oneOfPublicOrderDisruptionActs <;> cases warningOrFineOrAggravatedDetentionWithFine <;> decide

theorem art26_public_order_violation_penalty_tiers_negated_iff (oneOfPublicOrderDisruptionActs : FactStatus) (warningOrFineOrAggravatedDetentionWithFine : FactStatus) :
    art26PublicOrderViolationPenaltyTiers.expected oneOfPublicOrderDisruptionActs warningOrFineOrAggravatedDetentionWithFine = .negated ↔ (oneOfPublicOrderDisruptionActs = .established ∧ warningOrFineOrAggravatedDetentionWithFine = .negated) := by
  cases oneOfPublicOrderDisruptionActs <;> cases warningOrFineOrAggravatedDetentionWithFine <;> decide

theorem art26_public_order_violation_penalty_tiers_gate_undetermined_witness :
    art26PublicOrderViolationPenaltyTiers.expected .undetermined .established = .undetermined := by decide

theorem art26_public_order_violation_penalty_tiers_provision_article : art26PublicOrderViolationPenaltyTiers.provision.article = .ordinary 26 := by decide

theorem art26_ring_leader_aggravated_penalty_states :
    art26RingLeaderAggravatedPenalty.expected .established .established = .established ∧
    art26RingLeaderAggravatedPenalty.expected .established .negated = .negated ∧
    art26RingLeaderAggravatedPenalty.expected .established .undetermined = .undetermined := by decide

theorem art26_ring_leader_aggravated_penalty_established_iff (crowdImplementationOfPrecedingActs : FactStatus) (ringLeaderDetentionWithOptionalFine : FactStatus) :
    art26RingLeaderAggravatedPenalty.expected crowdImplementationOfPrecedingActs ringLeaderDetentionWithOptionalFine = .established ↔ (crowdImplementationOfPrecedingActs = .established ∧ ringLeaderDetentionWithOptionalFine = .established) := by
  cases crowdImplementationOfPrecedingActs <;> cases ringLeaderDetentionWithOptionalFine <;> decide

theorem art26_ring_leader_aggravated_penalty_negated_iff (crowdImplementationOfPrecedingActs : FactStatus) (ringLeaderDetentionWithOptionalFine : FactStatus) :
    art26RingLeaderAggravatedPenalty.expected crowdImplementationOfPrecedingActs ringLeaderDetentionWithOptionalFine = .negated ↔ (crowdImplementationOfPrecedingActs = .established ∧ ringLeaderDetentionWithOptionalFine = .negated) := by
  cases crowdImplementationOfPrecedingActs <;> cases ringLeaderDetentionWithOptionalFine <;> decide

theorem art26_ring_leader_aggravated_penalty_gate_undetermined_witness :
    art26RingLeaderAggravatedPenalty.expected .undetermined .established = .undetermined := by decide

theorem art26_ring_leader_aggravated_penalty_provision_article : art26RingLeaderAggravatedPenalty.provision.article = .ordinary 26 := by decide

end CnLaw.Semantics.Administrative.PublicSecurityPenalty.GeneralAndPenaltyApplication
