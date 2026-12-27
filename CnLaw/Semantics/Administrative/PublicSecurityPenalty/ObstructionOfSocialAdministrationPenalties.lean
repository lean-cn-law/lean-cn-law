import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Administrative.CrossReferenceRenumber.RenumberedCitations

/-!
# 《中华人民共和国治安管理处罚法》第61—89条：妨害社会管理的行为和处罚

本文件核对 2005年8月28日第十届全国人民代表大会常务委员会第十七次会议通过、2012年10月26日修正、
2025年6月27日第十四届全国人民代表大会常务委员会第十六次会议修订（中华人民共和国主席令第四十九号公布）、
自2026年1月1日起施行的《中华人民共和国治安管理处罚法》（cn_04_046）第61条至第89条，共6章144条。
版别身份取自既有集中版别家族 CnLaw.Semantics.CrossReferenceRenumber.securityFamily 的
v2025 版本（登记参考键为施行日 2026-01-01）；本模块按集中家族门禁要求用 .fromFamily 绑定，
不写字面版别身份；source.json edition 2025-06-27、effective 2026-01-01、
kind consolidated_edition、mirror_commit 8cfb75cf，与 reports/national_300_skeleton_index.json
的 pinned_mirror_commit 一致。**旧版（2012年修正）为119条，2025年修订后为144条，条号体系整体重排，
本专题一律以2026年1月1日施行的现行版条号为准，旧版条号陷阱已排除**；#2637 已就重排后的
条号错位援引作专题核验，本专题不改动其结论，只在自身条文范围内使用现行条号。

逐字基准三方核对：官方现行全文（中国人大网 npc.gov.cn 2025-06-27 公布全文，含通过/修正/修订沿革、
主席令第四十九号与目录六章）、仓库固定镜像 CnLawNational.N.Administrative.S046
（233 款规范节点／297 条霍菲尔德规范，i_89—i_136 对应 s_61—s_89，48 条逐字引文）
与 corpus/national/cn_04_046/articles 逐条语料；48 条镜像引文全部为逐条语料归一化子串，
每条 source.quotation 均为镜像真实逐字引文，不虚构镜像不存在的字句。第61、63、65、67、71、72、73、
75、77、81、83、84条引导句等处的分项列举或「其他」兜底项，
在镜像中仅以 conditions 摘要或引导句记录，其余字句只在范围说明、externalFacts、
中英映射与 PR 正文披露，不写入镜像外引文。

本区间均为法定罚则档次规范，无纯宣示性、倡导性与鼓励性条款需要排除；48 条镜像真实逐字引文
逐引文一一对应建立实质语义模型。

反隐藏冲突铁律：范围外返回未定、不编码为禁止；「可以」裁量授权（可以并处、可以吊销、可以同时责令）
与「处」「责令」羁束义务分列、授权不编码为羁束义务；违反国家规定、造成危害、不听劝阻、
未经批准、明知、造成后果、经依法劝阻调解处理未能制止等作明确必要条或合取失败关闭门控，必要条未获确证时
返回未定、不越级；法定但书、转致、条文指代与择一授权作独立门控、独立分量或由外部核定，
不否定一般规则；开放列举、兜底与开放概念由外部事实核定，不臆断穷尽、不建有限枚举；
同条多款按主体、场所、对象或行为类型分列、不互推；术语相对性按法按条按款限定作用域；
多分量输出逐分量锁死且互不推导。
三值语义复用 CnLaw.Kernel.Organization 的 FactStatus 强克莱尼（合取 negated 主导、析取 established 主导）。
期限（六个月至一年以内、一年以内、五日以上十日以下、十日以上十五日以下等）、
金额（五百元、一千元、二千元、三千元、五千元）、数量（五百株、二百克、十克）、情节较轻／较重／严重分档与倍数比例措辞
由外部核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核，不硬编码天数、月数、年数、
金额整数分或周期，不以裸 Nat 表达日期。

架构：全部实质定义均标记语义模型属性并直接绑定 LegalModel 与 LawSource.SourceText，
source 用集中版别家族 .fromFamily 绑定 v2025 版别与普通条号（不写字面版别身份）；
本模块不导入国家语料层、规范核验层或生成层模块；
不含任何未证成的占位声明、公理声明与模块顶层递归上限放宽。
按 article_dedup_index.py --lookup 落入唯一权威目录 CnLaw/Semantics/Administrative/PublicSecurityPenalty；
同法既有登记仅第27、47—60、90—95、102—107、111—116、123—130 条，在审同法专题覆盖第1—26 条与第28—46 条，
本区间零覆盖；同题 CLOSED 未合并 PR（第61至74条、第75至89条两件）不构成在审或已合并冲突，
按现行规范重做并合批；全量 3284 个 PR 标题与 103 个 OPEN PR 正文逐候选核查无隐性条款主张；
三层查重零冲突，未认领。
-/

namespace CnLaw.Semantics.Administrative.PublicSecurityPenalty.ObstructionOfSocialAdministrationPenalties
open CnLaw CnLaw.Organization

-- anti-false-negative-ok: 本专题第61—89条逐条罚则的拘留日数、罚款金额、数量阈值与六个月至一年以内、一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 有下列行为之一的，处警告或者五百元以下罚款；情节严重的，处五日以上十日以下拘留，可以并处一千元以下罚款 -/
@[legal_model] def art61ObstructingOfficialDutiesPenaltyTiers : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 61) "1"
       "有下列行为之一的，处警告或者五百元以下罚款；情节严重的，处五日以上十日以下拘留，可以并处一千元以下罚款："
     methods := [.literal, .systematic]
     conclusion := "有下列行为之一的，处警告或者五百元以下罚款；情节严重的，处五日以上十日以下拘留，可以并处一千元以下罚款"
     scopeNote := "第61条第1款以拒不执行人民政府在紧急状态情况下依法发布的决定命令、阻碍国家机关工作人员依法执行职务、阻碍执行紧急任务的消防车救护车工程抢险车警车或者专用船舶通行、强行冲闯公安机关设置的警戒带警戒区或者检查点四项行为之一作门控，四项为开放列举由外部核定、不臆断穷尽；触发警告或者五百元以下罚款、情节严重的处五日以上十日以下拘留可以并处一千元以下罚款，情节严重分档由外部核定，可以并处罚款为裁量授权不编码为羁束义务。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否有条文所列四项阻碍执行职务行为之一", "是否按基本档次或者情节严重档次处罚", "是否并处一千元以下罚款"] },
   fun oneOfFourListedObstructionActs warningFineOrAggravatedDetentionWithOptionalFine => if oneOfFourListedObstructionActs = .established then warningFineOrAggravatedDetentionWithOptionalFine else .undetermined⟩

-- anti-false-negative-ok: 本专题第61—89条逐条罚则的拘留日数、罚款金额、数量阈值与六个月至一年以内、一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 阻碍人民警察依法执行职务的，从重处罚 -/
@[legal_model] def art61ObstructingPeoplePoliceAggravatedPenalty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 61) "2"
       "阻碍人民警察依法执行职务的，从重处罚。"
     methods := [.literal, .systematic]
     conclusion := "阻碍人民警察依法执行职务的，从重处罚"
     scopeNote := "第61条第2款以阻碍人民警察依法执行职务作加重触发门控，从重处罚的幅度与档位由外部核定、不与第1款基本档次互推；依法执行职务为明文前提要件由外部核定，未获确证时返回未定不越级。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否阻碍人民警察依法执行职务", "是否在法定档次内从重处罚"] },
   fun obstructingPeoplePoliceLawfulDuties aggravatedPenaltyWithinStatutoryTier => if obstructingPeoplePoliceLawfulDuties = .established then aggravatedPenaltyWithinStatutoryTier else .undetermined⟩

-- anti-false-negative-ok: 本专题第61—89条逐条罚则的拘留日数、罚款金额、数量阈值与六个月至一年以内、一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 冒充国家机关工作人员招摇撞骗的，处十日以上十五日以下拘留，可以并处一千元以下罚款；情节较轻的，处五日以上十日以下拘留 -/
@[legal_model] def art62ImpersonatingStatePersonnelPenaltyTiers : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 62) "1"
       "冒充国家机关工作人员招摇撞骗的，处十日以上十五日以下拘留，可以并处一千元以下罚款；情节较轻的，处五日以上十日以下拘留。"
     methods := [.literal, .systematic]
     conclusion := "冒充国家机关工作人员招摇撞骗的，处十日以上十五日以下拘留，可以并处一千元以下罚款；情节较轻的，处五日以上十日以下拘留"
     scopeNote := "第62条第1款以冒充国家机关工作人员招摇撞骗作门控，触发十日以上十五日以下拘留可以并处一千元以下罚款、情节较轻的处五日以上十日以下拘留；情节较轻分档由外部核定，可以并处罚款为裁量授权不编码为羁束义务。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否冒充国家机关工作人员招摇撞骗", "是否按基本档次或者情节较轻档次处罚", "是否并处一千元以下罚款"] },
   fun impersonatingStateOrganPersonnelForFraud detentionWithOptionalFineOrLightTier => if impersonatingStateOrganPersonnelForFraud = .established then detentionWithOptionalFineOrLightTier else .undetermined⟩

-- anti-false-negative-ok: 本专题第61—89条逐条罚则的拘留日数、罚款金额、数量阈值与六个月至一年以内、一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 冒充军警人员招摇撞骗的，从重处罚 -/
@[legal_model] def art62ImpersonatingMilitaryPoliceAggravatedPenalty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 62) "2"
       "冒充军警人员招摇撞骗的，从重处罚。"
     methods := [.literal, .systematic]
     conclusion := "冒充军警人员招摇撞骗的，从重处罚"
     scopeNote := "第62条第2款以冒充军警人员招摇撞骗作加重触发门控，从重处罚的幅度与档位由外部核定、不与第1款及第3款档次互推；冒充对象身份由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否冒充军警人员招摇撞骗", "是否在法定档次内从重处罚"] },
   fun impersonatingMilitaryOrPolicePersonnelForFraud aggravatedPenaltyWithinStatutoryTier => if impersonatingMilitaryOrPolicePersonnelForFraud = .established then aggravatedPenaltyWithinStatutoryTier else .undetermined⟩

-- anti-false-negative-ok: 本专题第61—89条逐条罚则的拘留日数、罚款金额、数量阈值与六个月至一年以内、一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 盗用、冒用个人、组织的身份、名义或者以其他虚假身份招摇撞骗的，处五日以下拘留或者一千元以下罚款；情节较重的，处五日以上十日以下拘留，可以并处一千元以下罚款 -/
@[legal_model] def art62UsurpingIdentityOrFalseIdentityPenaltyTiers : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 62) "3"
       "盗用、冒用个人、组织的身份、名义或者以其他虚假身份招摇撞骗的，处五日以下拘留或者一千元以下罚款；情节较重的，处五日以上十日以下拘留，可以并处一千元以下罚款。"
     methods := [.literal, .systematic]
     conclusion := "盗用、冒用个人、组织的身份、名义或者以其他虚假身份招摇撞骗的，处五日以下拘留或者一千元以下罚款；情节较重的，处五日以上十日以下拘留，可以并处一千元以下罚款"
     scopeNote := "第62条第3款以盗用冒用个人组织的身份名义或者以其他虚假身份招摇撞骗作门控，含其他虚假身份兜底项的开放列举由外部核定、不臆断穷尽；触发五日以下拘留或者一千元以下罚款、情节较重的处五日以上十日以下拘留可以并处一千元以下罚款，情节较重分档由外部核定，可以并处罚款为裁量授权不编码为羁束义务。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否盗用冒用身份名义或者以其他虚假身份招摇撞骗", "是否按基本档次或者情节较重档次处罚", "是否并处一千元以下罚款"] },
   fun usurpingPersonalOrOrganizationalIdentityOrOtherFalseIdentity detentionOrFineOrAggravatedTierWithOptionalFine => if usurpingPersonalOrOrganizationalIdentityOrOtherFalseIdentity = .established then detentionOrFineOrAggravatedTierWithOptionalFine else .undetermined⟩

-- anti-false-negative-ok: 本专题第61—89条逐条罚则的拘留日数、罚款金额、数量阈值与六个月至一年以内、一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 有下列行为之一的，处十日以上十五日以下拘留，可以并处五千元以下罚款；情节较轻的，处五日以上十日以下拘留，可以并处三千元以下罚款 -/
@[legal_model] def art63ForgeryAndTradingOfficialDocumentsSealsPenaltyTiers : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 63) "1"
       "有下列行为之一的，处十日以上十五日以下拘留，可以并处五千元以下罚款；情节较轻的，处五日以上十日以下拘留，可以并处三千元以下罚款："
     methods := [.literal, .systematic]
     conclusion := "有下列行为之一的，处十日以上十五日以下拘留，可以并处五千元以下罚款；情节较轻的，处五日以上十日以下拘留，可以并处三千元以下罚款"
     scopeNote := "第63条以伪造变造买卖国家机关人民团体企业事业单位或者其他组织的公文证件证明文件印章、出租出借供他人非法使用、买卖使用伪造变造件、伪造变造倒卖车票船票航空客票文艺演出票体育比赛入场券或者其他有价票证凭证、伪造变造船舶户牌或者涂改船舶发动机号码五项行为之一作门控，含其他有价票证凭证兜底项的开放列举由外部核定、不臆断穷尽；触发十日以上十五日以下拘留可以并处五千元以下罚款、情节较轻的处五日以上十日以下拘留可以并处三千元以下罚款，两处可以并处罚款均为裁量授权不编码为羁束义务，情节较轻分档由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否有条文所列五项公文证件印章或者有价票证行为之一", "是否按基本档次或者情节较轻档次处罚", "是否并处罚款"] },
   fun oneOfFiveListedDocumentSealOrTicketActs detentionWithOptionalFineOrLightTierWithOptionalFine => if oneOfFiveListedDocumentSealOrTicketActs = .established then detentionWithOptionalFineOrLightTierWithOptionalFine else .undetermined⟩

-- anti-false-negative-ok: 本专题第61—89条逐条罚则的拘留日数、罚款金额、数量阈值与六个月至一年以内、一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 船舶擅自进入、停靠国家禁止、限制进入的水域或者岛屿的，对船舶负责人及有关责任人员处一千元以上二千元以下罚款；情节严重的，处五日以下拘留，可以并处二千元以下罚款 -/
@[legal_model] def art64ShipUnauthorizedEntryIntoRestrictedWaters : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 64) "1"
       "船舶擅自进入、停靠国家禁止、限制进入的水域或者岛屿的，对船舶负责人及有关责任人员处一千元以上二千元以下罚款；情节严重的，处五日以下拘留，可以并处二千元以下罚款。"
     methods := [.literal, .systematic]
     conclusion := "船舶擅自进入、停靠国家禁止、限制进入的水域或者岛屿的，对船舶负责人及有关责任人员处一千元以上二千元以下罚款；情节严重的，处五日以下拘留，可以并处二千元以下罚款"
     scopeNote := "第64条以船舶擅自进入停靠国家禁止限制进入的水域或者岛屿作门控，对船舶负责人及有关责任人员处一千元以上二千元以下罚款、情节严重的处五日以下拘留可以并处二千元以下罚款；禁止限制水域范围与责任人员范围由外部核定，情节严重分档由外部核定，可以并处罚款为裁量授权不编码为羁束义务。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["船舶是否擅自进入停靠国家禁止限制进入的水域或者岛屿", "是否按基本罚款档次或者情节严重档次处罚", "是否并处二千元以下罚款"] },
   fun shipUnauthorizedEntryOrBerthingInProhibitedOrRestrictedWaters fineOrAggravatedDetentionWithOptionalFine => if shipUnauthorizedEntryOrBerthingInProhibitedOrRestrictedWaters = .established then fineOrAggravatedDetentionWithOptionalFine else .undetermined⟩

-- anti-false-negative-ok: 本专题第61—89条逐条罚则的拘留日数、罚款金额、数量阈值与六个月至一年以内、一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 有下列行为之一的，处十日以上十五日以下拘留，可以并处五千元以下罚款；情节较轻的，处五日以上十日以下拘留或者一千元以上三千元以下罚款 -/
@[legal_model] def art65UnregisteredSocialOrganizationActivitiesPenaltyTiers : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 65) "1"
       "有下列行为之一的，处十日以上十五日以下拘留，可以并处五千元以下罚款；情节较轻的，处五日以上十日以下拘留或者一千元以上三千元以下罚款："
     methods := [.literal, .systematic]
     conclusion := "有下列行为之一的，处十日以上十五日以下拘留，可以并处五千元以下罚款；情节较轻的，处五日以上十日以下拘留或者一千元以上三千元以下罚款"
     scopeNote := "第65条第1款以违反国家规定未经注册登记以社会组织名义进行活动被取缔后仍进行活动、被依法撤销登记或者吊销登记证书的社会组织仍以原名义进行活动、未经许可擅自经营按照国家规定需要由公安机关许可的行业三项行为之一作门控，三项为开放列举由外部核定；违反国家规定与被取缔后仍进行活动、未经许可均为明确必要条件由外部核定，未获确证时返回未定不越级；触发拘留可以并处罚款与情节较轻档次，可以并处罚款为裁量授权不编码为羁束义务。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否有条文所列三项未经登记或者未经许可经营行为之一", "是否按基本档次或者情节较轻档次处罚", "是否并处五千元以下罚款"] },
   fun oneOfThreeListedUnregisteredOrUnlicensedOperationActs detentionWithOptionalFineOrLightTier => if oneOfThreeListedUnregisteredOrUnlicensedOperationActs = .established then detentionWithOptionalFineOrLightTier else .undetermined⟩

-- anti-false-negative-ok: 本专题第61—89条逐条罚则的拘留日数、罚款金额、数量阈值与六个月至一年以内、一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 有前款第三项行为的，予以取缔。被取缔一年以内又实施的，处十日以上十五日以下拘留，并处三千元以上五千元以下罚款 -/
@[legal_model] def art65BanAndRepeatViolationWithinOneYearPenalty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 65) "2"
       "有前款第三项行为的，予以取缔。被取缔一年以内又实施的，处十日以上十五日以下拘留，并处三千元以上五千元以下罚款。"
     methods := [.literal, .systematic]
     conclusion := "有前款第三项行为的，予以取缔。被取缔一年以内又实施的，处十日以上十五日以下拘留，并处三千元以上五千元以下罚款"
     scopeNote := "第65条第2款以有前款第三项行为与予以取缔后一年以内又实施两项合取作失败关闭门控，取缔与一年以内又实施为程序及期间必要条由外部核定、未获确证时返回未定不越级；触发取缔并触发十日以上十五日以下拘留并处三千元以上五千元以下罚款，并处罚款为羁束义务与第1款可以并处罚款的裁量授权分列、不互推，一年以内期限措辞衔接公历期间内核。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否有前款第三项未经许可擅自经营行为", "被取缔一年以内是否又实施", "是否予以取缔并按并处档次处罚"] },
   fun thirdItemUnlicensedOperation reimplementationWithinOneYearAfterBan banAndMandatoryDetentionWithMandatoryFine => if (thirdItemUnlicensedOperation).and (reimplementationWithinOneYearAfterBan) = .established then banAndMandatoryDetentionWithMandatoryFine else .undetermined⟩

-- anti-false-negative-ok: 本专题第61—89条逐条罚则的拘留日数、罚款金额、数量阈值与六个月至一年以内、一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 取得公安机关许可的经营者，违反国家有关管理规定，情节严重的，公安机关可以吊销许可证件 -/
@[legal_model] def art65DiscretionaryLicenseRevocationForSeriousViolation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 65) "3"
       "取得公安机关许可的经营者，违反国家有关管理规定，情节严重的，公安机关可以吊销许可证件。"
     methods := [.literal, .systematic]
     conclusion := "取得公安机关许可的经营者，违反国家有关管理规定，情节严重的，公安机关可以吊销许可证件"
     scopeNote := "第65条第3款以取得公安机关许可的经营者、违反国家有关管理规定、情节严重三项合取作失败关闭门控，三项均为明确必要条件由外部核定、未获确证时返回未定不越级；触发公安机关可以吊销许可证件，可以吊销为裁量授权不编码为羁束义务，也不外推为当然吊销。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否取得公安机关许可的经营者", "是否违反国家有关管理规定", "是否情节严重且公安机关裁量吊销许可证件"] },
   fun licensedOperatorOfPublicSecurityLicensedIndustry violationOfStateAdministrativeRules seriousCircumstances discretionaryLicenseRevocation => if ((licensedOperatorOfPublicSecurityLicensedIndustry).and (violationOfStateAdministrativeRules)).and (seriousCircumstances) = .established then discretionaryLicenseRevocation else .undetermined⟩

-- anti-false-negative-ok: 本专题第61—89条逐条罚则的拘留日数、罚款金额、数量阈值与六个月至一年以内、一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 煽动、策划非法集会、游行、示威，不听劝阻的，处十日以上十五日以下拘留 -/
@[legal_model] def art66InstigatingUnlawfulAssemblyNotListeningToDissuasion : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 66) "1"
       "煽动、策划非法集会、游行、示威，不听劝阻的，处十日以上十五日以下拘留。"
     methods := [.literal, .systematic]
     conclusion := "煽动、策划非法集会、游行、示威，不听劝阻的，处十日以上十五日以下拘留"
     scopeNote := "第66条以煽动策划非法集会游行示威与不听劝阻两项合取作失败关闭门控，不听劝阻为明文程序必要条由外部核定、未获确证时返回未定不越级；触发十日以上十五日以下拘留，拘留档次由外部核定，不外推为已听劝阻时仍处罚。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否煽动策划非法集会游行示威", "是否不听劝阻", "是否处十日以上十五日以下拘留"] },
   fun instigatingOrPlanningUnlawfulAssemblyProcessionOrDemonstration notListeningToDissuasion detentionTenToFifteenDays => if (instigatingOrPlanningUnlawfulAssemblyProcessionOrDemonstration).and (notListeningToDissuasion) = .established then detentionTenToFifteenDays else .undetermined⟩

-- anti-false-negative-ok: 本专题第61—89条逐条罚则的拘留日数、罚款金额、数量阈值与六个月至一年以内、一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 从事旅馆业经营活动不按规定登记住宿人员姓名、有效身份证件种类和号码等信息的，或者为身份不明、拒绝登记身份信息的人提供住宿服务的，对其直接负责的主管人员和其他直接责任人员处五百元以上一千元以下罚款；情节较轻的，处警告或者五百元以下罚款 -/
@[legal_model] def art67HotelRegistrationOmissionPenaltyTiers : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 67) "1"
       "从事旅馆业经营活动不按规定登记住宿人员姓名、有效身份证件种类和号码等信息的，或者为身份不明、拒绝登记身份信息的人提供住宿服务的，对其直接负责的主管人员和其他直接责任人员处五百元以上一千元以下罚款；情节较轻的，处警告或者五百元以下罚款。"
     methods := [.literal, .systematic]
     conclusion := "从事旅馆业经营活动不按规定登记住宿人员姓名、有效身份证件种类和号码等信息的，或者为身份不明、拒绝登记身份信息的人提供住宿服务的，对其直接负责的主管人员和其他直接责任人员处五百元以上一千元以下罚款；情节较轻的，处警告或者五百元以下罚款"
     scopeNote := "第67条第1款以从事旅馆业经营活动不按规定登记住宿人员姓名有效身份证件种类和号码等信息、或者为身份不明拒绝登记身份信息的人提供住宿服务作择一门控，两类行为由外部核定；对其直接负责的主管人员和其他直接责任人员处五百元以上一千元以下罚款、情节较轻的处警告或者五百元以下罚款，责任人员范围与情节较轻分档由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否有不按规定登记住宿信息或者为身份不明拒绝登记者提供住宿服务的行为", "是否按基本罚款档次或者情节较轻档次处罚", "直接负责的主管人员和其他直接责任人员范围"] },
   fun hotelRegistrationOmissionOrServingUnidentifiedGuests fineOrLightWarningFineTier => if hotelRegistrationOmissionOrServingUnidentifiedGuests = .established then fineOrLightWarningFineTier else .undetermined⟩

-- anti-false-negative-ok: 本专题第61—89条逐条罚则的拘留日数、罚款金额、数量阈值与六个月至一年以内、一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 实施前款行为，妨害反恐怖主义工作进行，违反《中华人民共和国反恐怖主义法》规定的，依照其规定处罚 -/
@[legal_model] def art67CounterTerrorismLawReferral : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 67) "2"
       "实施前款行为，妨害反恐怖主义工作进行，违反《中华人民共和国反恐怖主义法》规定的，依照其规定处罚。"
     methods := [.literal, .systematic]
     conclusion := "实施前款行为，妨害反恐怖主义工作进行，违反《中华人民共和国反恐怖主义法》规定的，依照其规定处罚"
     scopeNote := "第67条第2款以实施前款行为、妨害反恐怖主义工作进行、违反反恐怖主义法规定三项合取作失败关闭门控，三项均为明确必要条件由外部核定、未获确证时返回未定不越级；触发依照其规定处罚的转致，转致条文与处罚内容由外部核定，不与第1款法定罚款档次互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否实施前款旅馆业登记违法行为", "是否妨害反恐怖主义工作进行", "是否违反反恐怖主义法规定并依照其规定处罚"] },
   fun firstParagraphHotelRegistrationOmission hinderingCounterTerrorismWork violatingCounterTerrorismLaw referralPunishmentUnderCounterTerrorismLaw => if ((firstParagraphHotelRegistrationOmission).and (hinderingCounterTerrorismWork)).and (violatingCounterTerrorismLaw) = .established then referralPunishmentUnderCounterTerrorismLaw else .undetermined⟩

-- anti-false-negative-ok: 本专题第61—89条逐条罚则的拘留日数、罚款金额、数量阈值与六个月至一年以内、一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 从事旅馆业经营活动有下列行为之一的，对其直接负责的主管人员和其他直接责任人员处一千元以上三千元以下罚款；情节严重的，处五日以下拘留，可以并处三千元以上五千元以下罚款 -/
@[legal_model] def art67HotelKnowingOmissionPenaltyTiers : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 67) "3"
       "从事旅馆业经营活动有下列行为之一的，对其直接负责的主管人员和其他直接责任人员处一千元以上三千元以下罚款；情节严重的，处五日以下拘留，可以并处三千元以上五千元以下罚款："
     methods := [.literal, .systematic]
     conclusion := "从事旅馆业经营活动有下列行为之一的，对其直接负责的主管人员和其他直接责任人员处一千元以上三千元以下罚款；情节严重的，处五日以下拘留，可以并处三千元以上五千元以下罚款"
     scopeNote := "第67条第3款以明知住宿人员违反规定将危险物质带入住宿区域不予制止、明知住宿人员是犯罪嫌疑人员或者被公安机关通缉的人员不向公安机关报告、明知住宿人员利用旅馆实施犯罪活动不向公安机关报告三项行为之一作门控，三项为开放列举由外部核定；明知与不予制止不报告由外部核定，触发一千元以上三千元以下罚款、情节严重的处五日以下拘留可以并处三千元以上五千元以下罚款，情节严重分档由外部核定，可以并处罚款为裁量授权不编码为羁束义务。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否有条文所列三项明知而不制止或者不报告行为之一", "是否按基本罚款档次或者情节严重档次处罚", "是否并处罚款"] },
   fun oneOfThreeListedHotelKnowingOmissionActs fineOrAggravatedDetentionWithOptionalFine => if oneOfThreeListedHotelKnowingOmissionActs = .established then fineOrAggravatedDetentionWithOptionalFine else .undetermined⟩

-- anti-false-negative-ok: 本专题第61—89条逐条罚则的拘留日数、罚款金额、数量阈值与六个月至一年以内、一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 房屋出租人将房屋出租给身份不明、拒绝登记身份信息的人的，或者不按规定登记承租人姓名、有效身份证件种类和号码等信息的，处五百元以上一千元以下罚款；情节较轻的，处警告或者五百元以下罚款 -/
@[legal_model] def art68LandlordRegistrationOmissionPenaltyTiers : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 68) "1"
       "房屋出租人将房屋出租给身份不明、拒绝登记身份信息的人的，或者不按规定登记承租人姓名、有效身份证件种类和号码等信息的，处五百元以上一千元以下罚款；情节较轻的，处警告或者五百元以下罚款。"
     methods := [.literal, .systematic]
     conclusion := "房屋出租人将房屋出租给身份不明、拒绝登记身份信息的人的，或者不按规定登记承租人姓名、有效身份证件种类和号码等信息的，处五百元以上一千元以下罚款；情节较轻的，处警告或者五百元以下罚款"
     scopeNote := "第68条第1款以房屋出租人将房屋出租给身份不明拒绝登记身份信息的人、或者不按规定登记承租人姓名有效身份证件种类和号码等信息作择一门控，两类行为由外部核定；触发五百元以上一千元以下罚款、情节较轻的处警告或者五百元以下罚款，情节较轻分档由外部核定，与第67条第1款旅馆业按主体类型分列、不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["房屋出租人是否有出租给身份不明者或者不按规定登记承租人信息的行为", "是否按基本罚款档次或者情节较轻档次处罚"] },
   fun landlordLettingToUnidentifiedTenantOrRegistrationOmission fineOrLightWarningFineTier => if landlordLettingToUnidentifiedTenantOrRegistrationOmission = .established then fineOrLightWarningFineTier else .undetermined⟩

-- anti-false-negative-ok: 本专题第61—89条逐条罚则的拘留日数、罚款金额、数量阈值与六个月至一年以内、一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 房屋出租人明知承租人利用出租房屋实施犯罪活动，不向公安机关报告的，处一千元以上三千元以下罚款；情节严重的，处五日以下拘留，可以并处三千元以上五千元以下罚款 -/
@[legal_model] def art68LandlordFailureToReportTenantCrimePenaltyTiers : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 68) "2"
       "房屋出租人明知承租人利用出租房屋实施犯罪活动，不向公安机关报告的，处一千元以上三千元以下罚款；情节严重的，处五日以下拘留，可以并处三千元以上五千元以下罚款。"
     methods := [.literal, .systematic]
     conclusion := "房屋出租人明知承租人利用出租房屋实施犯罪活动，不向公安机关报告的，处一千元以上三千元以下罚款；情节严重的，处五日以下拘留，可以并处三千元以上五千元以下罚款"
     scopeNote := "第68条第2款以房屋出租人明知承租人利用出租房屋实施犯罪活动与不向公安机关报告两项合取作失败关闭门控，明知与不报告均为明确必要条由外部核定、未获确证时返回未定不越级；触发一千元以上三千元以下罚款、情节严重的处五日以下拘留可以并处三千元以上五千元以下罚款，情节严重分档由外部核定，可以并处罚款为裁量授权不编码为羁束义务。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["房屋出租人是否明知承租人利用出租房屋实施犯罪活动", "是否不向公安机关报告", "是否按基本罚款档次或者情节严重档次处罚"] },
   fun landlordKnowingTenantUsesPremisesForCrime failureToReportToPublicSecurityOrgan fineOrAggravatedDetentionWithOptionalFine => if (landlordKnowingTenantUsesPremisesForCrime).and (failureToReportToPublicSecurityOrgan) = .established then fineOrAggravatedDetentionWithOptionalFine else .undetermined⟩

-- anti-false-negative-ok: 本专题第61—89条逐条罚则的拘留日数、罚款金额、数量阈值与六个月至一年以内、一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 娱乐场所和公章刻制、机动车修理、报废机动车回收行业经营者违反法律法规关于要求登记信息的规定，不登记信息的，处警告；拒不改正或者造成后果的，对其直接负责的主管人员和其他直接责任人员处五日以下拘留或者三千元以下罚款 -/
@[legal_model] def art69SpecialTradeInformationRegistrationOmissionPenaltyTiers : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 69) "1"
       "娱乐场所和公章刻制、机动车修理、报废机动车回收行业经营者违反法律法规关于要求登记信息的规定，不登记信息的，处警告；拒不改正或者造成后果的，对其直接负责的主管人员和其他直接责任人员处五日以下拘留或者三千元以下罚款。"
     methods := [.literal, .systematic]
     conclusion := "娱乐场所和公章刻制、机动车修理、报废机动车回收行业经营者违反法律法规关于要求登记信息的规定，不登记信息的，处警告；拒不改正或者造成后果的，对其直接负责的主管人员和其他直接责任人员处五日以下拘留或者三千元以下罚款"
     scopeNote := "第69条以娱乐场所和公章刻制机动车修理报废机动车回收行业经营者违反法律法规关于要求登记信息的规定不登记信息与拒不改正或者造成后果两项合取作失败关闭门控，违反法律法规为转致由外部核定，拒不改正或者造成后果为择一必要条由外部核定、未获确证时返回未定不越级；前段处警告、后段对直接负责的主管人员和其他直接责任人员处五日以下拘留或者三千元以下罚款，责任人员范围由外部核定，警告与后段处置按阶段分列、不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["特定行业经营者是否违反法律法规关于要求登记信息的规定不登记信息", "是否拒不改正或者造成后果", "是否对直接负责人员处拘留或者罚款"] },
   fun specialTradeOperatorViolatingInformationRegistrationRules refusalToCorrectOrCausingConsequences warningOrDetentionFineForResponsiblePersons => if (specialTradeOperatorViolatingInformationRegistrationRules).and (refusalToCorrectOrCausingConsequences) = .established then warningOrDetentionFineForResponsiblePersons else .undetermined⟩

-- anti-false-negative-ok: 本专题第61—89条逐条罚则的拘留日数、罚款金额、数量阈值与六个月至一年以内、一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 非法安装、使用、提供窃听、窃照专用器材的，处五日以下拘留或者一千元以上三千元以下罚款；情节较重的，处五日以上十日以下拘留，并处三千元以上五千元以下罚款 -/
@[legal_model] def art70IllegalSurveillanceDevicesPenaltyTiers : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 70) "1"
       "非法安装、使用、提供窃听、窃照专用器材的，处五日以下拘留或者一千元以上三千元以下罚款；情节较重的，处五日以上十日以下拘留，并处三千元以上五千元以下罚款。"
     methods := [.literal, .systematic]
     conclusion := "非法安装、使用、提供窃听、窃照专用器材的，处五日以下拘留或者一千元以上三千元以下罚款；情节较重的，处五日以上十日以下拘留，并处三千元以上五千元以下罚款"
     scopeNote := "第70条以非法安装使用提供窃听窃照专用器材作门控，器材种类由外部核定；触发五日以下拘留或者一千元以上三千元以下罚款、情节较重的处五日以上十日以下拘留并处三千元以上五千元以下罚款，情节较重分档由外部核定，并处罚款为羁束义务与基本档择一处罚分列、不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否非法安装使用提供窃听窃照专用器材", "是否按基本档次或者情节较重档次处罚"] },
   fun illegalInstallingUsingOrProvidingSurveillanceDevices detentionOrFineOrAggravatedDetentionWithMandatoryFine => if illegalInstallingUsingOrProvidingSurveillanceDevices = .established then detentionOrFineOrAggravatedDetentionWithMandatoryFine else .undetermined⟩

-- anti-false-negative-ok: 本专题第61—89条逐条罚则的拘留日数、罚款金额、数量阈值与六个月至一年以内、一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 有下列行为之一的，处一千元以上三千元以下罚款；情节严重的，处五日以上十日以下拘留，并处一千元以上三千元以下罚款 -/
@[legal_model] def art71PawnAndRecyclingViolationsPenaltyTiers : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 71) "1"
       "有下列行为之一的，处一千元以上三千元以下罚款；情节严重的，处五日以上十日以下拘留，并处一千元以上三千元以下罚款："
     methods := [.literal, .systematic]
     conclusion := "有下列行为之一的，处一千元以上三千元以下罚款；情节严重的，处五日以上十日以下拘留，并处一千元以上三千元以下罚款"
     scopeNote := "第71条以典当业工作人员承接典当物品不查验有关证明不履行登记手续或者违反国家规定对明知是违法犯罪嫌疑人赃物而不向公安机关报告、违反国家规定收购铁路油田供电电信矿山水利测量和城市公用设施等废旧专用器材、收购公安机关通报寻查的赃物或者有赃物嫌疑的物品、收购国家禁止收购的其他物品四项行为之一作门控，含等其他物品与等废旧专用器材的开放列举由外部核定、不臆断穷尽；触发一千元以上三千元以下罚款、情节严重的处五日以上十日以下拘留并处一千元以上三千元以下罚款，情节严重分档由外部核定，并处罚款为羁束义务。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否有条文所列四项典当业或者收购行为之一", "是否按基本罚款档次或者情节严重档次处罚"] },
   fun oneOfFourListedPawnOrRecyclingViolations fineOrAggravatedDetentionWithMandatoryFine => if oneOfFourListedPawnOrRecyclingViolations = .established then fineOrAggravatedDetentionWithMandatoryFine else .undetermined⟩

-- anti-false-negative-ok: 本专题第61—89条逐条罚则的拘留日数、罚款金额、数量阈值与六个月至一年以内、一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 有下列行为之一的，处五日以上十日以下拘留，可以并处一千元以下罚款；情节较轻的，处警告或者一千元以下罚款 -/
@[legal_model] def art72EvidenceAndSeizedPropertyInterferencePenaltyTiers : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 72) "1"
       "有下列行为之一的，处五日以上十日以下拘留，可以并处一千元以下罚款；情节较轻的，处警告或者一千元以下罚款："
     methods := [.literal, .systematic]
     conclusion := "有下列行为之一的，处五日以上十日以下拘留，可以并处一千元以下罚款；情节较轻的，处警告或者一千元以下罚款"
     scopeNote := "第72条以隐藏转移变卖擅自使用或者损毁行政执法机关依法扣押查封冻结扣留先行登记保存的财物、伪造隐匿毁灭证据或者提供虚假证言谎报案情影响行政执法机关依法办案、明知是赃物而窝藏转移或者代为销售、被依法执行管制剥夺政治权利或者在缓刑暂予监外执行中的罪犯或者被依法采取刑事强制措施的人有违反法律行政法规或者国务院有关部门监督管理规定的行为四项行为之一作门控，四项为开放列举由外部核定；影响依法办案与明知由外部核定，触发五日以上十日以下拘留可以并处一千元以下罚款、情节较轻的处警告或者一千元以下罚款，情节较轻分档由外部核定，可以并处罚款为裁量授权不编码为羁束义务。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否有条文所列四项证据财物赃物或者监管违反行为之一", "是否按基本档次或者情节较轻档次处罚", "是否并处罚款"] },
   fun oneOfFourListedEvidenceOrSeizedPropertyActs detentionWithOptionalFineOrLightTier => if oneOfFourListedEvidenceOrSeizedPropertyActs = .established then detentionWithOptionalFineOrLightTier else .undetermined⟩

-- anti-false-negative-ok: 本专题第61—89条逐条罚则的拘留日数、罚款金额、数量阈值与六个月至一年以内、一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 有下列行为之一的，处警告或者一千元以下罚款；情节较重的，处五日以上十日以下拘留，可以并处一千元以下罚款 -/
@[legal_model] def art73ViolationOfProhibitionOrdersPenaltyTiers : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 73) "1"
       "有下列行为之一的，处警告或者一千元以下罚款；情节较重的，处五日以上十日以下拘留，可以并处一千元以下罚款："
     methods := [.literal, .systematic]
     conclusion := "有下列行为之一的，处警告或者一千元以下罚款；情节较重的，处五日以上十日以下拘留，可以并处一千元以下罚款"
     scopeNote := "第73条以违反人民法院刑事判决中的禁止令或者职业禁止决定、拒不执行公安机关依照反家庭暴力法妇女权益保障法出具的禁止家庭暴力告诫书禁止性骚扰告诫书、违反监察机关在监察工作中司法机关在刑事诉讼中依法采取的禁止接触证人鉴定人被害人及其近亲属保护措施三项行为之一作门控，三项为开放列举由外部核定，转致法律与告诫书保护措施范围由外部核定；触发警告或者一千元以下罚款、情节较重的处五日以上十日以下拘留可以并处一千元以下罚款，情节较重分档由外部核定，可以并处罚款为裁量授权不编码为羁束义务。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否有条文所列三项违反禁止令告诫书或者保护措施行为之一", "是否按基本档次或者情节较重档次处罚", "是否并处罚款"] },
   fun oneOfThreeListedProhibitionOrderViolations warningFineOrAggravatedDetentionWithOptionalFine => if oneOfThreeListedProhibitionOrderViolations = .established then warningFineOrAggravatedDetentionWithOptionalFine else .undetermined⟩

-- anti-false-negative-ok: 本专题第61—89条逐条罚则的拘留日数、罚款金额、数量阈值与六个月至一年以内、一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 依法被关押的违法行为人脱逃的，处十日以上十五日以下拘留；情节较轻的，处五日以上十日以下拘留 -/
@[legal_model] def art74EscapeOfLawfullyDetainedOffenderPenaltyTiers : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 74) "1"
       "依法被关押的违法行为人脱逃的，处十日以上十五日以下拘留；情节较轻的，处五日以上十日以下拘留。"
     methods := [.literal, .systematic]
     conclusion := "依法被关押的违法行为人脱逃的，处十日以上十五日以下拘留；情节较轻的，处五日以上十日以下拘留"
     scopeNote := "第74条以依法被关押的违法行为人脱逃作门控，依法被关押状态由外部核定；触发十日以上十五日以下拘留、情节较轻的处五日以上十日以下拘留，情节较轻分档由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否依法被关押的违法行为人脱逃", "是否按基本档次或者情节较轻档次处罚"] },
   fun escapeOfLawfullyDetainedOffender detentionTenToFifteenOrLightTier => if escapeOfLawfullyDetainedOffender = .established then detentionTenToFifteenOrLightTier else .undetermined⟩

-- anti-false-negative-ok: 本专题第61—89条逐条罚则的拘留日数、罚款金额、数量阈值与六个月至一年以内、一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 有下列行为之一的，处警告或者五百元以下罚款；情节较重的，处五日以上十日以下拘留，并处五百元以上一千元以下罚款 -/
@[legal_model] def art75DamageToCulturalRelicsPenaltyTiers : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 75) "1"
       "有下列行为之一的，处警告或者五百元以下罚款；情节较重的，处五日以上十日以下拘留，并处五百元以上一千元以下罚款："
     methods := [.literal, .systematic]
     conclusion := "有下列行为之一的，处警告或者五百元以下罚款；情节较重的，处五日以上十日以下拘留，并处五百元以上一千元以下罚款"
     scopeNote := "第75条以刻划涂污或者以其他方式故意损坏国家保护的文物名胜古迹、违反国家规定在文物保护单位附近进行爆破钻探挖掘等活动危及文物安全两项行为之一作门控，含以其他方式的开放列举由外部核定、不臆断穷尽；违反国家规定与危及文物安全为明确要件由外部核定，触发警告或者五百元以下罚款、情节较重的处五日以上十日以下拘留并处五百元以上一千元以下罚款，情节较重分档由外部核定，并处罚款为羁束义务。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否有条文所列两项损坏文物或者危及文物安全行为之一", "是否按基本档次或者情节较重档次处罚"] },
   fun oneOfTwoListedCulturalRelicsDamageActs warningFineOrAggravatedDetentionWithMandatoryFine => if oneOfTwoListedCulturalRelicsDamageActs = .established then warningFineOrAggravatedDetentionWithMandatoryFine else .undetermined⟩

-- anti-false-negative-ok: 本专题第61—89条逐条罚则的拘留日数、罚款金额、数量阈值与六个月至一年以内、一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 有下列行为之一的，处一千元以上二千元以下罚款；情节严重的，处十日以上十五日以下拘留，可以并处二千元以下罚款 -/
@[legal_model] def art76UnauthorizedDrivingOfVehiclesPenaltyTiers : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 76) "1"
       "有下列行为之一的，处一千元以上二千元以下罚款；情节严重的，处十日以上十五日以下拘留，可以并处二千元以下罚款："
     methods := [.literal, .systematic]
     conclusion := "有下列行为之一的，处一千元以上二千元以下罚款；情节严重的，处十日以上十五日以下拘留，可以并处二千元以下罚款"
     scopeNote := "第76条以偷开他人机动车、未取得驾驶证驾驶或者偷开他人航空器机动船舶两项行为之一作门控，两项由外部核定、未取得驾驶证为明确资格要件由外部核定；触发一千元以上二千元以下罚款、情节严重的处十日以上十五日以下拘留可以并处二千元以下罚款，情节严重分档由外部核定，可以并处罚款为裁量授权不编码为羁束义务。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否有条文所列两项偷开或者无证驾驶行为之一", "是否按基本罚款档次或者情节严重档次处罚", "是否并处罚款"] },
   fun oneOfTwoListedUnauthorizedDrivingActs fineOrAggravatedDetentionWithOptionalFine => if oneOfTwoListedUnauthorizedDrivingActs = .established then fineOrAggravatedDetentionWithOptionalFine else .undetermined⟩

-- anti-false-negative-ok: 本专题第61—89条逐条罚则的拘留日数、罚款金额、数量阈值与六个月至一年以内、一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 有下列行为之一的，处五日以上十日以下拘留；情节严重的，处十日以上十五日以下拘留，可以并处二千元以下罚款 -/
@[legal_model] def art77DesecrationOfTombsAndCorpsePlacementPenaltyTiers : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 77) "1"
       "有下列行为之一的，处五日以上十日以下拘留；情节严重的，处十日以上十五日以下拘留，可以并处二千元以下罚款："
     methods := [.literal, .systematic]
     conclusion := "有下列行为之一的，处五日以上十日以下拘留；情节严重的，处十日以上十五日以下拘留，可以并处二千元以下罚款"
     scopeNote := "第77条以故意破坏污损他人坟墓或者毁坏丢弃他人尸骨骨灰、在公共场所停放尸体或者因停放尸体影响他人正常生活工作秩序不听劝阻两项行为之一作门控，不听劝阻与影响秩序为明确要件由外部核定、未获确证时返回未定不越级，两项为开放列举由外部核定；触发五日以上十日以下拘留、情节严重的处十日以上十五日以下拘留可以并处二千元以下罚款，情节严重分档由外部核定，可以并处罚款为裁量授权不编码为羁束义务。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否有条文所列两项坟墓尸体相关行为之一", "是否按基本档次或者情节严重档次处罚", "是否并处罚款"] },
   fun oneOfTwoListedTombOrCorpseActs detentionOrAggravatedDetentionWithOptionalFine => if oneOfTwoListedTombOrCorpseActs = .established then detentionOrAggravatedDetentionWithOptionalFine else .undetermined⟩

-- anti-false-negative-ok: 本专题第61—89条逐条罚则的拘留日数、罚款金额、数量阈值与六个月至一年以内、一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 卖淫、嫖娼的，处十日以上十五日以下拘留，可以并处五千元以下罚款；情节较轻的，处五日以下拘留或者一千元以下罚款 -/
@[legal_model] def art78ProstitutionPenaltyTiers : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 78) "1"
       "卖淫、嫖娼的，处十日以上十五日以下拘留，可以并处五千元以下罚款；情节较轻的，处五日以下拘留或者一千元以下罚款。"
     methods := [.literal, .systematic]
     conclusion := "卖淫、嫖娼的，处十日以上十五日以下拘留，可以并处五千元以下罚款；情节较轻的，处五日以下拘留或者一千元以下罚款"
     scopeNote := "第78条第1款以卖淫嫖娼作门控，触发十日以上十五日以下拘留可以并处五千元以下罚款、情节较轻的处五日以下拘留或者一千元以下罚款；情节较轻分档由外部核定，可以并处罚款为裁量授权不编码为羁束义务。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否卖淫嫖娼", "是否按基本档次或者情节较轻档次处罚", "是否并处罚款"] },
   fun prostitutionOrVisitingProstitute detentionWithOptionalFineOrLightTier => if prostitutionOrVisitingProstitute = .established then detentionWithOptionalFineOrLightTier else .undetermined⟩

-- anti-false-negative-ok: 本专题第61—89条逐条罚则的拘留日数、罚款金额、数量阈值与六个月至一年以内、一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 在公共场所拉客招嫖的，处五日以下拘留或者一千元以下罚款 -/
@[legal_model] def art78SolicitingInPublicPlacePenalty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 78) "2"
       "在公共场所拉客招嫖的，处五日以下拘留或者一千元以下罚款。"
     methods := [.literal, .systematic]
     conclusion := "在公共场所拉客招嫖的，处五日以下拘留或者一千元以下罚款"
     scopeNote := "第78条第2款以在公共场所拉客招嫖作独立门控，公共场所范围由外部核定；触发五日以下拘留或者一千元以下罚款，与第1款卖淫嫖娼按行为类型分列、不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否在公共场所拉客招嫖", "是否处五日以下拘留或者一千元以下罚款"] },
   fun solicitingProstitutionInPublicPlace detentionOrFineUpToFiveDaysOrOneThousandYuan => if solicitingProstitutionInPublicPlace = .established then detentionOrFineUpToFiveDaysOrOneThousandYuan else .undetermined⟩

-- anti-false-negative-ok: 本专题第61—89条逐条罚则的拘留日数、罚款金额、数量阈值与六个月至一年以内、一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 引诱、容留、介绍他人卖淫的，处十日以上十五日以下拘留，可以并处五千元以下罚款；情节较轻的，处五日以下拘留或者一千元以上二千元以下罚款 -/
@[legal_model] def art79InducingOrHarboringProstitutionPenaltyTiers : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 79) "1"
       "引诱、容留、介绍他人卖淫的，处十日以上十五日以下拘留，可以并处五千元以下罚款；情节较轻的，处五日以下拘留或者一千元以上二千元以下罚款。"
     methods := [.literal, .systematic]
     conclusion := "引诱、容留、介绍他人卖淫的，处十日以上十五日以下拘留，可以并处五千元以下罚款；情节较轻的，处五日以下拘留或者一千元以上二千元以下罚款"
     scopeNote := "第79条以引诱容留介绍他人卖淫作择一门控，三类行为由外部核定；触发十日以上十五日以下拘留可以并处五千元以下罚款、情节较轻的处五日以下拘留或者一千元以上二千元以下罚款，情节较轻分档由外部核定，可以并处罚款为裁量授权不编码为羁束义务。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否引诱容留介绍他人卖淫", "是否按基本档次或者情节较轻档次处罚", "是否并处罚款"] },
   fun inducingAccommodatingOrIntroducingProstitution detentionWithOptionalFineOrLightTier => if inducingAccommodatingOrIntroducingProstitution = .established then detentionWithOptionalFineOrLightTier else .undetermined⟩

-- anti-false-negative-ok: 本专题第61—89条逐条罚则的拘留日数、罚款金额、数量阈值与六个月至一年以内、一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 制作、运输、复制、出售、出租淫秽的书刊、图片、影片、音像制品等淫秽物品或者利用信息网络、电话以及其他通讯工具传播淫秽信息的，处十日以上十五日以下拘留，可以并处五千元以下罚款；情节较轻的，处五日以下拘留或者一千元以上三千元以下罚款 -/
@[legal_model] def art80ObsceneMaterialsPenaltyTiers : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 80) "1"
       "制作、运输、复制、出售、出租淫秽的书刊、图片、影片、音像制品等淫秽物品或者利用信息网络、电话以及其他通讯工具传播淫秽信息的，处十日以上十五日以下拘留，可以并处五千元以下罚款；情节较轻的，处五日以下拘留或者一千元以上三千元以下罚款。"
     methods := [.literal, .systematic]
     conclusion := "制作、运输、复制、出售、出租淫秽的书刊、图片、影片、音像制品等淫秽物品或者利用信息网络、电话以及其他通讯工具传播淫秽信息的，处十日以上十五日以下拘留，可以并处五千元以下罚款；情节较轻的，处五日以下拘留或者一千元以上三千元以下罚款"
     scopeNote := "第80条第1款以制作运输复制出售出租淫秽的书刊图片影片音像制品等淫秽物品或者利用信息网络电话以及其他通讯工具传播淫秽信息作门控，含等淫秽物品与其他通讯工具的开放列举由外部核定、不臆断穷尽；触发十日以上十五日以下拘留可以并处五千元以下罚款、情节较轻的处五日以下拘留或者一千元以上三千元以下罚款，情节较轻分档由外部核定，可以并处罚款为裁量授权不编码为羁束义务。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否制作运输复制出售出租淫秽物品或者传播淫秽信息", "是否按基本档次或者情节较轻档次处罚", "是否并处罚款"] },
   fun producingTransportingOrDisseminatingObsceneMaterials detentionWithOptionalFineOrLightTier => if producingTransportingOrDisseminatingObsceneMaterials = .established then detentionWithOptionalFineOrLightTier else .undetermined⟩

-- anti-false-negative-ok: 本专题第61—89条逐条罚则的拘留日数、罚款金额、数量阈值与六个月至一年以内、一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 前款规定的淫秽物品或者淫秽信息中涉及未成年人的，从重处罚 -/
@[legal_model] def art80ObsceneMaterialsInvolvingMinorsAggravatedPenalty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 80) "2"
       "前款规定的淫秽物品或者淫秽信息中涉及未成年人的，从重处罚。"
     methods := [.literal, .systematic]
     conclusion := "前款规定的淫秽物品或者淫秽信息中涉及未成年人的，从重处罚"
     scopeNote := "第80条第2款以前款规定的淫秽物品或者淫秽信息中涉及未成年人作加重触发门控，涉及未成年人的认定由外部核定；触发从重处罚，从重幅度与档位由外部核定、不与第1款基本档次互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["前款淫秽物品或者淫秽信息是否涉及未成年人", "是否在法定档次内从重处罚"] },
   fun obsceneMaterialsOrInformationInvolvingMinors aggravatedPenaltyWithinStatutoryTier => if obsceneMaterialsOrInformationInvolvingMinors = .established then aggravatedPenaltyWithinStatutoryTier else .undetermined⟩

-- anti-false-negative-ok: 本专题第61—89条逐条罚则的拘留日数、罚款金额、数量阈值与六个月至一年以内、一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 有下列行为之一的，处十日以上十五日以下拘留，并处一千元以上二千元以下罚款 -/
@[legal_model] def art81OrganizingObscenePerformancesPenalty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 81) "1"
       "有下列行为之一的，处十日以上十五日以下拘留，并处一千元以上二千元以下罚款："
     methods := [.literal, .systematic]
     conclusion := "有下列行为之一的，处十日以上十五日以下拘留，并处一千元以上二千元以下罚款"
     scopeNote := "第81条第1款以组织播放淫秽音像、组织或者进行淫秽表演、参与聚众淫乱活动三项行为之一作门控，三项为开放列举由外部核定；触发十日以上十五日以下拘留并处一千元以上二千元以下罚款，并处罚款为羁束义务不编码为裁量授权。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否有条文所列三项组织播放表演或者聚众淫乱行为之一", "是否处拘留并处罚款"] },
   fun oneOfThreeListedObscenePerformanceActs detentionWithMandatoryFine => if oneOfThreeListedObscenePerformanceActs = .established then detentionWithMandatoryFine else .undetermined⟩

-- anti-false-negative-ok: 本专题第61—89条逐条罚则的拘留日数、罚款金额、数量阈值与六个月至一年以内、一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 明知他人从事前款活动，为其提供条件的，依照前款的规定处罚 -/
@[legal_model] def art81KnowinglyProvidingConditionsReferralPenalty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 81) "2"
       "明知他人从事前款活动，为其提供条件的，依照前款的规定处罚。"
     methods := [.literal, .systematic]
     conclusion := "明知他人从事前款活动，为其提供条件的，依照前款的规定处罚"
     scopeNote := "第81条第2款以明知他人从事前款活动与为其提供条件两项合取作失败关闭门控，明知与提供条件均为明确必要条由外部核定、未获确证时返回未定不越级；触发依照前款的规定处罚的转致，处罚内容由外部核定，不与第1款三项行为要件互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否明知他人从事第一款活动", "是否为其提供条件", "是否依照前款规定处罚"] },
   fun knowingOfFirstParagraphActivities providingConditionsForThem referralPenaltyUnderFirstParagraph => if (knowingOfFirstParagraphActivities).and (providingConditionsForThem) = .established then referralPenaltyUnderFirstParagraph else .undetermined⟩

-- anti-false-negative-ok: 本专题第61—89条逐条罚则的拘留日数、罚款金额、数量阈值与六个月至一年以内、一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 组织未成年人从事第一款活动的，从重处罚 -/
@[legal_model] def art81OrganizingMinorsAggravatedPenalty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 81) "3"
       "组织未成年人从事第一款活动的，从重处罚。"
     methods := [.literal, .systematic]
     conclusion := "组织未成年人从事第一款活动的，从重处罚"
     scopeNote := "第81条第3款以组织未成年人从事第一款活动作加重触发门控，组织对象与活动范围由外部核定；触发从重处罚，从重幅度与档位由外部核定、不与第1款及第2款档次互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否组织未成年人从事第一款活动", "是否在法定档次内从重处罚"] },
   fun organizingMinorsInFirstParagraphActivities aggravatedPenaltyWithinStatutoryTier => if organizingMinorsInFirstParagraphActivities = .established then aggravatedPenaltyWithinStatutoryTier else .undetermined⟩

-- anti-false-negative-ok: 本专题第61—89条逐条罚则的拘留日数、罚款金额、数量阈值与六个月至一年以内、一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 以营利为目的，为赌博提供条件的，或者参与赌博赌资较大的，处五日以下拘留或者一千元以下罚款；情节严重的，处十日以上十五日以下拘留，并处一千元以上五千元以下罚款 -/
@[legal_model] def art82GamblingConditionsAndLargeStakesPenaltyTiers : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 82) "1"
       "以营利为目的，为赌博提供条件的，或者参与赌博赌资较大的，处五日以下拘留或者一千元以下罚款；情节严重的，处十日以上十五日以下拘留，并处一千元以上五千元以下罚款。"
     methods := [.literal, .systematic]
     conclusion := "以营利为目的，为赌博提供条件的，或者参与赌博赌资较大的，处五日以下拘留或者一千元以下罚款；情节严重的，处十日以上十五日以下拘留，并处一千元以上五千元以下罚款"
     scopeNote := "第82条以以营利为目的为赌博提供条件、或者参与赌博赌资较大作择一门控，以营利为目的与赌资较大为明确要件由外部核定；触发五日以下拘留或者一千元以下罚款、情节严重的处十日以上十五日以下拘留并处一千元以上五千元以下罚款，情节严重分档由外部核定，并处罚款为羁束义务与基本档择一处罚分列、不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否以营利为目的为赌博提供条件或者参与赌博赌资较大", "是否按基本档次或者情节严重档次处罚"] },
   fun providingGamblingConditionsForProfitOrGamblingWithLargeStakes detentionOrFineOrAggravatedDetentionWithMandatoryFine => if providingGamblingConditionsForProfitOrGamblingWithLargeStakes = .established then detentionOrFineOrAggravatedDetentionWithMandatoryFine else .undetermined⟩

-- anti-false-negative-ok: 本专题第61—89条逐条罚则的拘留日数、罚款金额、数量阈值与六个月至一年以内、一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 有下列行为之一的，处十日以上十五日以下拘留，可以并处五千元以下罚款；情节较轻的，处五日以下拘留或者一千元以下罚款 -/
@[legal_model] def art83SmallScaleDrugSourcePlantsPenaltyTiers : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 83) "1"
       "有下列行为之一的，处十日以上十五日以下拘留，可以并处五千元以下罚款；情节较轻的，处五日以下拘留或者一千元以下罚款："
     methods := [.literal, .systematic]
     conclusion := "有下列行为之一的，处十日以上十五日以下拘留，可以并处五千元以下罚款；情节较轻的，处五日以下拘留或者一千元以下罚款"
     scopeNote := "第83条第1款以非法种植罂粟不满五百株或者其他少量毒品原植物、非法买卖运输携带持有少量未经灭活的罂粟等毒品原植物种子或者幼苗、非法运输买卖储存使用少量罂粟壳三项行为之一作门控，含等其他少量毒品原植物的开放列举由外部核定、不臆断穷尽；株数克数与少量界限由外部核定，触发十日以上十五日以下拘留可以并处五千元以下罚款、情节较轻的处五日以下拘留或者一千元以下罚款，情节较轻分档由外部核定，可以并处罚款为裁量授权不编码为羁束义务。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否有条文所列三项少量毒品原植物相关行为之一", "是否按基本档次或者情节较轻档次处罚", "是否并处罚款"] },
   fun oneOfThreeListedSmallScaleDrugSourcePlantActs detentionWithOptionalFineOrLightTier => if oneOfThreeListedSmallScaleDrugSourcePlantActs = .established then detentionWithOptionalFineOrLightTier else .undetermined⟩

-- anti-false-negative-ok: 本专题第61—89条逐条罚则的拘留日数、罚款金额、数量阈值与六个月至一年以内、一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 有前款第一项行为，在成熟前自行铲除的，不予处罚 -/
@[legal_model] def art83VoluntaryRemovalBeforeMaturityExemption : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 83) "2"
       "有前款第一项行为，在成熟前自行铲除的，不予处罚。"
     methods := [.literal, .systematic]
     conclusion := "有前款第一项行为，在成熟前自行铲除的，不予处罚"
     scopeNote := "第83条第2款以有前款第一项行为与在成熟前自行铲除两项合取作法定例外独立门控，成熟前与自行铲除均为明确必要条由外部核定、未获确证时返回未定不越级；触发不予处罚，该例外与第1款处罚档次分列、不互推，不外推为成熟后铲除或者非自行铲除时仍不予处罚。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否有前款第一项非法种植毒品原植物行为", "是否在成熟前自行铲除", "是否不予处罚"] },
   fun firstItemPlantingOfDrugSourcePlants voluntaryRemovalBeforeMaturity exemptionFromPunishment => if (firstItemPlantingOfDrugSourcePlants).and (voluntaryRemovalBeforeMaturity) = .established then exemptionFromPunishment else .undetermined⟩

-- anti-false-negative-ok: 本专题第61—89条逐条罚则的拘留日数、罚款金额、数量阈值与六个月至一年以内、一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 有下列行为之一的，处十日以上十五日以下拘留，可以并处三千元以下罚款；情节较轻的，处五日以下拘留或者一千元以下罚款 -/
@[legal_model] def art84SmallScaleDrugPossessionAndUsePenaltyTiers : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 84) "1"
       "有下列行为之一的，处十日以上十五日以下拘留，可以并处三千元以下罚款；情节较轻的，处五日以下拘留或者一千元以下罚款："
     methods := [.literal, .systematic]
     conclusion := "有下列行为之一的，处十日以上十五日以下拘留，可以并处三千元以下罚款；情节较轻的，处五日以下拘留或者一千元以下罚款"
     scopeNote := "第84条第1款以非法持有鸦片不满二百克海洛因或者甲基苯丙胺不满十克或者其他少量毒品、向他人提供毒品、吸食注射毒品、胁迫欺骗医务人员开具麻醉药品精神药品四项行为之一作门控，含其他少量毒品的开放列举由外部核定、不臆断穷尽；克数与少量界限由外部核定，触发十日以上十五日以下拘留可以并处三千元以下罚款、情节较轻的处五日以下拘留或者一千元以下罚款，情节较轻分档由外部核定，可以并处罚款为裁量授权不编码为羁束义务。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否有条文所列四项少量毒品持有提供使用或者骗取药品行为之一", "是否按基本档次或者情节较轻档次处罚", "是否并处罚款"] },
   fun oneOfFourListedSmallScaleDrugActs detentionWithOptionalFineOrLightTier => if oneOfFourListedSmallScaleDrugActs = .established then detentionWithOptionalFineOrLightTier else .undetermined⟩

-- anti-false-negative-ok: 本专题第61—89条逐条罚则的拘留日数、罚款金额、数量阈值与六个月至一年以内、一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 聚众、组织吸食、注射毒品的，对首要分子、组织者依照前款的规定从重处罚 -/
@[legal_model] def art84OrganizingGroupDrugUseAggravatedPenalty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 84) "2"
       "聚众、组织吸食、注射毒品的，对首要分子、组织者依照前款的规定从重处罚。"
     methods := [.literal, .systematic]
     conclusion := "聚众、组织吸食、注射毒品的，对首要分子、组织者依照前款的规定从重处罚"
     scopeNote := "第84条第2款以聚众组织吸食注射毒品并对首要分子组织者作加重触发门控，首要分子与组织者身份由外部核定；触发依照前款的规定从重处罚，从重幅度与档位由外部核定、不与第1款基本档次互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否聚众组织吸食注射毒品且为首要分子或者组织者", "是否依照前款规定从重处罚"] },
   fun gatheringOrOrganizingDrugUseAsPrincipalOrOrganizer aggravatedPenaltyWithinStatutoryTier => if gatheringOrOrganizingDrugUseAsPrincipalOrOrganizer = .established then aggravatedPenaltyWithinStatutoryTier else .undetermined⟩

-- anti-false-negative-ok: 本专题第61—89条逐条罚则的拘留日数、罚款金额、数量阈值与六个月至一年以内、一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 吸食、注射毒品的，可以同时责令其六个月至一年以内不得进入娱乐场所、不得擅自接触涉及毒品违法犯罪人员。违反规定的，处五日以下拘留或者一千元以下罚款 -/
@[legal_model] def art84DiscretionaryVenueBanAndViolationPenalty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 84) "3"
       "吸食、注射毒品的，可以同时责令其六个月至一年以内不得进入娱乐场所、不得擅自接触涉及毒品违法犯罪人员。违反规定的，处五日以下拘留或者一千元以下罚款。"
     methods := [.literal, .systematic]
     conclusion := "吸食、注射毒品的，可以同时责令其六个月至一年以内不得进入娱乐场所、不得擅自接触涉及毒品违法犯罪人员。违反规定的，处五日以下拘留或者一千元以下罚款"
     scopeNote := "第84条第3款以吸食注射毒品与可以同时责令六个月至一年以内不得进入娱乐场所不得擅自接触涉及毒品违法犯罪人员后违反规定两项合取作失败关闭门控，可以同时责令为裁量授权不编码为羁束义务，违反规定为明确必要条由外部核定、未获确证时返回未定不越级；触发处五日以下拘留或者一千元以下罚款，六个月至一年以内期限措辞衔接公历期间内核，责令与后续处罚按阶段分列、不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否吸食注射毒品并被裁量责令六个月至一年以内不得进入娱乐场所或者接触涉毒人员", "是否违反前述责令", "是否处五日以下拘留或者一千元以下罚款"] },
   fun drugUseByThePerson violationOfDiscretionaryVenueAndContactBan detentionOrFineForViolation => if (drugUseByThePerson).and (violationOfDiscretionaryVenueAndContactBan) = .established then detentionOrFineForViolation else .undetermined⟩

-- anti-false-negative-ok: 本专题第61—89条逐条罚则的拘留日数、罚款金额、数量阈值与六个月至一年以内、一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 引诱、教唆、欺骗或者强迫他人吸食、注射毒品的，处十日以上十五日以下拘留，并处一千元以上五千元以下罚款 -/
@[legal_model] def art85InducingOrForcingDrugUsePenalty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 85) "1"
       "引诱、教唆、欺骗或者强迫他人吸食、注射毒品的，处十日以上十五日以下拘留，并处一千元以上五千元以下罚款。"
     methods := [.literal, .systematic]
     conclusion := "引诱、教唆、欺骗或者强迫他人吸食、注射毒品的，处十日以上十五日以下拘留，并处一千元以上五千元以下罚款"
     scopeNote := "第85条第1款以引诱教唆欺骗或者强迫他人吸食注射毒品作择一门控，四类手段由外部核定；触发十日以上十五日以下拘留并处一千元以上五千元以下罚款，并处罚款为羁束义务不编码为裁量授权。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否引诱教唆欺骗或者强迫他人吸食注射毒品", "是否处拘留并处罚款"] },
   fun inducingInstigatingDeceivingOrForcingDrugUse detentionWithMandatoryFine => if inducingInstigatingDeceivingOrForcingDrugUse = .established then detentionWithMandatoryFine else .undetermined⟩

-- anti-false-negative-ok: 本专题第61—89条逐条罚则的拘留日数、罚款金额、数量阈值与六个月至一年以内、一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 容留他人吸食、注射毒品或者介绍买卖毒品的，处十日以上十五日以下拘留，可以并处三千元以下罚款；情节较轻的，处五日以下拘留或者一千元以下罚款 -/
@[legal_model] def art85HarboringDrugUseOrBrokeringDealsPenaltyTiers : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 85) "2"
       "容留他人吸食、注射毒品或者介绍买卖毒品的，处十日以上十五日以下拘留，可以并处三千元以下罚款；情节较轻的，处五日以下拘留或者一千元以下罚款。"
     methods := [.literal, .systematic]
     conclusion := "容留他人吸食、注射毒品或者介绍买卖毒品的，处十日以上十五日以下拘留，可以并处三千元以下罚款；情节较轻的，处五日以下拘留或者一千元以下罚款"
     scopeNote := "第85条第2款以容留他人吸食注射毒品或者介绍买卖毒品作择一门控，两类行为由外部核定；触发十日以上十五日以下拘留可以并处三千元以下罚款、情节较轻的处五日以下拘留或者一千元以下罚款，情节较轻分档由外部核定，可以并处罚款为裁量授权不编码为羁束义务，与第1款按行为类型分列、不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否容留他人吸食注射毒品或者介绍买卖毒品", "是否按基本档次或者情节较轻档次处罚", "是否并处罚款"] },
   fun harboringDrugUseOrIntroducingDrugPurchaseAndSale detentionWithOptionalFineOrLightTier => if harboringDrugUseOrIntroducingDrugPurchaseAndSale = .established then detentionWithOptionalFineOrLightTier else .undetermined⟩

-- anti-false-negative-ok: 本专题第61—89条逐条罚则的拘留日数、罚款金额、数量阈值与六个月至一年以内、一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 违反国家规定，非法生产、经营、购买、运输用于制造毒品的原料、配剂的，处十日以上十五日以下拘留；情节较轻的，处五日以上十日以下拘留 -/
@[legal_model] def art86IllegalPrecursorChemicalsPenaltyTiers : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 86) "1"
       "违反国家规定，非法生产、经营、购买、运输用于制造毒品的原料、配剂的，处十日以上十五日以下拘留；情节较轻的，处五日以上十日以下拘留。"
     methods := [.literal, .systematic]
     conclusion := "违反国家规定，非法生产、经营、购买、运输用于制造毒品的原料、配剂的，处十日以上十五日以下拘留；情节较轻的，处五日以上十日以下拘留"
     scopeNote := "第86条以违反国家规定与非法生产经营购买运输用于制造毒品的原料配剂两项合取作失败关闭门控，违反国家规定为明确必要条件由外部核定、未获确证时返回未定不越级；原料配剂范围由外部核定，触发十日以上十五日以下拘留、情节较轻的处五日以上十日以下拘留，情节较轻分档由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否违反国家规定", "是否非法生产经营购买运输用于制造毒品的原料配剂", "是否按基本档次或者情节较轻档次处罚"] },
   fun violationOfStateRules illegalProductionTradePurchaseOrTransportOfPrecursors detentionTenToFifteenOrLightTier => if (violationOfStateRules).and (illegalProductionTradePurchaseOrTransportOfPrecursors) = .established then detentionTenToFifteenOrLightTier else .undetermined⟩

-- anti-false-negative-ok: 本专题第61—89条逐条罚则的拘留日数、罚款金额、数量阈值与六个月至一年以内、一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 旅馆业、饮食服务业、文化娱乐业、出租汽车业等单位的人员，在公安机关查处吸毒、赌博、卖淫、嫖娼活动时，为违法犯罪行为人通风报信的，或者以其他方式为上述活动提供条件的，处十日以上十五日以下拘留；情节较轻的，处五日以下拘留或者一千元以上二千元以下罚款 -/
@[legal_model] def art87TippingOffDuringPoliceInspectionsPenaltyTiers : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 87) "1"
       "旅馆业、饮食服务业、文化娱乐业、出租汽车业等单位的人员，在公安机关查处吸毒、赌博、卖淫、嫖娼活动时，为违法犯罪行为人通风报信的，或者以其他方式为上述活动提供条件的，处十日以上十五日以下拘留；情节较轻的，处五日以下拘留或者一千元以上二千元以下罚款。"
     methods := [.literal, .systematic]
     conclusion := "旅馆业、饮食服务业、文化娱乐业、出租汽车业等单位的人员，在公安机关查处吸毒、赌博、卖淫、嫖娼活动时，为违法犯罪行为人通风报信的，或者以其他方式为上述活动提供条件的，处十日以上十五日以下拘留；情节较轻的，处五日以下拘留或者一千元以上二千元以下罚款"
     scopeNote := "第87条以旅馆业饮食服务业文化娱乐业出租汽车业等单位的人员在公安机关查处吸毒赌博卖淫嫖娼活动时为违法犯罪行为人通风报信、或者以其他方式为上述活动提供条件作门控，含以其他方式的开放列举由外部核定、不臆断穷尽；查处活动与单位人员范围由外部核定，触发十日以上十五日以下拘留、情节较轻的处五日以下拘留或者一千元以上二千元以下罚款，情节较轻分档由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["特定行业单位人员是否在公安机关查处时为违法犯罪行为人通风报信或者以其他方式提供条件", "是否按基本档次或者情节较轻档次处罚"] },
   fun tippingOffOrProvidingConditionsDuringPoliceInspections detentionOrLightDetentionFineTier => if tippingOffOrProvidingConditionsDuringPoliceInspections = .established then detentionOrLightDetentionFineTier else .undetermined⟩

-- anti-false-negative-ok: 本专题第61—89条逐条罚则的拘留日数、罚款金额、数量阈值与六个月至一年以内、一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 违反关于社会生活噪声污染防治的法律法规规定，产生社会生活噪声，经基层群众性自治组织、业主委员会、物业服务人、有关部门依法劝阻、调解和处理未能制止，继续干扰他人正常生活、工作和学习的，处五日以下拘留或者一千元以下罚款；情节严重的，处五日以上十日以下拘留，可以并处一千元以下罚款 -/
@[legal_model] def art88SocialLifeNoiseAfterFailedMediationPenaltyTiers : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 88) "1"
       "违反关于社会生活噪声污染防治的法律法规规定，产生社会生活噪声，经基层群众性自治组织、业主委员会、物业服务人、有关部门依法劝阻、调解和处理未能制止，继续干扰他人正常生活、工作和学习的，处五日以下拘留或者一千元以下罚款；情节严重的，处五日以上十日以下拘留，可以并处一千元以下罚款。"
     methods := [.literal, .systematic]
     conclusion := "违反关于社会生活噪声污染防治的法律法规规定，产生社会生活噪声，经基层群众性自治组织、业主委员会、物业服务人、有关部门依法劝阻、调解和处理未能制止，继续干扰他人正常生活、工作和学习的，处五日以下拘留或者一千元以下罚款；情节严重的，处五日以上十日以下拘留，可以并处一千元以下罚款"
     scopeNote := "第88条以违反关于社会生活噪声污染防治的法律法规规定、经基层群众性自治组织业主委员会物业服务人有关部门依法劝阻调解和处理未能制止、继续干扰他人正常生活工作和学习三项合取作失败关闭门控，依法劝阻调解处理未能制止与继续干扰均为明确必要条由外部核定、未获确证时返回未定不越级；触发五日以下拘留或者一千元以下罚款、情节严重的处五日以上十日以下拘留可以并处一千元以下罚款，情节严重分档由外部核定，可以并处罚款为裁量授权不编码为羁束义务。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否违反关于社会生活噪声污染防治的法律法规规定", "是否经法定主体依法劝阻调解和处理未能制止", "是否继续干扰他人正常生活工作和学习并按相应档次处罚"] },
   fun violationOfSocialLifeNoiseLaws failedLawfulDissuasionMediationAndHandling continuedInterferenceWithNormalLifeWorkAndStudy detentionOrFineOrAggravatedDetentionWithOptionalFine => if ((violationOfSocialLifeNoiseLaws).and (failedLawfulDissuasionMediationAndHandling)).and (continuedInterferenceWithNormalLifeWorkAndStudy) = .established then detentionOrFineOrAggravatedDetentionWithOptionalFine else .undetermined⟩

-- anti-false-negative-ok: 本专题第61—89条逐条罚则的拘留日数、罚款金额、数量阈值与六个月至一年以内、一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 饲养动物，干扰他人正常生活的，处警告；警告后不改正的，或者放任动物恐吓他人的，处一千元以下罚款 -/
@[legal_model] def art89AnimalNuisanceAndWarningNonCorrectionPenaltyTiers : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 89) "1"
       "饲养动物，干扰他人正常生活的，处警告；警告后不改正的，或者放任动物恐吓他人的，处一千元以下罚款。"
     methods := [.literal, .systematic]
     conclusion := "饲养动物，干扰他人正常生活的，处警告；警告后不改正的，或者放任动物恐吓他人的，处一千元以下罚款"
     scopeNote := "第89条第1款以饲养动物干扰他人正常生活作前段门控触发警告，以警告后不改正的或者放任动物恐吓他人作后段择一门控触发一千元以下罚款；警告后不改正与放任恐吓由外部核定，警告与后段罚款按阶段分列、不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否饲养动物干扰他人正常生活", "是否警告后不改正或者放任动物恐吓他人", "是否处一千元以下罚款"] },
   fun animalNuisanceOrWarningNonCorrectionOrAllowingIntimidation warningOrFineUpToOneThousandYuan => if animalNuisanceOrWarningNonCorrectionOrAllowingIntimidation = .established then warningOrFineUpToOneThousandYuan else .undetermined⟩

-- anti-false-negative-ok: 本专题第61—89条逐条罚则的拘留日数、罚款金额、数量阈值与六个月至一年以内、一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 违反有关法律、法规、规章规定，出售、饲养烈性犬等危险动物的，处警告；警告后不改正的，或者致使动物伤害他人的，处五日以下拘留或者一千元以下罚款；情节较重的，处五日以上十日以下拘留 -/
@[legal_model] def art89DangerousAnimalsSaleAndKeepingPenaltyTiers : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 89) "2"
       "违反有关法律、法规、规章规定，出售、饲养烈性犬等危险动物的，处警告；警告后不改正的，或者致使动物伤害他人的，处五日以下拘留或者一千元以下罚款；情节较重的，处五日以上十日以下拘留。"
     methods := [.literal, .systematic]
     conclusion := "违反有关法律、法规、规章规定，出售、饲养烈性犬等危险动物的，处警告；警告后不改正的，或者致使动物伤害他人的，处五日以下拘留或者一千元以下罚款；情节较重的，处五日以上十日以下拘留"
     scopeNote := "第89条第2款以违反有关法律法规规章规定出售饲养烈性犬等危险动物与警告后不改正的或者致使动物伤害他人的、情节较重的三项合取作失败关闭门控，违反有关法律法规规章为转致由外部核定、危险动物列举含等不臆断穷尽，警告后不改正与致使动物伤害他人为择一必要条由外部核定、未获确证时返回未定不越级；前段处警告，后段处五日以下拘留或者一千元以下罚款，情节较重的处五日以上十日以下拘留，情节较重分档由外部核定，三档按阶段分列、不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否违反有关法律法规规章规定出售饲养烈性犬等危险动物", "是否警告后不改正或者致使动物伤害他人", "是否按警告后段或者情节较重档次处罚"] },
   fun violationOfLawsRegulationsOrRulesOnDangerousAnimals warningNonCorrectionOrAnimalCausingInjuryOrAggravatedTier warningOrDetentionFineOrAggravatedDetention => if (violationOfLawsRegulationsOrRulesOnDangerousAnimals).and (warningNonCorrectionOrAnimalCausingInjuryOrAggravatedTier) = .established then warningOrDetentionFineOrAggravatedDetention else .undetermined⟩

-- anti-false-negative-ok: 本专题第61—89条逐条罚则的拘留日数、罚款金额、数量阈值与六个月至一年以内、一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 未对动物采取安全措施，致使动物伤害他人的，处一千元以下罚款；情节较重的，处五日以上十日以下拘留 -/
@[legal_model] def art89FailureToRestrainAnimalCausingInjuryPenaltyTiers : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 89) "3"
       "未对动物采取安全措施，致使动物伤害他人的，处一千元以下罚款；情节较重的，处五日以上十日以下拘留。"
     methods := [.literal, .systematic]
     conclusion := "未对动物采取安全措施，致使动物伤害他人的，处一千元以下罚款；情节较重的，处五日以上十日以下拘留"
     scopeNote := "第89条第3款以未对动物采取安全措施与致使动物伤害他人两项合取作失败关闭门控，两项均为明确必要条件由外部核定、未获确证时返回未定不越级；触发一千元以下罚款、情节较重的处五日以上十日以下拘留，情节较重分档由外部核定，与第2款危险动物情形按要件分列、不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否未对动物采取安全措施", "是否致使动物伤害他人", "是否按基本罚款档次或者情节较重档次处罚"] },
   fun failureToTakeSafetyMeasuresForAnimal animalCausingInjuryToOthers fineOrAggravatedDetention => if (failureToTakeSafetyMeasuresForAnimal).and (animalCausingInjuryToOthers) = .established then fineOrAggravatedDetention else .undetermined⟩

-- anti-false-negative-ok: 本专题第61—89条逐条罚则的拘留日数、罚款金额、数量阈值与六个月至一年以内、一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 驱使动物伤害他人的，依照本法第五十一条的规定处罚 -/
@[legal_model] def art89InstigatingAnimalInjuryReferralPenalty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 89) "4"
       "驱使动物伤害他人的，依照本法第五十一条的规定处罚。"
     methods := [.literal, .systematic]
     conclusion := "驱使动物伤害他人的，依照本法第五十一条的规定处罚"
     scopeNote := "第89条第4款以驱使动物伤害他人作转致门控，触发依照本法第五十一条的规定处罚；被转致条文与处罚内容由外部核定，不与前三款警告罚款拘留档次互推，不外推为未驱使时仍按第五十一条处罚。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否驱使动物伤害他人", "是否依照本法第五十一条的规定处罚"] },
   fun instigatingAnimalToInjureOthers referralToArticle51Punishment => if instigatingAnimalToInjureOthers = .established then referralToArticle51Punishment else .undetermined⟩

theorem art61_obstructing_official_duties_penalty_tiers_states :
    art61ObstructingOfficialDutiesPenaltyTiers.expected .established .established = .established ∧
    art61ObstructingOfficialDutiesPenaltyTiers.expected .established .negated = .negated ∧
    art61ObstructingOfficialDutiesPenaltyTiers.expected .established .undetermined = .undetermined := by decide

theorem art61_obstructing_official_duties_penalty_tiers_established_iff (oneOfFourListedObstructionActs : FactStatus) (warningFineOrAggravatedDetentionWithOptionalFine : FactStatus) :
    art61ObstructingOfficialDutiesPenaltyTiers.expected oneOfFourListedObstructionActs warningFineOrAggravatedDetentionWithOptionalFine = .established ↔ (oneOfFourListedObstructionActs = .established ∧ warningFineOrAggravatedDetentionWithOptionalFine = .established) := by
  cases oneOfFourListedObstructionActs <;> cases warningFineOrAggravatedDetentionWithOptionalFine <;> decide

theorem art61_obstructing_official_duties_penalty_tiers_negated_iff (oneOfFourListedObstructionActs : FactStatus) (warningFineOrAggravatedDetentionWithOptionalFine : FactStatus) :
    art61ObstructingOfficialDutiesPenaltyTiers.expected oneOfFourListedObstructionActs warningFineOrAggravatedDetentionWithOptionalFine = .negated ↔ (oneOfFourListedObstructionActs = .established ∧ warningFineOrAggravatedDetentionWithOptionalFine = .negated) := by
  cases oneOfFourListedObstructionActs <;> cases warningFineOrAggravatedDetentionWithOptionalFine <;> decide

theorem art61_obstructing_official_duties_penalty_tiers_gate_undetermined_witness :
    art61ObstructingOfficialDutiesPenaltyTiers.expected .undetermined .established = .undetermined := by decide

theorem art61_obstructing_official_duties_penalty_tiers_provision_article : art61ObstructingOfficialDutiesPenaltyTiers.provision.article = .ordinary 61 := by decide

theorem art61_obstructing_people_police_aggravated_penalty_states :
    art61ObstructingPeoplePoliceAggravatedPenalty.expected .established .established = .established ∧
    art61ObstructingPeoplePoliceAggravatedPenalty.expected .established .negated = .negated ∧
    art61ObstructingPeoplePoliceAggravatedPenalty.expected .established .undetermined = .undetermined := by decide

theorem art61_obstructing_people_police_aggravated_penalty_established_iff (obstructingPeoplePoliceLawfulDuties : FactStatus) (aggravatedPenaltyWithinStatutoryTier : FactStatus) :
    art61ObstructingPeoplePoliceAggravatedPenalty.expected obstructingPeoplePoliceLawfulDuties aggravatedPenaltyWithinStatutoryTier = .established ↔ (obstructingPeoplePoliceLawfulDuties = .established ∧ aggravatedPenaltyWithinStatutoryTier = .established) := by
  cases obstructingPeoplePoliceLawfulDuties <;> cases aggravatedPenaltyWithinStatutoryTier <;> decide

theorem art61_obstructing_people_police_aggravated_penalty_negated_iff (obstructingPeoplePoliceLawfulDuties : FactStatus) (aggravatedPenaltyWithinStatutoryTier : FactStatus) :
    art61ObstructingPeoplePoliceAggravatedPenalty.expected obstructingPeoplePoliceLawfulDuties aggravatedPenaltyWithinStatutoryTier = .negated ↔ (obstructingPeoplePoliceLawfulDuties = .established ∧ aggravatedPenaltyWithinStatutoryTier = .negated) := by
  cases obstructingPeoplePoliceLawfulDuties <;> cases aggravatedPenaltyWithinStatutoryTier <;> decide

theorem art61_obstructing_people_police_aggravated_penalty_gate_undetermined_witness :
    art61ObstructingPeoplePoliceAggravatedPenalty.expected .undetermined .established = .undetermined := by decide

theorem art61_obstructing_people_police_aggravated_penalty_provision_article : art61ObstructingPeoplePoliceAggravatedPenalty.provision.article = .ordinary 61 := by decide

theorem art62_impersonating_state_personnel_penalty_tiers_states :
    art62ImpersonatingStatePersonnelPenaltyTiers.expected .established .established = .established ∧
    art62ImpersonatingStatePersonnelPenaltyTiers.expected .established .negated = .negated ∧
    art62ImpersonatingStatePersonnelPenaltyTiers.expected .established .undetermined = .undetermined := by decide

theorem art62_impersonating_state_personnel_penalty_tiers_established_iff (impersonatingStateOrganPersonnelForFraud : FactStatus) (detentionWithOptionalFineOrLightTier : FactStatus) :
    art62ImpersonatingStatePersonnelPenaltyTiers.expected impersonatingStateOrganPersonnelForFraud detentionWithOptionalFineOrLightTier = .established ↔ (impersonatingStateOrganPersonnelForFraud = .established ∧ detentionWithOptionalFineOrLightTier = .established) := by
  cases impersonatingStateOrganPersonnelForFraud <;> cases detentionWithOptionalFineOrLightTier <;> decide

theorem art62_impersonating_state_personnel_penalty_tiers_negated_iff (impersonatingStateOrganPersonnelForFraud : FactStatus) (detentionWithOptionalFineOrLightTier : FactStatus) :
    art62ImpersonatingStatePersonnelPenaltyTiers.expected impersonatingStateOrganPersonnelForFraud detentionWithOptionalFineOrLightTier = .negated ↔ (impersonatingStateOrganPersonnelForFraud = .established ∧ detentionWithOptionalFineOrLightTier = .negated) := by
  cases impersonatingStateOrganPersonnelForFraud <;> cases detentionWithOptionalFineOrLightTier <;> decide

theorem art62_impersonating_state_personnel_penalty_tiers_gate_undetermined_witness :
    art62ImpersonatingStatePersonnelPenaltyTiers.expected .undetermined .established = .undetermined := by decide

theorem art62_impersonating_state_personnel_penalty_tiers_provision_article : art62ImpersonatingStatePersonnelPenaltyTiers.provision.article = .ordinary 62 := by decide

theorem art62_impersonating_military_police_aggravated_penalty_states :
    art62ImpersonatingMilitaryPoliceAggravatedPenalty.expected .established .established = .established ∧
    art62ImpersonatingMilitaryPoliceAggravatedPenalty.expected .established .negated = .negated ∧
    art62ImpersonatingMilitaryPoliceAggravatedPenalty.expected .established .undetermined = .undetermined := by decide

theorem art62_impersonating_military_police_aggravated_penalty_established_iff (impersonatingMilitaryOrPolicePersonnelForFraud : FactStatus) (aggravatedPenaltyWithinStatutoryTier : FactStatus) :
    art62ImpersonatingMilitaryPoliceAggravatedPenalty.expected impersonatingMilitaryOrPolicePersonnelForFraud aggravatedPenaltyWithinStatutoryTier = .established ↔ (impersonatingMilitaryOrPolicePersonnelForFraud = .established ∧ aggravatedPenaltyWithinStatutoryTier = .established) := by
  cases impersonatingMilitaryOrPolicePersonnelForFraud <;> cases aggravatedPenaltyWithinStatutoryTier <;> decide

theorem art62_impersonating_military_police_aggravated_penalty_negated_iff (impersonatingMilitaryOrPolicePersonnelForFraud : FactStatus) (aggravatedPenaltyWithinStatutoryTier : FactStatus) :
    art62ImpersonatingMilitaryPoliceAggravatedPenalty.expected impersonatingMilitaryOrPolicePersonnelForFraud aggravatedPenaltyWithinStatutoryTier = .negated ↔ (impersonatingMilitaryOrPolicePersonnelForFraud = .established ∧ aggravatedPenaltyWithinStatutoryTier = .negated) := by
  cases impersonatingMilitaryOrPolicePersonnelForFraud <;> cases aggravatedPenaltyWithinStatutoryTier <;> decide

theorem art62_impersonating_military_police_aggravated_penalty_gate_undetermined_witness :
    art62ImpersonatingMilitaryPoliceAggravatedPenalty.expected .undetermined .established = .undetermined := by decide

theorem art62_impersonating_military_police_aggravated_penalty_provision_article : art62ImpersonatingMilitaryPoliceAggravatedPenalty.provision.article = .ordinary 62 := by decide

theorem art62_usurping_identity_or_false_identity_penalty_tiers_states :
    art62UsurpingIdentityOrFalseIdentityPenaltyTiers.expected .established .established = .established ∧
    art62UsurpingIdentityOrFalseIdentityPenaltyTiers.expected .established .negated = .negated ∧
    art62UsurpingIdentityOrFalseIdentityPenaltyTiers.expected .established .undetermined = .undetermined := by decide

theorem art62_usurping_identity_or_false_identity_penalty_tiers_established_iff (usurpingPersonalOrOrganizationalIdentityOrOtherFalseIdentity : FactStatus) (detentionOrFineOrAggravatedTierWithOptionalFine : FactStatus) :
    art62UsurpingIdentityOrFalseIdentityPenaltyTiers.expected usurpingPersonalOrOrganizationalIdentityOrOtherFalseIdentity detentionOrFineOrAggravatedTierWithOptionalFine = .established ↔ (usurpingPersonalOrOrganizationalIdentityOrOtherFalseIdentity = .established ∧ detentionOrFineOrAggravatedTierWithOptionalFine = .established) := by
  cases usurpingPersonalOrOrganizationalIdentityOrOtherFalseIdentity <;> cases detentionOrFineOrAggravatedTierWithOptionalFine <;> decide

theorem art62_usurping_identity_or_false_identity_penalty_tiers_negated_iff (usurpingPersonalOrOrganizationalIdentityOrOtherFalseIdentity : FactStatus) (detentionOrFineOrAggravatedTierWithOptionalFine : FactStatus) :
    art62UsurpingIdentityOrFalseIdentityPenaltyTiers.expected usurpingPersonalOrOrganizationalIdentityOrOtherFalseIdentity detentionOrFineOrAggravatedTierWithOptionalFine = .negated ↔ (usurpingPersonalOrOrganizationalIdentityOrOtherFalseIdentity = .established ∧ detentionOrFineOrAggravatedTierWithOptionalFine = .negated) := by
  cases usurpingPersonalOrOrganizationalIdentityOrOtherFalseIdentity <;> cases detentionOrFineOrAggravatedTierWithOptionalFine <;> decide

theorem art62_usurping_identity_or_false_identity_penalty_tiers_gate_undetermined_witness :
    art62UsurpingIdentityOrFalseIdentityPenaltyTiers.expected .undetermined .established = .undetermined := by decide

theorem art62_usurping_identity_or_false_identity_penalty_tiers_provision_article : art62UsurpingIdentityOrFalseIdentityPenaltyTiers.provision.article = .ordinary 62 := by decide

theorem art63_forgery_and_trading_official_documents_seals_penalty_tiers_states :
    art63ForgeryAndTradingOfficialDocumentsSealsPenaltyTiers.expected .established .established = .established ∧
    art63ForgeryAndTradingOfficialDocumentsSealsPenaltyTiers.expected .established .negated = .negated ∧
    art63ForgeryAndTradingOfficialDocumentsSealsPenaltyTiers.expected .established .undetermined = .undetermined := by decide

theorem art63_forgery_and_trading_official_documents_seals_penalty_tiers_established_iff (oneOfFiveListedDocumentSealOrTicketActs : FactStatus) (detentionWithOptionalFineOrLightTierWithOptionalFine : FactStatus) :
    art63ForgeryAndTradingOfficialDocumentsSealsPenaltyTiers.expected oneOfFiveListedDocumentSealOrTicketActs detentionWithOptionalFineOrLightTierWithOptionalFine = .established ↔ (oneOfFiveListedDocumentSealOrTicketActs = .established ∧ detentionWithOptionalFineOrLightTierWithOptionalFine = .established) := by
  cases oneOfFiveListedDocumentSealOrTicketActs <;> cases detentionWithOptionalFineOrLightTierWithOptionalFine <;> decide

theorem art63_forgery_and_trading_official_documents_seals_penalty_tiers_negated_iff (oneOfFiveListedDocumentSealOrTicketActs : FactStatus) (detentionWithOptionalFineOrLightTierWithOptionalFine : FactStatus) :
    art63ForgeryAndTradingOfficialDocumentsSealsPenaltyTiers.expected oneOfFiveListedDocumentSealOrTicketActs detentionWithOptionalFineOrLightTierWithOptionalFine = .negated ↔ (oneOfFiveListedDocumentSealOrTicketActs = .established ∧ detentionWithOptionalFineOrLightTierWithOptionalFine = .negated) := by
  cases oneOfFiveListedDocumentSealOrTicketActs <;> cases detentionWithOptionalFineOrLightTierWithOptionalFine <;> decide

theorem art63_forgery_and_trading_official_documents_seals_penalty_tiers_gate_undetermined_witness :
    art63ForgeryAndTradingOfficialDocumentsSealsPenaltyTiers.expected .undetermined .established = .undetermined := by decide

theorem art63_forgery_and_trading_official_documents_seals_penalty_tiers_provision_article : art63ForgeryAndTradingOfficialDocumentsSealsPenaltyTiers.provision.article = .ordinary 63 := by decide

theorem art64_ship_unauthorized_entry_into_restricted_waters_states :
    art64ShipUnauthorizedEntryIntoRestrictedWaters.expected .established .established = .established ∧
    art64ShipUnauthorizedEntryIntoRestrictedWaters.expected .established .negated = .negated ∧
    art64ShipUnauthorizedEntryIntoRestrictedWaters.expected .established .undetermined = .undetermined := by decide

theorem art64_ship_unauthorized_entry_into_restricted_waters_established_iff (shipUnauthorizedEntryOrBerthingInProhibitedOrRestrictedWaters : FactStatus) (fineOrAggravatedDetentionWithOptionalFine : FactStatus) :
    art64ShipUnauthorizedEntryIntoRestrictedWaters.expected shipUnauthorizedEntryOrBerthingInProhibitedOrRestrictedWaters fineOrAggravatedDetentionWithOptionalFine = .established ↔ (shipUnauthorizedEntryOrBerthingInProhibitedOrRestrictedWaters = .established ∧ fineOrAggravatedDetentionWithOptionalFine = .established) := by
  cases shipUnauthorizedEntryOrBerthingInProhibitedOrRestrictedWaters <;> cases fineOrAggravatedDetentionWithOptionalFine <;> decide

theorem art64_ship_unauthorized_entry_into_restricted_waters_negated_iff (shipUnauthorizedEntryOrBerthingInProhibitedOrRestrictedWaters : FactStatus) (fineOrAggravatedDetentionWithOptionalFine : FactStatus) :
    art64ShipUnauthorizedEntryIntoRestrictedWaters.expected shipUnauthorizedEntryOrBerthingInProhibitedOrRestrictedWaters fineOrAggravatedDetentionWithOptionalFine = .negated ↔ (shipUnauthorizedEntryOrBerthingInProhibitedOrRestrictedWaters = .established ∧ fineOrAggravatedDetentionWithOptionalFine = .negated) := by
  cases shipUnauthorizedEntryOrBerthingInProhibitedOrRestrictedWaters <;> cases fineOrAggravatedDetentionWithOptionalFine <;> decide

theorem art64_ship_unauthorized_entry_into_restricted_waters_gate_undetermined_witness :
    art64ShipUnauthorizedEntryIntoRestrictedWaters.expected .undetermined .established = .undetermined := by decide

theorem art64_ship_unauthorized_entry_into_restricted_waters_provision_article : art64ShipUnauthorizedEntryIntoRestrictedWaters.provision.article = .ordinary 64 := by decide

theorem art65_unregistered_social_organization_activities_penalty_tiers_states :
    art65UnregisteredSocialOrganizationActivitiesPenaltyTiers.expected .established .established = .established ∧
    art65UnregisteredSocialOrganizationActivitiesPenaltyTiers.expected .established .negated = .negated ∧
    art65UnregisteredSocialOrganizationActivitiesPenaltyTiers.expected .established .undetermined = .undetermined := by decide

theorem art65_unregistered_social_organization_activities_penalty_tiers_established_iff (oneOfThreeListedUnregisteredOrUnlicensedOperationActs : FactStatus) (detentionWithOptionalFineOrLightTier : FactStatus) :
    art65UnregisteredSocialOrganizationActivitiesPenaltyTiers.expected oneOfThreeListedUnregisteredOrUnlicensedOperationActs detentionWithOptionalFineOrLightTier = .established ↔ (oneOfThreeListedUnregisteredOrUnlicensedOperationActs = .established ∧ detentionWithOptionalFineOrLightTier = .established) := by
  cases oneOfThreeListedUnregisteredOrUnlicensedOperationActs <;> cases detentionWithOptionalFineOrLightTier <;> decide

theorem art65_unregistered_social_organization_activities_penalty_tiers_negated_iff (oneOfThreeListedUnregisteredOrUnlicensedOperationActs : FactStatus) (detentionWithOptionalFineOrLightTier : FactStatus) :
    art65UnregisteredSocialOrganizationActivitiesPenaltyTiers.expected oneOfThreeListedUnregisteredOrUnlicensedOperationActs detentionWithOptionalFineOrLightTier = .negated ↔ (oneOfThreeListedUnregisteredOrUnlicensedOperationActs = .established ∧ detentionWithOptionalFineOrLightTier = .negated) := by
  cases oneOfThreeListedUnregisteredOrUnlicensedOperationActs <;> cases detentionWithOptionalFineOrLightTier <;> decide

theorem art65_unregistered_social_organization_activities_penalty_tiers_gate_undetermined_witness :
    art65UnregisteredSocialOrganizationActivitiesPenaltyTiers.expected .undetermined .established = .undetermined := by decide

theorem art65_unregistered_social_organization_activities_penalty_tiers_provision_article : art65UnregisteredSocialOrganizationActivitiesPenaltyTiers.provision.article = .ordinary 65 := by decide

theorem art65_ban_and_repeat_violation_within_one_year_penalty_states :
    art65BanAndRepeatViolationWithinOneYearPenalty.expected .established .established .established = .established ∧
    art65BanAndRepeatViolationWithinOneYearPenalty.expected .established .established .negated = .negated ∧
    art65BanAndRepeatViolationWithinOneYearPenalty.expected .established .established .undetermined = .undetermined := by decide

theorem art65_ban_and_repeat_violation_within_one_year_penalty_established_iff (thirdItemUnlicensedOperation : FactStatus) (reimplementationWithinOneYearAfterBan : FactStatus) (banAndMandatoryDetentionWithMandatoryFine : FactStatus) :
    art65BanAndRepeatViolationWithinOneYearPenalty.expected thirdItemUnlicensedOperation reimplementationWithinOneYearAfterBan banAndMandatoryDetentionWithMandatoryFine = .established ↔ ((thirdItemUnlicensedOperation = .established ∧ reimplementationWithinOneYearAfterBan = .established) ∧ banAndMandatoryDetentionWithMandatoryFine = .established) := by
  cases thirdItemUnlicensedOperation <;> cases reimplementationWithinOneYearAfterBan <;> cases banAndMandatoryDetentionWithMandatoryFine <;> decide

theorem art65_ban_and_repeat_violation_within_one_year_penalty_negated_iff (thirdItemUnlicensedOperation : FactStatus) (reimplementationWithinOneYearAfterBan : FactStatus) (banAndMandatoryDetentionWithMandatoryFine : FactStatus) :
    art65BanAndRepeatViolationWithinOneYearPenalty.expected thirdItemUnlicensedOperation reimplementationWithinOneYearAfterBan banAndMandatoryDetentionWithMandatoryFine = .negated ↔ ((thirdItemUnlicensedOperation = .established ∧ reimplementationWithinOneYearAfterBan = .established) ∧ banAndMandatoryDetentionWithMandatoryFine = .negated) := by
  cases thirdItemUnlicensedOperation <;> cases reimplementationWithinOneYearAfterBan <;> cases banAndMandatoryDetentionWithMandatoryFine <;> decide

theorem art65_ban_and_repeat_violation_within_one_year_penalty_gate_undetermined_witness :
    art65BanAndRepeatViolationWithinOneYearPenalty.expected .established .undetermined .established = .undetermined ∧
    art65BanAndRepeatViolationWithinOneYearPenalty.expected .undetermined .established .established = .undetermined ∧
    art65BanAndRepeatViolationWithinOneYearPenalty.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art65_ban_and_repeat_violation_within_one_year_penalty_provision_article : art65BanAndRepeatViolationWithinOneYearPenalty.provision.article = .ordinary 65 := by decide

theorem art65_discretionary_license_revocation_for_serious_violation_states :
    art65DiscretionaryLicenseRevocationForSeriousViolation.expected .established .established .established .established = .established ∧
    art65DiscretionaryLicenseRevocationForSeriousViolation.expected .established .established .established .negated = .negated ∧
    art65DiscretionaryLicenseRevocationForSeriousViolation.expected .established .established .established .undetermined = .undetermined := by decide

theorem art65_discretionary_license_revocation_for_serious_violation_established_iff (licensedOperatorOfPublicSecurityLicensedIndustry : FactStatus) (violationOfStateAdministrativeRules : FactStatus) (seriousCircumstances : FactStatus) (discretionaryLicenseRevocation : FactStatus) :
    art65DiscretionaryLicenseRevocationForSeriousViolation.expected licensedOperatorOfPublicSecurityLicensedIndustry violationOfStateAdministrativeRules seriousCircumstances discretionaryLicenseRevocation = .established ↔ (((licensedOperatorOfPublicSecurityLicensedIndustry = .established ∧ violationOfStateAdministrativeRules = .established) ∧ seriousCircumstances = .established) ∧ discretionaryLicenseRevocation = .established) := by
  cases licensedOperatorOfPublicSecurityLicensedIndustry <;> cases violationOfStateAdministrativeRules <;> cases seriousCircumstances <;> cases discretionaryLicenseRevocation <;> decide

theorem art65_discretionary_license_revocation_for_serious_violation_gate_undetermined_witness :
    art65DiscretionaryLicenseRevocationForSeriousViolation.expected .undetermined .established .established .established = .undetermined ∧
    art65DiscretionaryLicenseRevocationForSeriousViolation.expected .established .established .undetermined .established = .undetermined ∧
    art65DiscretionaryLicenseRevocationForSeriousViolation.expected .established .undetermined .established .established = .undetermined ∧
    art65DiscretionaryLicenseRevocationForSeriousViolation.expected .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art65_discretionary_license_revocation_for_serious_violation_provision_article : art65DiscretionaryLicenseRevocationForSeriousViolation.provision.article = .ordinary 65 := by decide

theorem art66_instigating_unlawful_assembly_not_listening_to_dissuasion_states :
    art66InstigatingUnlawfulAssemblyNotListeningToDissuasion.expected .established .established .established = .established ∧
    art66InstigatingUnlawfulAssemblyNotListeningToDissuasion.expected .established .established .negated = .negated ∧
    art66InstigatingUnlawfulAssemblyNotListeningToDissuasion.expected .established .established .undetermined = .undetermined := by decide

theorem art66_instigating_unlawful_assembly_not_listening_to_dissuasion_established_iff (instigatingOrPlanningUnlawfulAssemblyProcessionOrDemonstration : FactStatus) (notListeningToDissuasion : FactStatus) (detentionTenToFifteenDays : FactStatus) :
    art66InstigatingUnlawfulAssemblyNotListeningToDissuasion.expected instigatingOrPlanningUnlawfulAssemblyProcessionOrDemonstration notListeningToDissuasion detentionTenToFifteenDays = .established ↔ ((instigatingOrPlanningUnlawfulAssemblyProcessionOrDemonstration = .established ∧ notListeningToDissuasion = .established) ∧ detentionTenToFifteenDays = .established) := by
  cases instigatingOrPlanningUnlawfulAssemblyProcessionOrDemonstration <;> cases notListeningToDissuasion <;> cases detentionTenToFifteenDays <;> decide

theorem art66_instigating_unlawful_assembly_not_listening_to_dissuasion_negated_iff (instigatingOrPlanningUnlawfulAssemblyProcessionOrDemonstration : FactStatus) (notListeningToDissuasion : FactStatus) (detentionTenToFifteenDays : FactStatus) :
    art66InstigatingUnlawfulAssemblyNotListeningToDissuasion.expected instigatingOrPlanningUnlawfulAssemblyProcessionOrDemonstration notListeningToDissuasion detentionTenToFifteenDays = .negated ↔ ((instigatingOrPlanningUnlawfulAssemblyProcessionOrDemonstration = .established ∧ notListeningToDissuasion = .established) ∧ detentionTenToFifteenDays = .negated) := by
  cases instigatingOrPlanningUnlawfulAssemblyProcessionOrDemonstration <;> cases notListeningToDissuasion <;> cases detentionTenToFifteenDays <;> decide

theorem art66_instigating_unlawful_assembly_not_listening_to_dissuasion_gate_undetermined_witness :
    art66InstigatingUnlawfulAssemblyNotListeningToDissuasion.expected .undetermined .established .established = .undetermined ∧
    art66InstigatingUnlawfulAssemblyNotListeningToDissuasion.expected .established .undetermined .established = .undetermined ∧
    art66InstigatingUnlawfulAssemblyNotListeningToDissuasion.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art66_instigating_unlawful_assembly_not_listening_to_dissuasion_provision_article : art66InstigatingUnlawfulAssemblyNotListeningToDissuasion.provision.article = .ordinary 66 := by decide

theorem art67_hotel_registration_omission_penalty_tiers_states :
    art67HotelRegistrationOmissionPenaltyTiers.expected .established .established = .established ∧
    art67HotelRegistrationOmissionPenaltyTiers.expected .established .negated = .negated ∧
    art67HotelRegistrationOmissionPenaltyTiers.expected .established .undetermined = .undetermined := by decide

theorem art67_hotel_registration_omission_penalty_tiers_established_iff (hotelRegistrationOmissionOrServingUnidentifiedGuests : FactStatus) (fineOrLightWarningFineTier : FactStatus) :
    art67HotelRegistrationOmissionPenaltyTiers.expected hotelRegistrationOmissionOrServingUnidentifiedGuests fineOrLightWarningFineTier = .established ↔ (hotelRegistrationOmissionOrServingUnidentifiedGuests = .established ∧ fineOrLightWarningFineTier = .established) := by
  cases hotelRegistrationOmissionOrServingUnidentifiedGuests <;> cases fineOrLightWarningFineTier <;> decide

theorem art67_hotel_registration_omission_penalty_tiers_negated_iff (hotelRegistrationOmissionOrServingUnidentifiedGuests : FactStatus) (fineOrLightWarningFineTier : FactStatus) :
    art67HotelRegistrationOmissionPenaltyTiers.expected hotelRegistrationOmissionOrServingUnidentifiedGuests fineOrLightWarningFineTier = .negated ↔ (hotelRegistrationOmissionOrServingUnidentifiedGuests = .established ∧ fineOrLightWarningFineTier = .negated) := by
  cases hotelRegistrationOmissionOrServingUnidentifiedGuests <;> cases fineOrLightWarningFineTier <;> decide

theorem art67_hotel_registration_omission_penalty_tiers_gate_undetermined_witness :
    art67HotelRegistrationOmissionPenaltyTiers.expected .undetermined .established = .undetermined := by decide

theorem art67_hotel_registration_omission_penalty_tiers_provision_article : art67HotelRegistrationOmissionPenaltyTiers.provision.article = .ordinary 67 := by decide

theorem art67_counter_terrorism_law_referral_states :
    art67CounterTerrorismLawReferral.expected .established .established .established .established = .established ∧
    art67CounterTerrorismLawReferral.expected .established .established .established .negated = .negated ∧
    art67CounterTerrorismLawReferral.expected .established .established .established .undetermined = .undetermined := by decide

theorem art67_counter_terrorism_law_referral_established_iff (firstParagraphHotelRegistrationOmission : FactStatus) (hinderingCounterTerrorismWork : FactStatus) (violatingCounterTerrorismLaw : FactStatus) (referralPunishmentUnderCounterTerrorismLaw : FactStatus) :
    art67CounterTerrorismLawReferral.expected firstParagraphHotelRegistrationOmission hinderingCounterTerrorismWork violatingCounterTerrorismLaw referralPunishmentUnderCounterTerrorismLaw = .established ↔ (((firstParagraphHotelRegistrationOmission = .established ∧ hinderingCounterTerrorismWork = .established) ∧ violatingCounterTerrorismLaw = .established) ∧ referralPunishmentUnderCounterTerrorismLaw = .established) := by
  cases firstParagraphHotelRegistrationOmission <;> cases hinderingCounterTerrorismWork <;> cases violatingCounterTerrorismLaw <;> cases referralPunishmentUnderCounterTerrorismLaw <;> decide

theorem art67_counter_terrorism_law_referral_gate_undetermined_witness :
    art67CounterTerrorismLawReferral.expected .undetermined .established .established .established = .undetermined ∧
    art67CounterTerrorismLawReferral.expected .established .undetermined .established .established = .undetermined ∧
    art67CounterTerrorismLawReferral.expected .established .established .undetermined .established = .undetermined ∧
    art67CounterTerrorismLawReferral.expected .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art67_counter_terrorism_law_referral_provision_article : art67CounterTerrorismLawReferral.provision.article = .ordinary 67 := by decide

theorem art67_hotel_knowing_omission_penalty_tiers_states :
    art67HotelKnowingOmissionPenaltyTiers.expected .established .established = .established ∧
    art67HotelKnowingOmissionPenaltyTiers.expected .established .negated = .negated ∧
    art67HotelKnowingOmissionPenaltyTiers.expected .established .undetermined = .undetermined := by decide

theorem art67_hotel_knowing_omission_penalty_tiers_established_iff (oneOfThreeListedHotelKnowingOmissionActs : FactStatus) (fineOrAggravatedDetentionWithOptionalFine : FactStatus) :
    art67HotelKnowingOmissionPenaltyTiers.expected oneOfThreeListedHotelKnowingOmissionActs fineOrAggravatedDetentionWithOptionalFine = .established ↔ (oneOfThreeListedHotelKnowingOmissionActs = .established ∧ fineOrAggravatedDetentionWithOptionalFine = .established) := by
  cases oneOfThreeListedHotelKnowingOmissionActs <;> cases fineOrAggravatedDetentionWithOptionalFine <;> decide

theorem art67_hotel_knowing_omission_penalty_tiers_negated_iff (oneOfThreeListedHotelKnowingOmissionActs : FactStatus) (fineOrAggravatedDetentionWithOptionalFine : FactStatus) :
    art67HotelKnowingOmissionPenaltyTiers.expected oneOfThreeListedHotelKnowingOmissionActs fineOrAggravatedDetentionWithOptionalFine = .negated ↔ (oneOfThreeListedHotelKnowingOmissionActs = .established ∧ fineOrAggravatedDetentionWithOptionalFine = .negated) := by
  cases oneOfThreeListedHotelKnowingOmissionActs <;> cases fineOrAggravatedDetentionWithOptionalFine <;> decide

theorem art67_hotel_knowing_omission_penalty_tiers_gate_undetermined_witness :
    art67HotelKnowingOmissionPenaltyTiers.expected .undetermined .established = .undetermined := by decide

theorem art67_hotel_knowing_omission_penalty_tiers_provision_article : art67HotelKnowingOmissionPenaltyTiers.provision.article = .ordinary 67 := by decide

theorem art68_landlord_registration_omission_penalty_tiers_states :
    art68LandlordRegistrationOmissionPenaltyTiers.expected .established .established = .established ∧
    art68LandlordRegistrationOmissionPenaltyTiers.expected .established .negated = .negated ∧
    art68LandlordRegistrationOmissionPenaltyTiers.expected .established .undetermined = .undetermined := by decide

theorem art68_landlord_registration_omission_penalty_tiers_established_iff (landlordLettingToUnidentifiedTenantOrRegistrationOmission : FactStatus) (fineOrLightWarningFineTier : FactStatus) :
    art68LandlordRegistrationOmissionPenaltyTiers.expected landlordLettingToUnidentifiedTenantOrRegistrationOmission fineOrLightWarningFineTier = .established ↔ (landlordLettingToUnidentifiedTenantOrRegistrationOmission = .established ∧ fineOrLightWarningFineTier = .established) := by
  cases landlordLettingToUnidentifiedTenantOrRegistrationOmission <;> cases fineOrLightWarningFineTier <;> decide

theorem art68_landlord_registration_omission_penalty_tiers_negated_iff (landlordLettingToUnidentifiedTenantOrRegistrationOmission : FactStatus) (fineOrLightWarningFineTier : FactStatus) :
    art68LandlordRegistrationOmissionPenaltyTiers.expected landlordLettingToUnidentifiedTenantOrRegistrationOmission fineOrLightWarningFineTier = .negated ↔ (landlordLettingToUnidentifiedTenantOrRegistrationOmission = .established ∧ fineOrLightWarningFineTier = .negated) := by
  cases landlordLettingToUnidentifiedTenantOrRegistrationOmission <;> cases fineOrLightWarningFineTier <;> decide

theorem art68_landlord_registration_omission_penalty_tiers_gate_undetermined_witness :
    art68LandlordRegistrationOmissionPenaltyTiers.expected .undetermined .established = .undetermined := by decide

theorem art68_landlord_registration_omission_penalty_tiers_provision_article : art68LandlordRegistrationOmissionPenaltyTiers.provision.article = .ordinary 68 := by decide

theorem art68_landlord_failure_to_report_tenant_crime_penalty_tiers_states :
    art68LandlordFailureToReportTenantCrimePenaltyTiers.expected .established .established .established = .established ∧
    art68LandlordFailureToReportTenantCrimePenaltyTiers.expected .established .established .negated = .negated ∧
    art68LandlordFailureToReportTenantCrimePenaltyTiers.expected .established .established .undetermined = .undetermined := by decide

theorem art68_landlord_failure_to_report_tenant_crime_penalty_tiers_established_iff (landlordKnowingTenantUsesPremisesForCrime : FactStatus) (failureToReportToPublicSecurityOrgan : FactStatus) (fineOrAggravatedDetentionWithOptionalFine : FactStatus) :
    art68LandlordFailureToReportTenantCrimePenaltyTiers.expected landlordKnowingTenantUsesPremisesForCrime failureToReportToPublicSecurityOrgan fineOrAggravatedDetentionWithOptionalFine = .established ↔ ((landlordKnowingTenantUsesPremisesForCrime = .established ∧ failureToReportToPublicSecurityOrgan = .established) ∧ fineOrAggravatedDetentionWithOptionalFine = .established) := by
  cases landlordKnowingTenantUsesPremisesForCrime <;> cases failureToReportToPublicSecurityOrgan <;> cases fineOrAggravatedDetentionWithOptionalFine <;> decide

theorem art68_landlord_failure_to_report_tenant_crime_penalty_tiers_negated_iff (landlordKnowingTenantUsesPremisesForCrime : FactStatus) (failureToReportToPublicSecurityOrgan : FactStatus) (fineOrAggravatedDetentionWithOptionalFine : FactStatus) :
    art68LandlordFailureToReportTenantCrimePenaltyTiers.expected landlordKnowingTenantUsesPremisesForCrime failureToReportToPublicSecurityOrgan fineOrAggravatedDetentionWithOptionalFine = .negated ↔ ((landlordKnowingTenantUsesPremisesForCrime = .established ∧ failureToReportToPublicSecurityOrgan = .established) ∧ fineOrAggravatedDetentionWithOptionalFine = .negated) := by
  cases landlordKnowingTenantUsesPremisesForCrime <;> cases failureToReportToPublicSecurityOrgan <;> cases fineOrAggravatedDetentionWithOptionalFine <;> decide

theorem art68_landlord_failure_to_report_tenant_crime_penalty_tiers_gate_undetermined_witness :
    art68LandlordFailureToReportTenantCrimePenaltyTiers.expected .established .undetermined .established = .undetermined ∧
    art68LandlordFailureToReportTenantCrimePenaltyTiers.expected .undetermined .established .established = .undetermined ∧
    art68LandlordFailureToReportTenantCrimePenaltyTiers.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art68_landlord_failure_to_report_tenant_crime_penalty_tiers_provision_article : art68LandlordFailureToReportTenantCrimePenaltyTiers.provision.article = .ordinary 68 := by decide

theorem art69_special_trade_information_registration_omission_penalty_tiers_states :
    art69SpecialTradeInformationRegistrationOmissionPenaltyTiers.expected .established .established .established = .established ∧
    art69SpecialTradeInformationRegistrationOmissionPenaltyTiers.expected .established .established .negated = .negated ∧
    art69SpecialTradeInformationRegistrationOmissionPenaltyTiers.expected .established .established .undetermined = .undetermined := by decide

theorem art69_special_trade_information_registration_omission_penalty_tiers_established_iff (specialTradeOperatorViolatingInformationRegistrationRules : FactStatus) (refusalToCorrectOrCausingConsequences : FactStatus) (warningOrDetentionFineForResponsiblePersons : FactStatus) :
    art69SpecialTradeInformationRegistrationOmissionPenaltyTiers.expected specialTradeOperatorViolatingInformationRegistrationRules refusalToCorrectOrCausingConsequences warningOrDetentionFineForResponsiblePersons = .established ↔ ((specialTradeOperatorViolatingInformationRegistrationRules = .established ∧ refusalToCorrectOrCausingConsequences = .established) ∧ warningOrDetentionFineForResponsiblePersons = .established) := by
  cases specialTradeOperatorViolatingInformationRegistrationRules <;> cases refusalToCorrectOrCausingConsequences <;> cases warningOrDetentionFineForResponsiblePersons <;> decide

theorem art69_special_trade_information_registration_omission_penalty_tiers_negated_iff (specialTradeOperatorViolatingInformationRegistrationRules : FactStatus) (refusalToCorrectOrCausingConsequences : FactStatus) (warningOrDetentionFineForResponsiblePersons : FactStatus) :
    art69SpecialTradeInformationRegistrationOmissionPenaltyTiers.expected specialTradeOperatorViolatingInformationRegistrationRules refusalToCorrectOrCausingConsequences warningOrDetentionFineForResponsiblePersons = .negated ↔ ((specialTradeOperatorViolatingInformationRegistrationRules = .established ∧ refusalToCorrectOrCausingConsequences = .established) ∧ warningOrDetentionFineForResponsiblePersons = .negated) := by
  cases specialTradeOperatorViolatingInformationRegistrationRules <;> cases refusalToCorrectOrCausingConsequences <;> cases warningOrDetentionFineForResponsiblePersons <;> decide

theorem art69_special_trade_information_registration_omission_penalty_tiers_gate_undetermined_witness :
    art69SpecialTradeInformationRegistrationOmissionPenaltyTiers.expected .established .undetermined .established = .undetermined ∧
    art69SpecialTradeInformationRegistrationOmissionPenaltyTiers.expected .undetermined .established .established = .undetermined ∧
    art69SpecialTradeInformationRegistrationOmissionPenaltyTiers.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art69_special_trade_information_registration_omission_penalty_tiers_provision_article : art69SpecialTradeInformationRegistrationOmissionPenaltyTiers.provision.article = .ordinary 69 := by decide

theorem art70_illegal_surveillance_devices_penalty_tiers_states :
    art70IllegalSurveillanceDevicesPenaltyTiers.expected .established .established = .established ∧
    art70IllegalSurveillanceDevicesPenaltyTiers.expected .established .negated = .negated ∧
    art70IllegalSurveillanceDevicesPenaltyTiers.expected .established .undetermined = .undetermined := by decide

theorem art70_illegal_surveillance_devices_penalty_tiers_established_iff (illegalInstallingUsingOrProvidingSurveillanceDevices : FactStatus) (detentionOrFineOrAggravatedDetentionWithMandatoryFine : FactStatus) :
    art70IllegalSurveillanceDevicesPenaltyTiers.expected illegalInstallingUsingOrProvidingSurveillanceDevices detentionOrFineOrAggravatedDetentionWithMandatoryFine = .established ↔ (illegalInstallingUsingOrProvidingSurveillanceDevices = .established ∧ detentionOrFineOrAggravatedDetentionWithMandatoryFine = .established) := by
  cases illegalInstallingUsingOrProvidingSurveillanceDevices <;> cases detentionOrFineOrAggravatedDetentionWithMandatoryFine <;> decide

theorem art70_illegal_surveillance_devices_penalty_tiers_negated_iff (illegalInstallingUsingOrProvidingSurveillanceDevices : FactStatus) (detentionOrFineOrAggravatedDetentionWithMandatoryFine : FactStatus) :
    art70IllegalSurveillanceDevicesPenaltyTiers.expected illegalInstallingUsingOrProvidingSurveillanceDevices detentionOrFineOrAggravatedDetentionWithMandatoryFine = .negated ↔ (illegalInstallingUsingOrProvidingSurveillanceDevices = .established ∧ detentionOrFineOrAggravatedDetentionWithMandatoryFine = .negated) := by
  cases illegalInstallingUsingOrProvidingSurveillanceDevices <;> cases detentionOrFineOrAggravatedDetentionWithMandatoryFine <;> decide

theorem art70_illegal_surveillance_devices_penalty_tiers_gate_undetermined_witness :
    art70IllegalSurveillanceDevicesPenaltyTiers.expected .undetermined .established = .undetermined := by decide

theorem art70_illegal_surveillance_devices_penalty_tiers_provision_article : art70IllegalSurveillanceDevicesPenaltyTiers.provision.article = .ordinary 70 := by decide

theorem art71_pawn_and_recycling_violations_penalty_tiers_states :
    art71PawnAndRecyclingViolationsPenaltyTiers.expected .established .established = .established ∧
    art71PawnAndRecyclingViolationsPenaltyTiers.expected .established .negated = .negated ∧
    art71PawnAndRecyclingViolationsPenaltyTiers.expected .established .undetermined = .undetermined := by decide

theorem art71_pawn_and_recycling_violations_penalty_tiers_established_iff (oneOfFourListedPawnOrRecyclingViolations : FactStatus) (fineOrAggravatedDetentionWithMandatoryFine : FactStatus) :
    art71PawnAndRecyclingViolationsPenaltyTiers.expected oneOfFourListedPawnOrRecyclingViolations fineOrAggravatedDetentionWithMandatoryFine = .established ↔ (oneOfFourListedPawnOrRecyclingViolations = .established ∧ fineOrAggravatedDetentionWithMandatoryFine = .established) := by
  cases oneOfFourListedPawnOrRecyclingViolations <;> cases fineOrAggravatedDetentionWithMandatoryFine <;> decide

theorem art71_pawn_and_recycling_violations_penalty_tiers_negated_iff (oneOfFourListedPawnOrRecyclingViolations : FactStatus) (fineOrAggravatedDetentionWithMandatoryFine : FactStatus) :
    art71PawnAndRecyclingViolationsPenaltyTiers.expected oneOfFourListedPawnOrRecyclingViolations fineOrAggravatedDetentionWithMandatoryFine = .negated ↔ (oneOfFourListedPawnOrRecyclingViolations = .established ∧ fineOrAggravatedDetentionWithMandatoryFine = .negated) := by
  cases oneOfFourListedPawnOrRecyclingViolations <;> cases fineOrAggravatedDetentionWithMandatoryFine <;> decide

theorem art71_pawn_and_recycling_violations_penalty_tiers_gate_undetermined_witness :
    art71PawnAndRecyclingViolationsPenaltyTiers.expected .undetermined .established = .undetermined := by decide

theorem art71_pawn_and_recycling_violations_penalty_tiers_provision_article : art71PawnAndRecyclingViolationsPenaltyTiers.provision.article = .ordinary 71 := by decide

theorem art72_evidence_and_seized_property_interference_penalty_tiers_states :
    art72EvidenceAndSeizedPropertyInterferencePenaltyTiers.expected .established .established = .established ∧
    art72EvidenceAndSeizedPropertyInterferencePenaltyTiers.expected .established .negated = .negated ∧
    art72EvidenceAndSeizedPropertyInterferencePenaltyTiers.expected .established .undetermined = .undetermined := by decide

theorem art72_evidence_and_seized_property_interference_penalty_tiers_established_iff (oneOfFourListedEvidenceOrSeizedPropertyActs : FactStatus) (detentionWithOptionalFineOrLightTier : FactStatus) :
    art72EvidenceAndSeizedPropertyInterferencePenaltyTiers.expected oneOfFourListedEvidenceOrSeizedPropertyActs detentionWithOptionalFineOrLightTier = .established ↔ (oneOfFourListedEvidenceOrSeizedPropertyActs = .established ∧ detentionWithOptionalFineOrLightTier = .established) := by
  cases oneOfFourListedEvidenceOrSeizedPropertyActs <;> cases detentionWithOptionalFineOrLightTier <;> decide

theorem art72_evidence_and_seized_property_interference_penalty_tiers_negated_iff (oneOfFourListedEvidenceOrSeizedPropertyActs : FactStatus) (detentionWithOptionalFineOrLightTier : FactStatus) :
    art72EvidenceAndSeizedPropertyInterferencePenaltyTiers.expected oneOfFourListedEvidenceOrSeizedPropertyActs detentionWithOptionalFineOrLightTier = .negated ↔ (oneOfFourListedEvidenceOrSeizedPropertyActs = .established ∧ detentionWithOptionalFineOrLightTier = .negated) := by
  cases oneOfFourListedEvidenceOrSeizedPropertyActs <;> cases detentionWithOptionalFineOrLightTier <;> decide

theorem art72_evidence_and_seized_property_interference_penalty_tiers_gate_undetermined_witness :
    art72EvidenceAndSeizedPropertyInterferencePenaltyTiers.expected .undetermined .established = .undetermined := by decide

theorem art72_evidence_and_seized_property_interference_penalty_tiers_provision_article : art72EvidenceAndSeizedPropertyInterferencePenaltyTiers.provision.article = .ordinary 72 := by decide

theorem art73_violation_of_prohibition_orders_penalty_tiers_states :
    art73ViolationOfProhibitionOrdersPenaltyTiers.expected .established .established = .established ∧
    art73ViolationOfProhibitionOrdersPenaltyTiers.expected .established .negated = .negated ∧
    art73ViolationOfProhibitionOrdersPenaltyTiers.expected .established .undetermined = .undetermined := by decide

theorem art73_violation_of_prohibition_orders_penalty_tiers_established_iff (oneOfThreeListedProhibitionOrderViolations : FactStatus) (warningFineOrAggravatedDetentionWithOptionalFine : FactStatus) :
    art73ViolationOfProhibitionOrdersPenaltyTiers.expected oneOfThreeListedProhibitionOrderViolations warningFineOrAggravatedDetentionWithOptionalFine = .established ↔ (oneOfThreeListedProhibitionOrderViolations = .established ∧ warningFineOrAggravatedDetentionWithOptionalFine = .established) := by
  cases oneOfThreeListedProhibitionOrderViolations <;> cases warningFineOrAggravatedDetentionWithOptionalFine <;> decide

theorem art73_violation_of_prohibition_orders_penalty_tiers_negated_iff (oneOfThreeListedProhibitionOrderViolations : FactStatus) (warningFineOrAggravatedDetentionWithOptionalFine : FactStatus) :
    art73ViolationOfProhibitionOrdersPenaltyTiers.expected oneOfThreeListedProhibitionOrderViolations warningFineOrAggravatedDetentionWithOptionalFine = .negated ↔ (oneOfThreeListedProhibitionOrderViolations = .established ∧ warningFineOrAggravatedDetentionWithOptionalFine = .negated) := by
  cases oneOfThreeListedProhibitionOrderViolations <;> cases warningFineOrAggravatedDetentionWithOptionalFine <;> decide

theorem art73_violation_of_prohibition_orders_penalty_tiers_gate_undetermined_witness :
    art73ViolationOfProhibitionOrdersPenaltyTiers.expected .undetermined .established = .undetermined := by decide

theorem art73_violation_of_prohibition_orders_penalty_tiers_provision_article : art73ViolationOfProhibitionOrdersPenaltyTiers.provision.article = .ordinary 73 := by decide

theorem art74_escape_of_lawfully_detained_offender_penalty_tiers_states :
    art74EscapeOfLawfullyDetainedOffenderPenaltyTiers.expected .established .established = .established ∧
    art74EscapeOfLawfullyDetainedOffenderPenaltyTiers.expected .established .negated = .negated ∧
    art74EscapeOfLawfullyDetainedOffenderPenaltyTiers.expected .established .undetermined = .undetermined := by decide

theorem art74_escape_of_lawfully_detained_offender_penalty_tiers_established_iff (escapeOfLawfullyDetainedOffender : FactStatus) (detentionTenToFifteenOrLightTier : FactStatus) :
    art74EscapeOfLawfullyDetainedOffenderPenaltyTiers.expected escapeOfLawfullyDetainedOffender detentionTenToFifteenOrLightTier = .established ↔ (escapeOfLawfullyDetainedOffender = .established ∧ detentionTenToFifteenOrLightTier = .established) := by
  cases escapeOfLawfullyDetainedOffender <;> cases detentionTenToFifteenOrLightTier <;> decide

theorem art74_escape_of_lawfully_detained_offender_penalty_tiers_negated_iff (escapeOfLawfullyDetainedOffender : FactStatus) (detentionTenToFifteenOrLightTier : FactStatus) :
    art74EscapeOfLawfullyDetainedOffenderPenaltyTiers.expected escapeOfLawfullyDetainedOffender detentionTenToFifteenOrLightTier = .negated ↔ (escapeOfLawfullyDetainedOffender = .established ∧ detentionTenToFifteenOrLightTier = .negated) := by
  cases escapeOfLawfullyDetainedOffender <;> cases detentionTenToFifteenOrLightTier <;> decide

theorem art74_escape_of_lawfully_detained_offender_penalty_tiers_gate_undetermined_witness :
    art74EscapeOfLawfullyDetainedOffenderPenaltyTiers.expected .undetermined .established = .undetermined := by decide

theorem art74_escape_of_lawfully_detained_offender_penalty_tiers_provision_article : art74EscapeOfLawfullyDetainedOffenderPenaltyTiers.provision.article = .ordinary 74 := by decide

theorem art75_damage_to_cultural_relics_penalty_tiers_states :
    art75DamageToCulturalRelicsPenaltyTiers.expected .established .established = .established ∧
    art75DamageToCulturalRelicsPenaltyTiers.expected .established .negated = .negated ∧
    art75DamageToCulturalRelicsPenaltyTiers.expected .established .undetermined = .undetermined := by decide

theorem art75_damage_to_cultural_relics_penalty_tiers_established_iff (oneOfTwoListedCulturalRelicsDamageActs : FactStatus) (warningFineOrAggravatedDetentionWithMandatoryFine : FactStatus) :
    art75DamageToCulturalRelicsPenaltyTiers.expected oneOfTwoListedCulturalRelicsDamageActs warningFineOrAggravatedDetentionWithMandatoryFine = .established ↔ (oneOfTwoListedCulturalRelicsDamageActs = .established ∧ warningFineOrAggravatedDetentionWithMandatoryFine = .established) := by
  cases oneOfTwoListedCulturalRelicsDamageActs <;> cases warningFineOrAggravatedDetentionWithMandatoryFine <;> decide

theorem art75_damage_to_cultural_relics_penalty_tiers_negated_iff (oneOfTwoListedCulturalRelicsDamageActs : FactStatus) (warningFineOrAggravatedDetentionWithMandatoryFine : FactStatus) :
    art75DamageToCulturalRelicsPenaltyTiers.expected oneOfTwoListedCulturalRelicsDamageActs warningFineOrAggravatedDetentionWithMandatoryFine = .negated ↔ (oneOfTwoListedCulturalRelicsDamageActs = .established ∧ warningFineOrAggravatedDetentionWithMandatoryFine = .negated) := by
  cases oneOfTwoListedCulturalRelicsDamageActs <;> cases warningFineOrAggravatedDetentionWithMandatoryFine <;> decide

theorem art75_damage_to_cultural_relics_penalty_tiers_gate_undetermined_witness :
    art75DamageToCulturalRelicsPenaltyTiers.expected .undetermined .established = .undetermined := by decide

theorem art75_damage_to_cultural_relics_penalty_tiers_provision_article : art75DamageToCulturalRelicsPenaltyTiers.provision.article = .ordinary 75 := by decide

theorem art76_unauthorized_driving_of_vehicles_penalty_tiers_states :
    art76UnauthorizedDrivingOfVehiclesPenaltyTiers.expected .established .established = .established ∧
    art76UnauthorizedDrivingOfVehiclesPenaltyTiers.expected .established .negated = .negated ∧
    art76UnauthorizedDrivingOfVehiclesPenaltyTiers.expected .established .undetermined = .undetermined := by decide

theorem art76_unauthorized_driving_of_vehicles_penalty_tiers_established_iff (oneOfTwoListedUnauthorizedDrivingActs : FactStatus) (fineOrAggravatedDetentionWithOptionalFine : FactStatus) :
    art76UnauthorizedDrivingOfVehiclesPenaltyTiers.expected oneOfTwoListedUnauthorizedDrivingActs fineOrAggravatedDetentionWithOptionalFine = .established ↔ (oneOfTwoListedUnauthorizedDrivingActs = .established ∧ fineOrAggravatedDetentionWithOptionalFine = .established) := by
  cases oneOfTwoListedUnauthorizedDrivingActs <;> cases fineOrAggravatedDetentionWithOptionalFine <;> decide

theorem art76_unauthorized_driving_of_vehicles_penalty_tiers_negated_iff (oneOfTwoListedUnauthorizedDrivingActs : FactStatus) (fineOrAggravatedDetentionWithOptionalFine : FactStatus) :
    art76UnauthorizedDrivingOfVehiclesPenaltyTiers.expected oneOfTwoListedUnauthorizedDrivingActs fineOrAggravatedDetentionWithOptionalFine = .negated ↔ (oneOfTwoListedUnauthorizedDrivingActs = .established ∧ fineOrAggravatedDetentionWithOptionalFine = .negated) := by
  cases oneOfTwoListedUnauthorizedDrivingActs <;> cases fineOrAggravatedDetentionWithOptionalFine <;> decide

theorem art76_unauthorized_driving_of_vehicles_penalty_tiers_gate_undetermined_witness :
    art76UnauthorizedDrivingOfVehiclesPenaltyTiers.expected .undetermined .established = .undetermined := by decide

theorem art76_unauthorized_driving_of_vehicles_penalty_tiers_provision_article : art76UnauthorizedDrivingOfVehiclesPenaltyTiers.provision.article = .ordinary 76 := by decide

theorem art77_desecration_of_tombs_and_corpse_placement_penalty_tiers_states :
    art77DesecrationOfTombsAndCorpsePlacementPenaltyTiers.expected .established .established = .established ∧
    art77DesecrationOfTombsAndCorpsePlacementPenaltyTiers.expected .established .negated = .negated ∧
    art77DesecrationOfTombsAndCorpsePlacementPenaltyTiers.expected .established .undetermined = .undetermined := by decide

theorem art77_desecration_of_tombs_and_corpse_placement_penalty_tiers_established_iff (oneOfTwoListedTombOrCorpseActs : FactStatus) (detentionOrAggravatedDetentionWithOptionalFine : FactStatus) :
    art77DesecrationOfTombsAndCorpsePlacementPenaltyTiers.expected oneOfTwoListedTombOrCorpseActs detentionOrAggravatedDetentionWithOptionalFine = .established ↔ (oneOfTwoListedTombOrCorpseActs = .established ∧ detentionOrAggravatedDetentionWithOptionalFine = .established) := by
  cases oneOfTwoListedTombOrCorpseActs <;> cases detentionOrAggravatedDetentionWithOptionalFine <;> decide

theorem art77_desecration_of_tombs_and_corpse_placement_penalty_tiers_negated_iff (oneOfTwoListedTombOrCorpseActs : FactStatus) (detentionOrAggravatedDetentionWithOptionalFine : FactStatus) :
    art77DesecrationOfTombsAndCorpsePlacementPenaltyTiers.expected oneOfTwoListedTombOrCorpseActs detentionOrAggravatedDetentionWithOptionalFine = .negated ↔ (oneOfTwoListedTombOrCorpseActs = .established ∧ detentionOrAggravatedDetentionWithOptionalFine = .negated) := by
  cases oneOfTwoListedTombOrCorpseActs <;> cases detentionOrAggravatedDetentionWithOptionalFine <;> decide

theorem art77_desecration_of_tombs_and_corpse_placement_penalty_tiers_gate_undetermined_witness :
    art77DesecrationOfTombsAndCorpsePlacementPenaltyTiers.expected .undetermined .established = .undetermined := by decide

theorem art77_desecration_of_tombs_and_corpse_placement_penalty_tiers_provision_article : art77DesecrationOfTombsAndCorpsePlacementPenaltyTiers.provision.article = .ordinary 77 := by decide

theorem art78_prostitution_penalty_tiers_states :
    art78ProstitutionPenaltyTiers.expected .established .established = .established ∧
    art78ProstitutionPenaltyTiers.expected .established .negated = .negated ∧
    art78ProstitutionPenaltyTiers.expected .established .undetermined = .undetermined := by decide

theorem art78_prostitution_penalty_tiers_established_iff (prostitutionOrVisitingProstitute : FactStatus) (detentionWithOptionalFineOrLightTier : FactStatus) :
    art78ProstitutionPenaltyTiers.expected prostitutionOrVisitingProstitute detentionWithOptionalFineOrLightTier = .established ↔ (prostitutionOrVisitingProstitute = .established ∧ detentionWithOptionalFineOrLightTier = .established) := by
  cases prostitutionOrVisitingProstitute <;> cases detentionWithOptionalFineOrLightTier <;> decide

theorem art78_prostitution_penalty_tiers_negated_iff (prostitutionOrVisitingProstitute : FactStatus) (detentionWithOptionalFineOrLightTier : FactStatus) :
    art78ProstitutionPenaltyTiers.expected prostitutionOrVisitingProstitute detentionWithOptionalFineOrLightTier = .negated ↔ (prostitutionOrVisitingProstitute = .established ∧ detentionWithOptionalFineOrLightTier = .negated) := by
  cases prostitutionOrVisitingProstitute <;> cases detentionWithOptionalFineOrLightTier <;> decide

theorem art78_prostitution_penalty_tiers_gate_undetermined_witness :
    art78ProstitutionPenaltyTiers.expected .undetermined .established = .undetermined := by decide

theorem art78_prostitution_penalty_tiers_provision_article : art78ProstitutionPenaltyTiers.provision.article = .ordinary 78 := by decide

theorem art78_soliciting_in_public_place_penalty_states :
    art78SolicitingInPublicPlacePenalty.expected .established .established = .established ∧
    art78SolicitingInPublicPlacePenalty.expected .established .negated = .negated ∧
    art78SolicitingInPublicPlacePenalty.expected .established .undetermined = .undetermined := by decide

theorem art78_soliciting_in_public_place_penalty_established_iff (solicitingProstitutionInPublicPlace : FactStatus) (detentionOrFineUpToFiveDaysOrOneThousandYuan : FactStatus) :
    art78SolicitingInPublicPlacePenalty.expected solicitingProstitutionInPublicPlace detentionOrFineUpToFiveDaysOrOneThousandYuan = .established ↔ (solicitingProstitutionInPublicPlace = .established ∧ detentionOrFineUpToFiveDaysOrOneThousandYuan = .established) := by
  cases solicitingProstitutionInPublicPlace <;> cases detentionOrFineUpToFiveDaysOrOneThousandYuan <;> decide

theorem art78_soliciting_in_public_place_penalty_negated_iff (solicitingProstitutionInPublicPlace : FactStatus) (detentionOrFineUpToFiveDaysOrOneThousandYuan : FactStatus) :
    art78SolicitingInPublicPlacePenalty.expected solicitingProstitutionInPublicPlace detentionOrFineUpToFiveDaysOrOneThousandYuan = .negated ↔ (solicitingProstitutionInPublicPlace = .established ∧ detentionOrFineUpToFiveDaysOrOneThousandYuan = .negated) := by
  cases solicitingProstitutionInPublicPlace <;> cases detentionOrFineUpToFiveDaysOrOneThousandYuan <;> decide

theorem art78_soliciting_in_public_place_penalty_gate_undetermined_witness :
    art78SolicitingInPublicPlacePenalty.expected .undetermined .established = .undetermined := by decide

theorem art78_soliciting_in_public_place_penalty_provision_article : art78SolicitingInPublicPlacePenalty.provision.article = .ordinary 78 := by decide

theorem art79_inducing_or_harboring_prostitution_penalty_tiers_states :
    art79InducingOrHarboringProstitutionPenaltyTiers.expected .established .established = .established ∧
    art79InducingOrHarboringProstitutionPenaltyTiers.expected .established .negated = .negated ∧
    art79InducingOrHarboringProstitutionPenaltyTiers.expected .established .undetermined = .undetermined := by decide

theorem art79_inducing_or_harboring_prostitution_penalty_tiers_established_iff (inducingAccommodatingOrIntroducingProstitution : FactStatus) (detentionWithOptionalFineOrLightTier : FactStatus) :
    art79InducingOrHarboringProstitutionPenaltyTiers.expected inducingAccommodatingOrIntroducingProstitution detentionWithOptionalFineOrLightTier = .established ↔ (inducingAccommodatingOrIntroducingProstitution = .established ∧ detentionWithOptionalFineOrLightTier = .established) := by
  cases inducingAccommodatingOrIntroducingProstitution <;> cases detentionWithOptionalFineOrLightTier <;> decide

theorem art79_inducing_or_harboring_prostitution_penalty_tiers_negated_iff (inducingAccommodatingOrIntroducingProstitution : FactStatus) (detentionWithOptionalFineOrLightTier : FactStatus) :
    art79InducingOrHarboringProstitutionPenaltyTiers.expected inducingAccommodatingOrIntroducingProstitution detentionWithOptionalFineOrLightTier = .negated ↔ (inducingAccommodatingOrIntroducingProstitution = .established ∧ detentionWithOptionalFineOrLightTier = .negated) := by
  cases inducingAccommodatingOrIntroducingProstitution <;> cases detentionWithOptionalFineOrLightTier <;> decide

theorem art79_inducing_or_harboring_prostitution_penalty_tiers_gate_undetermined_witness :
    art79InducingOrHarboringProstitutionPenaltyTiers.expected .undetermined .established = .undetermined := by decide

theorem art79_inducing_or_harboring_prostitution_penalty_tiers_provision_article : art79InducingOrHarboringProstitutionPenaltyTiers.provision.article = .ordinary 79 := by decide

theorem art80_obscene_materials_penalty_tiers_states :
    art80ObsceneMaterialsPenaltyTiers.expected .established .established = .established ∧
    art80ObsceneMaterialsPenaltyTiers.expected .established .negated = .negated ∧
    art80ObsceneMaterialsPenaltyTiers.expected .established .undetermined = .undetermined := by decide

theorem art80_obscene_materials_penalty_tiers_established_iff (producingTransportingOrDisseminatingObsceneMaterials : FactStatus) (detentionWithOptionalFineOrLightTier : FactStatus) :
    art80ObsceneMaterialsPenaltyTiers.expected producingTransportingOrDisseminatingObsceneMaterials detentionWithOptionalFineOrLightTier = .established ↔ (producingTransportingOrDisseminatingObsceneMaterials = .established ∧ detentionWithOptionalFineOrLightTier = .established) := by
  cases producingTransportingOrDisseminatingObsceneMaterials <;> cases detentionWithOptionalFineOrLightTier <;> decide

theorem art80_obscene_materials_penalty_tiers_negated_iff (producingTransportingOrDisseminatingObsceneMaterials : FactStatus) (detentionWithOptionalFineOrLightTier : FactStatus) :
    art80ObsceneMaterialsPenaltyTiers.expected producingTransportingOrDisseminatingObsceneMaterials detentionWithOptionalFineOrLightTier = .negated ↔ (producingTransportingOrDisseminatingObsceneMaterials = .established ∧ detentionWithOptionalFineOrLightTier = .negated) := by
  cases producingTransportingOrDisseminatingObsceneMaterials <;> cases detentionWithOptionalFineOrLightTier <;> decide

theorem art80_obscene_materials_penalty_tiers_gate_undetermined_witness :
    art80ObsceneMaterialsPenaltyTiers.expected .undetermined .established = .undetermined := by decide

theorem art80_obscene_materials_penalty_tiers_provision_article : art80ObsceneMaterialsPenaltyTiers.provision.article = .ordinary 80 := by decide

theorem art80_obscene_materials_involving_minors_aggravated_penalty_states :
    art80ObsceneMaterialsInvolvingMinorsAggravatedPenalty.expected .established .established = .established ∧
    art80ObsceneMaterialsInvolvingMinorsAggravatedPenalty.expected .established .negated = .negated ∧
    art80ObsceneMaterialsInvolvingMinorsAggravatedPenalty.expected .established .undetermined = .undetermined := by decide

theorem art80_obscene_materials_involving_minors_aggravated_penalty_established_iff (obsceneMaterialsOrInformationInvolvingMinors : FactStatus) (aggravatedPenaltyWithinStatutoryTier : FactStatus) :
    art80ObsceneMaterialsInvolvingMinorsAggravatedPenalty.expected obsceneMaterialsOrInformationInvolvingMinors aggravatedPenaltyWithinStatutoryTier = .established ↔ (obsceneMaterialsOrInformationInvolvingMinors = .established ∧ aggravatedPenaltyWithinStatutoryTier = .established) := by
  cases obsceneMaterialsOrInformationInvolvingMinors <;> cases aggravatedPenaltyWithinStatutoryTier <;> decide

theorem art80_obscene_materials_involving_minors_aggravated_penalty_negated_iff (obsceneMaterialsOrInformationInvolvingMinors : FactStatus) (aggravatedPenaltyWithinStatutoryTier : FactStatus) :
    art80ObsceneMaterialsInvolvingMinorsAggravatedPenalty.expected obsceneMaterialsOrInformationInvolvingMinors aggravatedPenaltyWithinStatutoryTier = .negated ↔ (obsceneMaterialsOrInformationInvolvingMinors = .established ∧ aggravatedPenaltyWithinStatutoryTier = .negated) := by
  cases obsceneMaterialsOrInformationInvolvingMinors <;> cases aggravatedPenaltyWithinStatutoryTier <;> decide

theorem art80_obscene_materials_involving_minors_aggravated_penalty_gate_undetermined_witness :
    art80ObsceneMaterialsInvolvingMinorsAggravatedPenalty.expected .undetermined .established = .undetermined := by decide

theorem art80_obscene_materials_involving_minors_aggravated_penalty_provision_article : art80ObsceneMaterialsInvolvingMinorsAggravatedPenalty.provision.article = .ordinary 80 := by decide

theorem art81_organizing_obscene_performances_penalty_states :
    art81OrganizingObscenePerformancesPenalty.expected .established .established = .established ∧
    art81OrganizingObscenePerformancesPenalty.expected .established .negated = .negated ∧
    art81OrganizingObscenePerformancesPenalty.expected .established .undetermined = .undetermined := by decide

theorem art81_organizing_obscene_performances_penalty_established_iff (oneOfThreeListedObscenePerformanceActs : FactStatus) (detentionWithMandatoryFine : FactStatus) :
    art81OrganizingObscenePerformancesPenalty.expected oneOfThreeListedObscenePerformanceActs detentionWithMandatoryFine = .established ↔ (oneOfThreeListedObscenePerformanceActs = .established ∧ detentionWithMandatoryFine = .established) := by
  cases oneOfThreeListedObscenePerformanceActs <;> cases detentionWithMandatoryFine <;> decide

theorem art81_organizing_obscene_performances_penalty_negated_iff (oneOfThreeListedObscenePerformanceActs : FactStatus) (detentionWithMandatoryFine : FactStatus) :
    art81OrganizingObscenePerformancesPenalty.expected oneOfThreeListedObscenePerformanceActs detentionWithMandatoryFine = .negated ↔ (oneOfThreeListedObscenePerformanceActs = .established ∧ detentionWithMandatoryFine = .negated) := by
  cases oneOfThreeListedObscenePerformanceActs <;> cases detentionWithMandatoryFine <;> decide

theorem art81_organizing_obscene_performances_penalty_gate_undetermined_witness :
    art81OrganizingObscenePerformancesPenalty.expected .undetermined .established = .undetermined := by decide

theorem art81_organizing_obscene_performances_penalty_provision_article : art81OrganizingObscenePerformancesPenalty.provision.article = .ordinary 81 := by decide

theorem art81_knowingly_providing_conditions_referral_penalty_states :
    art81KnowinglyProvidingConditionsReferralPenalty.expected .established .established .established = .established ∧
    art81KnowinglyProvidingConditionsReferralPenalty.expected .established .established .negated = .negated ∧
    art81KnowinglyProvidingConditionsReferralPenalty.expected .established .established .undetermined = .undetermined := by decide

theorem art81_knowingly_providing_conditions_referral_penalty_established_iff (knowingOfFirstParagraphActivities : FactStatus) (providingConditionsForThem : FactStatus) (referralPenaltyUnderFirstParagraph : FactStatus) :
    art81KnowinglyProvidingConditionsReferralPenalty.expected knowingOfFirstParagraphActivities providingConditionsForThem referralPenaltyUnderFirstParagraph = .established ↔ ((knowingOfFirstParagraphActivities = .established ∧ providingConditionsForThem = .established) ∧ referralPenaltyUnderFirstParagraph = .established) := by
  cases knowingOfFirstParagraphActivities <;> cases providingConditionsForThem <;> cases referralPenaltyUnderFirstParagraph <;> decide

theorem art81_knowingly_providing_conditions_referral_penalty_negated_iff (knowingOfFirstParagraphActivities : FactStatus) (providingConditionsForThem : FactStatus) (referralPenaltyUnderFirstParagraph : FactStatus) :
    art81KnowinglyProvidingConditionsReferralPenalty.expected knowingOfFirstParagraphActivities providingConditionsForThem referralPenaltyUnderFirstParagraph = .negated ↔ ((knowingOfFirstParagraphActivities = .established ∧ providingConditionsForThem = .established) ∧ referralPenaltyUnderFirstParagraph = .negated) := by
  cases knowingOfFirstParagraphActivities <;> cases providingConditionsForThem <;> cases referralPenaltyUnderFirstParagraph <;> decide

theorem art81_knowingly_providing_conditions_referral_penalty_gate_undetermined_witness :
    art81KnowinglyProvidingConditionsReferralPenalty.expected .undetermined .established .established = .undetermined ∧
    art81KnowinglyProvidingConditionsReferralPenalty.expected .established .undetermined .established = .undetermined ∧
    art81KnowinglyProvidingConditionsReferralPenalty.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art81_knowingly_providing_conditions_referral_penalty_provision_article : art81KnowinglyProvidingConditionsReferralPenalty.provision.article = .ordinary 81 := by decide

theorem art81_organizing_minors_aggravated_penalty_states :
    art81OrganizingMinorsAggravatedPenalty.expected .established .established = .established ∧
    art81OrganizingMinorsAggravatedPenalty.expected .established .negated = .negated ∧
    art81OrganizingMinorsAggravatedPenalty.expected .established .undetermined = .undetermined := by decide

theorem art81_organizing_minors_aggravated_penalty_established_iff (organizingMinorsInFirstParagraphActivities : FactStatus) (aggravatedPenaltyWithinStatutoryTier : FactStatus) :
    art81OrganizingMinorsAggravatedPenalty.expected organizingMinorsInFirstParagraphActivities aggravatedPenaltyWithinStatutoryTier = .established ↔ (organizingMinorsInFirstParagraphActivities = .established ∧ aggravatedPenaltyWithinStatutoryTier = .established) := by
  cases organizingMinorsInFirstParagraphActivities <;> cases aggravatedPenaltyWithinStatutoryTier <;> decide

theorem art81_organizing_minors_aggravated_penalty_negated_iff (organizingMinorsInFirstParagraphActivities : FactStatus) (aggravatedPenaltyWithinStatutoryTier : FactStatus) :
    art81OrganizingMinorsAggravatedPenalty.expected organizingMinorsInFirstParagraphActivities aggravatedPenaltyWithinStatutoryTier = .negated ↔ (organizingMinorsInFirstParagraphActivities = .established ∧ aggravatedPenaltyWithinStatutoryTier = .negated) := by
  cases organizingMinorsInFirstParagraphActivities <;> cases aggravatedPenaltyWithinStatutoryTier <;> decide

theorem art81_organizing_minors_aggravated_penalty_gate_undetermined_witness :
    art81OrganizingMinorsAggravatedPenalty.expected .undetermined .established = .undetermined := by decide

theorem art81_organizing_minors_aggravated_penalty_provision_article : art81OrganizingMinorsAggravatedPenalty.provision.article = .ordinary 81 := by decide

theorem art82_gambling_conditions_and_large_stakes_penalty_tiers_states :
    art82GamblingConditionsAndLargeStakesPenaltyTiers.expected .established .established = .established ∧
    art82GamblingConditionsAndLargeStakesPenaltyTiers.expected .established .negated = .negated ∧
    art82GamblingConditionsAndLargeStakesPenaltyTiers.expected .established .undetermined = .undetermined := by decide

theorem art82_gambling_conditions_and_large_stakes_penalty_tiers_established_iff (providingGamblingConditionsForProfitOrGamblingWithLargeStakes : FactStatus) (detentionOrFineOrAggravatedDetentionWithMandatoryFine : FactStatus) :
    art82GamblingConditionsAndLargeStakesPenaltyTiers.expected providingGamblingConditionsForProfitOrGamblingWithLargeStakes detentionOrFineOrAggravatedDetentionWithMandatoryFine = .established ↔ (providingGamblingConditionsForProfitOrGamblingWithLargeStakes = .established ∧ detentionOrFineOrAggravatedDetentionWithMandatoryFine = .established) := by
  cases providingGamblingConditionsForProfitOrGamblingWithLargeStakes <;> cases detentionOrFineOrAggravatedDetentionWithMandatoryFine <;> decide

theorem art82_gambling_conditions_and_large_stakes_penalty_tiers_negated_iff (providingGamblingConditionsForProfitOrGamblingWithLargeStakes : FactStatus) (detentionOrFineOrAggravatedDetentionWithMandatoryFine : FactStatus) :
    art82GamblingConditionsAndLargeStakesPenaltyTiers.expected providingGamblingConditionsForProfitOrGamblingWithLargeStakes detentionOrFineOrAggravatedDetentionWithMandatoryFine = .negated ↔ (providingGamblingConditionsForProfitOrGamblingWithLargeStakes = .established ∧ detentionOrFineOrAggravatedDetentionWithMandatoryFine = .negated) := by
  cases providingGamblingConditionsForProfitOrGamblingWithLargeStakes <;> cases detentionOrFineOrAggravatedDetentionWithMandatoryFine <;> decide

theorem art82_gambling_conditions_and_large_stakes_penalty_tiers_gate_undetermined_witness :
    art82GamblingConditionsAndLargeStakesPenaltyTiers.expected .undetermined .established = .undetermined := by decide

theorem art82_gambling_conditions_and_large_stakes_penalty_tiers_provision_article : art82GamblingConditionsAndLargeStakesPenaltyTiers.provision.article = .ordinary 82 := by decide

theorem art83_small_scale_drug_source_plants_penalty_tiers_states :
    art83SmallScaleDrugSourcePlantsPenaltyTiers.expected .established .established = .established ∧
    art83SmallScaleDrugSourcePlantsPenaltyTiers.expected .established .negated = .negated ∧
    art83SmallScaleDrugSourcePlantsPenaltyTiers.expected .established .undetermined = .undetermined := by decide

theorem art83_small_scale_drug_source_plants_penalty_tiers_established_iff (oneOfThreeListedSmallScaleDrugSourcePlantActs : FactStatus) (detentionWithOptionalFineOrLightTier : FactStatus) :
    art83SmallScaleDrugSourcePlantsPenaltyTiers.expected oneOfThreeListedSmallScaleDrugSourcePlantActs detentionWithOptionalFineOrLightTier = .established ↔ (oneOfThreeListedSmallScaleDrugSourcePlantActs = .established ∧ detentionWithOptionalFineOrLightTier = .established) := by
  cases oneOfThreeListedSmallScaleDrugSourcePlantActs <;> cases detentionWithOptionalFineOrLightTier <;> decide

theorem art83_small_scale_drug_source_plants_penalty_tiers_negated_iff (oneOfThreeListedSmallScaleDrugSourcePlantActs : FactStatus) (detentionWithOptionalFineOrLightTier : FactStatus) :
    art83SmallScaleDrugSourcePlantsPenaltyTiers.expected oneOfThreeListedSmallScaleDrugSourcePlantActs detentionWithOptionalFineOrLightTier = .negated ↔ (oneOfThreeListedSmallScaleDrugSourcePlantActs = .established ∧ detentionWithOptionalFineOrLightTier = .negated) := by
  cases oneOfThreeListedSmallScaleDrugSourcePlantActs <;> cases detentionWithOptionalFineOrLightTier <;> decide

theorem art83_small_scale_drug_source_plants_penalty_tiers_gate_undetermined_witness :
    art83SmallScaleDrugSourcePlantsPenaltyTiers.expected .undetermined .established = .undetermined := by decide

theorem art83_small_scale_drug_source_plants_penalty_tiers_provision_article : art83SmallScaleDrugSourcePlantsPenaltyTiers.provision.article = .ordinary 83 := by decide

theorem art83_voluntary_removal_before_maturity_exemption_states :
    art83VoluntaryRemovalBeforeMaturityExemption.expected .established .established .established = .established ∧
    art83VoluntaryRemovalBeforeMaturityExemption.expected .established .established .negated = .negated ∧
    art83VoluntaryRemovalBeforeMaturityExemption.expected .established .established .undetermined = .undetermined := by decide

theorem art83_voluntary_removal_before_maturity_exemption_established_iff (firstItemPlantingOfDrugSourcePlants : FactStatus) (voluntaryRemovalBeforeMaturity : FactStatus) (exemptionFromPunishment : FactStatus) :
    art83VoluntaryRemovalBeforeMaturityExemption.expected firstItemPlantingOfDrugSourcePlants voluntaryRemovalBeforeMaturity exemptionFromPunishment = .established ↔ ((firstItemPlantingOfDrugSourcePlants = .established ∧ voluntaryRemovalBeforeMaturity = .established) ∧ exemptionFromPunishment = .established) := by
  cases firstItemPlantingOfDrugSourcePlants <;> cases voluntaryRemovalBeforeMaturity <;> cases exemptionFromPunishment <;> decide

theorem art83_voluntary_removal_before_maturity_exemption_negated_iff (firstItemPlantingOfDrugSourcePlants : FactStatus) (voluntaryRemovalBeforeMaturity : FactStatus) (exemptionFromPunishment : FactStatus) :
    art83VoluntaryRemovalBeforeMaturityExemption.expected firstItemPlantingOfDrugSourcePlants voluntaryRemovalBeforeMaturity exemptionFromPunishment = .negated ↔ ((firstItemPlantingOfDrugSourcePlants = .established ∧ voluntaryRemovalBeforeMaturity = .established) ∧ exemptionFromPunishment = .negated) := by
  cases firstItemPlantingOfDrugSourcePlants <;> cases voluntaryRemovalBeforeMaturity <;> cases exemptionFromPunishment <;> decide

theorem art83_voluntary_removal_before_maturity_exemption_gate_undetermined_witness :
    art83VoluntaryRemovalBeforeMaturityExemption.expected .undetermined .established .established = .undetermined ∧
    art83VoluntaryRemovalBeforeMaturityExemption.expected .established .undetermined .established = .undetermined ∧
    art83VoluntaryRemovalBeforeMaturityExemption.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art83_voluntary_removal_before_maturity_exemption_provision_article : art83VoluntaryRemovalBeforeMaturityExemption.provision.article = .ordinary 83 := by decide

theorem art84_small_scale_drug_possession_and_use_penalty_tiers_states :
    art84SmallScaleDrugPossessionAndUsePenaltyTiers.expected .established .established = .established ∧
    art84SmallScaleDrugPossessionAndUsePenaltyTiers.expected .established .negated = .negated ∧
    art84SmallScaleDrugPossessionAndUsePenaltyTiers.expected .established .undetermined = .undetermined := by decide

theorem art84_small_scale_drug_possession_and_use_penalty_tiers_established_iff (oneOfFourListedSmallScaleDrugActs : FactStatus) (detentionWithOptionalFineOrLightTier : FactStatus) :
    art84SmallScaleDrugPossessionAndUsePenaltyTiers.expected oneOfFourListedSmallScaleDrugActs detentionWithOptionalFineOrLightTier = .established ↔ (oneOfFourListedSmallScaleDrugActs = .established ∧ detentionWithOptionalFineOrLightTier = .established) := by
  cases oneOfFourListedSmallScaleDrugActs <;> cases detentionWithOptionalFineOrLightTier <;> decide

theorem art84_small_scale_drug_possession_and_use_penalty_tiers_negated_iff (oneOfFourListedSmallScaleDrugActs : FactStatus) (detentionWithOptionalFineOrLightTier : FactStatus) :
    art84SmallScaleDrugPossessionAndUsePenaltyTiers.expected oneOfFourListedSmallScaleDrugActs detentionWithOptionalFineOrLightTier = .negated ↔ (oneOfFourListedSmallScaleDrugActs = .established ∧ detentionWithOptionalFineOrLightTier = .negated) := by
  cases oneOfFourListedSmallScaleDrugActs <;> cases detentionWithOptionalFineOrLightTier <;> decide

theorem art84_small_scale_drug_possession_and_use_penalty_tiers_gate_undetermined_witness :
    art84SmallScaleDrugPossessionAndUsePenaltyTiers.expected .undetermined .established = .undetermined := by decide

theorem art84_small_scale_drug_possession_and_use_penalty_tiers_provision_article : art84SmallScaleDrugPossessionAndUsePenaltyTiers.provision.article = .ordinary 84 := by decide

theorem art84_organizing_group_drug_use_aggravated_penalty_states :
    art84OrganizingGroupDrugUseAggravatedPenalty.expected .established .established = .established ∧
    art84OrganizingGroupDrugUseAggravatedPenalty.expected .established .negated = .negated ∧
    art84OrganizingGroupDrugUseAggravatedPenalty.expected .established .undetermined = .undetermined := by decide

theorem art84_organizing_group_drug_use_aggravated_penalty_established_iff (gatheringOrOrganizingDrugUseAsPrincipalOrOrganizer : FactStatus) (aggravatedPenaltyWithinStatutoryTier : FactStatus) :
    art84OrganizingGroupDrugUseAggravatedPenalty.expected gatheringOrOrganizingDrugUseAsPrincipalOrOrganizer aggravatedPenaltyWithinStatutoryTier = .established ↔ (gatheringOrOrganizingDrugUseAsPrincipalOrOrganizer = .established ∧ aggravatedPenaltyWithinStatutoryTier = .established) := by
  cases gatheringOrOrganizingDrugUseAsPrincipalOrOrganizer <;> cases aggravatedPenaltyWithinStatutoryTier <;> decide

theorem art84_organizing_group_drug_use_aggravated_penalty_negated_iff (gatheringOrOrganizingDrugUseAsPrincipalOrOrganizer : FactStatus) (aggravatedPenaltyWithinStatutoryTier : FactStatus) :
    art84OrganizingGroupDrugUseAggravatedPenalty.expected gatheringOrOrganizingDrugUseAsPrincipalOrOrganizer aggravatedPenaltyWithinStatutoryTier = .negated ↔ (gatheringOrOrganizingDrugUseAsPrincipalOrOrganizer = .established ∧ aggravatedPenaltyWithinStatutoryTier = .negated) := by
  cases gatheringOrOrganizingDrugUseAsPrincipalOrOrganizer <;> cases aggravatedPenaltyWithinStatutoryTier <;> decide

theorem art84_organizing_group_drug_use_aggravated_penalty_gate_undetermined_witness :
    art84OrganizingGroupDrugUseAggravatedPenalty.expected .undetermined .established = .undetermined := by decide

theorem art84_organizing_group_drug_use_aggravated_penalty_provision_article : art84OrganizingGroupDrugUseAggravatedPenalty.provision.article = .ordinary 84 := by decide

theorem art84_discretionary_venue_ban_and_violation_penalty_states :
    art84DiscretionaryVenueBanAndViolationPenalty.expected .established .established .established = .established ∧
    art84DiscretionaryVenueBanAndViolationPenalty.expected .established .established .negated = .negated ∧
    art84DiscretionaryVenueBanAndViolationPenalty.expected .established .established .undetermined = .undetermined := by decide

theorem art84_discretionary_venue_ban_and_violation_penalty_established_iff (drugUseByThePerson : FactStatus) (violationOfDiscretionaryVenueAndContactBan : FactStatus) (detentionOrFineForViolation : FactStatus) :
    art84DiscretionaryVenueBanAndViolationPenalty.expected drugUseByThePerson violationOfDiscretionaryVenueAndContactBan detentionOrFineForViolation = .established ↔ ((drugUseByThePerson = .established ∧ violationOfDiscretionaryVenueAndContactBan = .established) ∧ detentionOrFineForViolation = .established) := by
  cases drugUseByThePerson <;> cases violationOfDiscretionaryVenueAndContactBan <;> cases detentionOrFineForViolation <;> decide

theorem art84_discretionary_venue_ban_and_violation_penalty_negated_iff (drugUseByThePerson : FactStatus) (violationOfDiscretionaryVenueAndContactBan : FactStatus) (detentionOrFineForViolation : FactStatus) :
    art84DiscretionaryVenueBanAndViolationPenalty.expected drugUseByThePerson violationOfDiscretionaryVenueAndContactBan detentionOrFineForViolation = .negated ↔ ((drugUseByThePerson = .established ∧ violationOfDiscretionaryVenueAndContactBan = .established) ∧ detentionOrFineForViolation = .negated) := by
  cases drugUseByThePerson <;> cases violationOfDiscretionaryVenueAndContactBan <;> cases detentionOrFineForViolation <;> decide

theorem art84_discretionary_venue_ban_and_violation_penalty_gate_undetermined_witness :
    art84DiscretionaryVenueBanAndViolationPenalty.expected .undetermined .established .established = .undetermined ∧
    art84DiscretionaryVenueBanAndViolationPenalty.expected .established .undetermined .established = .undetermined ∧
    art84DiscretionaryVenueBanAndViolationPenalty.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art84_discretionary_venue_ban_and_violation_penalty_provision_article : art84DiscretionaryVenueBanAndViolationPenalty.provision.article = .ordinary 84 := by decide

theorem art85_inducing_or_forcing_drug_use_penalty_states :
    art85InducingOrForcingDrugUsePenalty.expected .established .established = .established ∧
    art85InducingOrForcingDrugUsePenalty.expected .established .negated = .negated ∧
    art85InducingOrForcingDrugUsePenalty.expected .established .undetermined = .undetermined := by decide

theorem art85_inducing_or_forcing_drug_use_penalty_established_iff (inducingInstigatingDeceivingOrForcingDrugUse : FactStatus) (detentionWithMandatoryFine : FactStatus) :
    art85InducingOrForcingDrugUsePenalty.expected inducingInstigatingDeceivingOrForcingDrugUse detentionWithMandatoryFine = .established ↔ (inducingInstigatingDeceivingOrForcingDrugUse = .established ∧ detentionWithMandatoryFine = .established) := by
  cases inducingInstigatingDeceivingOrForcingDrugUse <;> cases detentionWithMandatoryFine <;> decide

theorem art85_inducing_or_forcing_drug_use_penalty_negated_iff (inducingInstigatingDeceivingOrForcingDrugUse : FactStatus) (detentionWithMandatoryFine : FactStatus) :
    art85InducingOrForcingDrugUsePenalty.expected inducingInstigatingDeceivingOrForcingDrugUse detentionWithMandatoryFine = .negated ↔ (inducingInstigatingDeceivingOrForcingDrugUse = .established ∧ detentionWithMandatoryFine = .negated) := by
  cases inducingInstigatingDeceivingOrForcingDrugUse <;> cases detentionWithMandatoryFine <;> decide

theorem art85_inducing_or_forcing_drug_use_penalty_gate_undetermined_witness :
    art85InducingOrForcingDrugUsePenalty.expected .undetermined .established = .undetermined := by decide

theorem art85_inducing_or_forcing_drug_use_penalty_provision_article : art85InducingOrForcingDrugUsePenalty.provision.article = .ordinary 85 := by decide

theorem art85_harboring_drug_use_or_brokering_deals_penalty_tiers_states :
    art85HarboringDrugUseOrBrokeringDealsPenaltyTiers.expected .established .established = .established ∧
    art85HarboringDrugUseOrBrokeringDealsPenaltyTiers.expected .established .negated = .negated ∧
    art85HarboringDrugUseOrBrokeringDealsPenaltyTiers.expected .established .undetermined = .undetermined := by decide

theorem art85_harboring_drug_use_or_brokering_deals_penalty_tiers_established_iff (harboringDrugUseOrIntroducingDrugPurchaseAndSale : FactStatus) (detentionWithOptionalFineOrLightTier : FactStatus) :
    art85HarboringDrugUseOrBrokeringDealsPenaltyTiers.expected harboringDrugUseOrIntroducingDrugPurchaseAndSale detentionWithOptionalFineOrLightTier = .established ↔ (harboringDrugUseOrIntroducingDrugPurchaseAndSale = .established ∧ detentionWithOptionalFineOrLightTier = .established) := by
  cases harboringDrugUseOrIntroducingDrugPurchaseAndSale <;> cases detentionWithOptionalFineOrLightTier <;> decide

theorem art85_harboring_drug_use_or_brokering_deals_penalty_tiers_negated_iff (harboringDrugUseOrIntroducingDrugPurchaseAndSale : FactStatus) (detentionWithOptionalFineOrLightTier : FactStatus) :
    art85HarboringDrugUseOrBrokeringDealsPenaltyTiers.expected harboringDrugUseOrIntroducingDrugPurchaseAndSale detentionWithOptionalFineOrLightTier = .negated ↔ (harboringDrugUseOrIntroducingDrugPurchaseAndSale = .established ∧ detentionWithOptionalFineOrLightTier = .negated) := by
  cases harboringDrugUseOrIntroducingDrugPurchaseAndSale <;> cases detentionWithOptionalFineOrLightTier <;> decide

theorem art85_harboring_drug_use_or_brokering_deals_penalty_tiers_gate_undetermined_witness :
    art85HarboringDrugUseOrBrokeringDealsPenaltyTiers.expected .undetermined .established = .undetermined := by decide

theorem art85_harboring_drug_use_or_brokering_deals_penalty_tiers_provision_article : art85HarboringDrugUseOrBrokeringDealsPenaltyTiers.provision.article = .ordinary 85 := by decide

theorem art86_illegal_precursor_chemicals_penalty_tiers_states :
    art86IllegalPrecursorChemicalsPenaltyTiers.expected .established .established .established = .established ∧
    art86IllegalPrecursorChemicalsPenaltyTiers.expected .established .established .negated = .negated ∧
    art86IllegalPrecursorChemicalsPenaltyTiers.expected .established .established .undetermined = .undetermined := by decide

theorem art86_illegal_precursor_chemicals_penalty_tiers_established_iff (violationOfStateRules : FactStatus) (illegalProductionTradePurchaseOrTransportOfPrecursors : FactStatus) (detentionTenToFifteenOrLightTier : FactStatus) :
    art86IllegalPrecursorChemicalsPenaltyTiers.expected violationOfStateRules illegalProductionTradePurchaseOrTransportOfPrecursors detentionTenToFifteenOrLightTier = .established ↔ ((violationOfStateRules = .established ∧ illegalProductionTradePurchaseOrTransportOfPrecursors = .established) ∧ detentionTenToFifteenOrLightTier = .established) := by
  cases violationOfStateRules <;> cases illegalProductionTradePurchaseOrTransportOfPrecursors <;> cases detentionTenToFifteenOrLightTier <;> decide

theorem art86_illegal_precursor_chemicals_penalty_tiers_negated_iff (violationOfStateRules : FactStatus) (illegalProductionTradePurchaseOrTransportOfPrecursors : FactStatus) (detentionTenToFifteenOrLightTier : FactStatus) :
    art86IllegalPrecursorChemicalsPenaltyTiers.expected violationOfStateRules illegalProductionTradePurchaseOrTransportOfPrecursors detentionTenToFifteenOrLightTier = .negated ↔ ((violationOfStateRules = .established ∧ illegalProductionTradePurchaseOrTransportOfPrecursors = .established) ∧ detentionTenToFifteenOrLightTier = .negated) := by
  cases violationOfStateRules <;> cases illegalProductionTradePurchaseOrTransportOfPrecursors <;> cases detentionTenToFifteenOrLightTier <;> decide

theorem art86_illegal_precursor_chemicals_penalty_tiers_gate_undetermined_witness :
    art86IllegalPrecursorChemicalsPenaltyTiers.expected .established .undetermined .established = .undetermined ∧
    art86IllegalPrecursorChemicalsPenaltyTiers.expected .undetermined .established .established = .undetermined ∧
    art86IllegalPrecursorChemicalsPenaltyTiers.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art86_illegal_precursor_chemicals_penalty_tiers_provision_article : art86IllegalPrecursorChemicalsPenaltyTiers.provision.article = .ordinary 86 := by decide

theorem art87_tipping_off_during_police_inspections_penalty_tiers_states :
    art87TippingOffDuringPoliceInspectionsPenaltyTiers.expected .established .established = .established ∧
    art87TippingOffDuringPoliceInspectionsPenaltyTiers.expected .established .negated = .negated ∧
    art87TippingOffDuringPoliceInspectionsPenaltyTiers.expected .established .undetermined = .undetermined := by decide

theorem art87_tipping_off_during_police_inspections_penalty_tiers_established_iff (tippingOffOrProvidingConditionsDuringPoliceInspections : FactStatus) (detentionOrLightDetentionFineTier : FactStatus) :
    art87TippingOffDuringPoliceInspectionsPenaltyTiers.expected tippingOffOrProvidingConditionsDuringPoliceInspections detentionOrLightDetentionFineTier = .established ↔ (tippingOffOrProvidingConditionsDuringPoliceInspections = .established ∧ detentionOrLightDetentionFineTier = .established) := by
  cases tippingOffOrProvidingConditionsDuringPoliceInspections <;> cases detentionOrLightDetentionFineTier <;> decide

theorem art87_tipping_off_during_police_inspections_penalty_tiers_negated_iff (tippingOffOrProvidingConditionsDuringPoliceInspections : FactStatus) (detentionOrLightDetentionFineTier : FactStatus) :
    art87TippingOffDuringPoliceInspectionsPenaltyTiers.expected tippingOffOrProvidingConditionsDuringPoliceInspections detentionOrLightDetentionFineTier = .negated ↔ (tippingOffOrProvidingConditionsDuringPoliceInspections = .established ∧ detentionOrLightDetentionFineTier = .negated) := by
  cases tippingOffOrProvidingConditionsDuringPoliceInspections <;> cases detentionOrLightDetentionFineTier <;> decide

theorem art87_tipping_off_during_police_inspections_penalty_tiers_gate_undetermined_witness :
    art87TippingOffDuringPoliceInspectionsPenaltyTiers.expected .undetermined .established = .undetermined := by decide

theorem art87_tipping_off_during_police_inspections_penalty_tiers_provision_article : art87TippingOffDuringPoliceInspectionsPenaltyTiers.provision.article = .ordinary 87 := by decide

theorem art88_social_life_noise_after_failed_mediation_penalty_tiers_states :
    art88SocialLifeNoiseAfterFailedMediationPenaltyTiers.expected .established .established .established .established = .established ∧
    art88SocialLifeNoiseAfterFailedMediationPenaltyTiers.expected .established .established .established .negated = .negated ∧
    art88SocialLifeNoiseAfterFailedMediationPenaltyTiers.expected .established .established .established .undetermined = .undetermined := by decide

theorem art88_social_life_noise_after_failed_mediation_penalty_tiers_established_iff (violationOfSocialLifeNoiseLaws : FactStatus) (failedLawfulDissuasionMediationAndHandling : FactStatus) (continuedInterferenceWithNormalLifeWorkAndStudy : FactStatus) (detentionOrFineOrAggravatedDetentionWithOptionalFine : FactStatus) :
    art88SocialLifeNoiseAfterFailedMediationPenaltyTiers.expected violationOfSocialLifeNoiseLaws failedLawfulDissuasionMediationAndHandling continuedInterferenceWithNormalLifeWorkAndStudy detentionOrFineOrAggravatedDetentionWithOptionalFine = .established ↔ (((violationOfSocialLifeNoiseLaws = .established ∧ failedLawfulDissuasionMediationAndHandling = .established) ∧ continuedInterferenceWithNormalLifeWorkAndStudy = .established) ∧ detentionOrFineOrAggravatedDetentionWithOptionalFine = .established) := by
  cases violationOfSocialLifeNoiseLaws <;> cases failedLawfulDissuasionMediationAndHandling <;> cases continuedInterferenceWithNormalLifeWorkAndStudy <;> cases detentionOrFineOrAggravatedDetentionWithOptionalFine <;> decide

theorem art88_social_life_noise_after_failed_mediation_penalty_tiers_gate_undetermined_witness :
    art88SocialLifeNoiseAfterFailedMediationPenaltyTiers.expected .established .established .undetermined .established = .undetermined ∧
    art88SocialLifeNoiseAfterFailedMediationPenaltyTiers.expected .established .undetermined .established .established = .undetermined ∧
    art88SocialLifeNoiseAfterFailedMediationPenaltyTiers.expected .undetermined .established .established .established = .undetermined ∧
    art88SocialLifeNoiseAfterFailedMediationPenaltyTiers.expected .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art88_social_life_noise_after_failed_mediation_penalty_tiers_provision_article : art88SocialLifeNoiseAfterFailedMediationPenaltyTiers.provision.article = .ordinary 88 := by decide

theorem art89_animal_nuisance_and_warning_non_correction_penalty_tiers_states :
    art89AnimalNuisanceAndWarningNonCorrectionPenaltyTiers.expected .established .established = .established ∧
    art89AnimalNuisanceAndWarningNonCorrectionPenaltyTiers.expected .established .negated = .negated ∧
    art89AnimalNuisanceAndWarningNonCorrectionPenaltyTiers.expected .established .undetermined = .undetermined := by decide

theorem art89_animal_nuisance_and_warning_non_correction_penalty_tiers_established_iff (animalNuisanceOrWarningNonCorrectionOrAllowingIntimidation : FactStatus) (warningOrFineUpToOneThousandYuan : FactStatus) :
    art89AnimalNuisanceAndWarningNonCorrectionPenaltyTiers.expected animalNuisanceOrWarningNonCorrectionOrAllowingIntimidation warningOrFineUpToOneThousandYuan = .established ↔ (animalNuisanceOrWarningNonCorrectionOrAllowingIntimidation = .established ∧ warningOrFineUpToOneThousandYuan = .established) := by
  cases animalNuisanceOrWarningNonCorrectionOrAllowingIntimidation <;> cases warningOrFineUpToOneThousandYuan <;> decide

theorem art89_animal_nuisance_and_warning_non_correction_penalty_tiers_negated_iff (animalNuisanceOrWarningNonCorrectionOrAllowingIntimidation : FactStatus) (warningOrFineUpToOneThousandYuan : FactStatus) :
    art89AnimalNuisanceAndWarningNonCorrectionPenaltyTiers.expected animalNuisanceOrWarningNonCorrectionOrAllowingIntimidation warningOrFineUpToOneThousandYuan = .negated ↔ (animalNuisanceOrWarningNonCorrectionOrAllowingIntimidation = .established ∧ warningOrFineUpToOneThousandYuan = .negated) := by
  cases animalNuisanceOrWarningNonCorrectionOrAllowingIntimidation <;> cases warningOrFineUpToOneThousandYuan <;> decide

theorem art89_animal_nuisance_and_warning_non_correction_penalty_tiers_gate_undetermined_witness :
    art89AnimalNuisanceAndWarningNonCorrectionPenaltyTiers.expected .undetermined .established = .undetermined := by decide

theorem art89_animal_nuisance_and_warning_non_correction_penalty_tiers_provision_article : art89AnimalNuisanceAndWarningNonCorrectionPenaltyTiers.provision.article = .ordinary 89 := by decide

theorem art89_dangerous_animals_sale_and_keeping_penalty_tiers_states :
    art89DangerousAnimalsSaleAndKeepingPenaltyTiers.expected .established .established .established = .established ∧
    art89DangerousAnimalsSaleAndKeepingPenaltyTiers.expected .established .established .negated = .negated ∧
    art89DangerousAnimalsSaleAndKeepingPenaltyTiers.expected .established .established .undetermined = .undetermined := by decide

theorem art89_dangerous_animals_sale_and_keeping_penalty_tiers_established_iff (violationOfLawsRegulationsOrRulesOnDangerousAnimals : FactStatus) (warningNonCorrectionOrAnimalCausingInjuryOrAggravatedTier : FactStatus) (warningOrDetentionFineOrAggravatedDetention : FactStatus) :
    art89DangerousAnimalsSaleAndKeepingPenaltyTiers.expected violationOfLawsRegulationsOrRulesOnDangerousAnimals warningNonCorrectionOrAnimalCausingInjuryOrAggravatedTier warningOrDetentionFineOrAggravatedDetention = .established ↔ ((violationOfLawsRegulationsOrRulesOnDangerousAnimals = .established ∧ warningNonCorrectionOrAnimalCausingInjuryOrAggravatedTier = .established) ∧ warningOrDetentionFineOrAggravatedDetention = .established) := by
  cases violationOfLawsRegulationsOrRulesOnDangerousAnimals <;> cases warningNonCorrectionOrAnimalCausingInjuryOrAggravatedTier <;> cases warningOrDetentionFineOrAggravatedDetention <;> decide

theorem art89_dangerous_animals_sale_and_keeping_penalty_tiers_negated_iff (violationOfLawsRegulationsOrRulesOnDangerousAnimals : FactStatus) (warningNonCorrectionOrAnimalCausingInjuryOrAggravatedTier : FactStatus) (warningOrDetentionFineOrAggravatedDetention : FactStatus) :
    art89DangerousAnimalsSaleAndKeepingPenaltyTiers.expected violationOfLawsRegulationsOrRulesOnDangerousAnimals warningNonCorrectionOrAnimalCausingInjuryOrAggravatedTier warningOrDetentionFineOrAggravatedDetention = .negated ↔ ((violationOfLawsRegulationsOrRulesOnDangerousAnimals = .established ∧ warningNonCorrectionOrAnimalCausingInjuryOrAggravatedTier = .established) ∧ warningOrDetentionFineOrAggravatedDetention = .negated) := by
  cases violationOfLawsRegulationsOrRulesOnDangerousAnimals <;> cases warningNonCorrectionOrAnimalCausingInjuryOrAggravatedTier <;> cases warningOrDetentionFineOrAggravatedDetention <;> decide

theorem art89_dangerous_animals_sale_and_keeping_penalty_tiers_gate_undetermined_witness :
    art89DangerousAnimalsSaleAndKeepingPenaltyTiers.expected .undetermined .established .established = .undetermined ∧
    art89DangerousAnimalsSaleAndKeepingPenaltyTiers.expected .established .undetermined .established = .undetermined ∧
    art89DangerousAnimalsSaleAndKeepingPenaltyTiers.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art89_dangerous_animals_sale_and_keeping_penalty_tiers_provision_article : art89DangerousAnimalsSaleAndKeepingPenaltyTiers.provision.article = .ordinary 89 := by decide

theorem art89_failure_to_restrain_animal_causing_injury_penalty_tiers_states :
    art89FailureToRestrainAnimalCausingInjuryPenaltyTiers.expected .established .established .established = .established ∧
    art89FailureToRestrainAnimalCausingInjuryPenaltyTiers.expected .established .established .negated = .negated ∧
    art89FailureToRestrainAnimalCausingInjuryPenaltyTiers.expected .established .established .undetermined = .undetermined := by decide

theorem art89_failure_to_restrain_animal_causing_injury_penalty_tiers_established_iff (failureToTakeSafetyMeasuresForAnimal : FactStatus) (animalCausingInjuryToOthers : FactStatus) (fineOrAggravatedDetention : FactStatus) :
    art89FailureToRestrainAnimalCausingInjuryPenaltyTiers.expected failureToTakeSafetyMeasuresForAnimal animalCausingInjuryToOthers fineOrAggravatedDetention = .established ↔ ((failureToTakeSafetyMeasuresForAnimal = .established ∧ animalCausingInjuryToOthers = .established) ∧ fineOrAggravatedDetention = .established) := by
  cases failureToTakeSafetyMeasuresForAnimal <;> cases animalCausingInjuryToOthers <;> cases fineOrAggravatedDetention <;> decide

theorem art89_failure_to_restrain_animal_causing_injury_penalty_tiers_negated_iff (failureToTakeSafetyMeasuresForAnimal : FactStatus) (animalCausingInjuryToOthers : FactStatus) (fineOrAggravatedDetention : FactStatus) :
    art89FailureToRestrainAnimalCausingInjuryPenaltyTiers.expected failureToTakeSafetyMeasuresForAnimal animalCausingInjuryToOthers fineOrAggravatedDetention = .negated ↔ ((failureToTakeSafetyMeasuresForAnimal = .established ∧ animalCausingInjuryToOthers = .established) ∧ fineOrAggravatedDetention = .negated) := by
  cases failureToTakeSafetyMeasuresForAnimal <;> cases animalCausingInjuryToOthers <;> cases fineOrAggravatedDetention <;> decide

theorem art89_failure_to_restrain_animal_causing_injury_penalty_tiers_gate_undetermined_witness :
    art89FailureToRestrainAnimalCausingInjuryPenaltyTiers.expected .established .undetermined .established = .undetermined ∧
    art89FailureToRestrainAnimalCausingInjuryPenaltyTiers.expected .undetermined .established .established = .undetermined ∧
    art89FailureToRestrainAnimalCausingInjuryPenaltyTiers.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art89_failure_to_restrain_animal_causing_injury_penalty_tiers_provision_article : art89FailureToRestrainAnimalCausingInjuryPenaltyTiers.provision.article = .ordinary 89 := by decide

theorem art89_instigating_animal_injury_referral_penalty_states :
    art89InstigatingAnimalInjuryReferralPenalty.expected .established .established = .established ∧
    art89InstigatingAnimalInjuryReferralPenalty.expected .established .negated = .negated ∧
    art89InstigatingAnimalInjuryReferralPenalty.expected .established .undetermined = .undetermined := by decide

theorem art89_instigating_animal_injury_referral_penalty_established_iff (instigatingAnimalToInjureOthers : FactStatus) (referralToArticle51Punishment : FactStatus) :
    art89InstigatingAnimalInjuryReferralPenalty.expected instigatingAnimalToInjureOthers referralToArticle51Punishment = .established ↔ (instigatingAnimalToInjureOthers = .established ∧ referralToArticle51Punishment = .established) := by
  cases instigatingAnimalToInjureOthers <;> cases referralToArticle51Punishment <;> decide

theorem art89_instigating_animal_injury_referral_penalty_negated_iff (instigatingAnimalToInjureOthers : FactStatus) (referralToArticle51Punishment : FactStatus) :
    art89InstigatingAnimalInjuryReferralPenalty.expected instigatingAnimalToInjureOthers referralToArticle51Punishment = .negated ↔ (instigatingAnimalToInjureOthers = .established ∧ referralToArticle51Punishment = .negated) := by
  cases instigatingAnimalToInjureOthers <;> cases referralToArticle51Punishment <;> decide

theorem art89_instigating_animal_injury_referral_penalty_gate_undetermined_witness :
    art89InstigatingAnimalInjuryReferralPenalty.expected .undetermined .established = .undetermined := by decide

theorem art89_instigating_animal_injury_referral_penalty_provision_article : art89InstigatingAnimalInjuryReferralPenalty.provision.article = .ordinary 89 := by decide

end CnLaw.Semantics.Administrative.PublicSecurityPenalty.ObstructionOfSocialAdministrationPenalties
