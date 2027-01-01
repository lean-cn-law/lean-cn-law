import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Administrative.CrossReferenceRenumber.RenumberedCitations

/-!
# 《中华人民共和国治安管理处罚法》第28—46条：扰乱公共秩序与妨害公共安全的处罚档次

本文件核对 2005年8月28日第十届全国人民代表大会常务委员会第十七次会议通过、2012年10月26日修正、
2025年6月27日第十四届全国人民代表大会常务委员会第十六次会议修订（中华人民共和国主席令第四十九号公布）、
自2026年1月1日起施行的《中华人民共和国治安管理处罚法》（cn_04_046）第28条至第46条，共6章144条。
版别身份取自既有集中版别家族 CnLaw.Semantics.CrossReferenceRenumber.securityFamily 的
v2025 版本（登记参考键为施行日 2026-01-01）；本模块按集中家族门禁要求用 .fromFamily 绑定，
不写字面版别身份；source.json edition 2025-06-27、effective 2026-01-01、
kind consolidated_edition、mirror_commit 8cfb75cf，与 reports/national_300_skeleton_index.json
的 pinned_mirror_commit 一致。**旧版（2012年修正）为119条，2025年修订后为144条，条号体系整体重排，
本专题一律以2026年1月1日施行的现行版条号为准，旧版条号陷阱已排除**；#2637 已就重排后的
条号错位援引作专题核验，本专题不改动其结论，只在自身条文范围内使用现行条号。

逐字基准三方核对：官方现行全文（中国人大网 npc.gov.cn 2025-06-27 公布全文，含通过/修正/修订沿革、
主席令第四十九号与目录六章）、仓库固定镜像 CnLawNational.N.Administrative.S046
（233 款规范节点／297 条霍菲尔德规范，i_44—i_68 对应 s_28—s_46，25 条逐字引文）
与 corpus/national/cn_04_046/articles 逐条语料；25 条镜像引文全部为逐条语料归一化子串，
每条 source.quotation 均为镜像真实逐字引文，不虚构镜像不存在的字句。第28条第1款引导句、
第29/30/31/32/33/35/39/41/43条引导句与第40条第3款等处的分项列举或「其他」兜底项，
在镜像中仅以 conditions 摘要或引导句记录，其余字句只在范围说明、externalFacts、
中英映射与 PR 正文披露，不写入镜像外引文。

本区间均为法定罚则档次规范，无纯宣示性、倡导性与鼓励性条款需要排除；25 条镜像真实逐字引文
逐引文一一对应建立实质语义模型。

反隐藏冲突铁律：范围外返回未定、不编码为禁止；「可以」裁量授权（可以并处、可以同时责令）
与「处」「责令」羁束义务分列、授权不编码为羁束义务；违反国家规定、造成危害、不听劝阻、
未经批准、经公安机关责令改正而拒不改正等作明确必要条或合取失败关闭门控，必要条未获确证时
返回未定、不越级；法定但书、转致、条文指代与择一授权作独立门控、独立分量或由外部核定，
不否定一般规则；开放列举、兜底与开放概念由外部事实核定，不臆断穷尽、不建有限枚举；
同条多款按主体、场所、对象或行为类型分列、不互推；术语相对性按法按条按款限定作用域；
多分量输出逐分量锁死且互不推导。
三值语义复用 CnLaw.Kernel.Organization 的 FactStatus 强克莱尼（合取 negated 主导、析取 established 主导）。
期限（六个月至一年以内、五日以上十日以下、十日以上十五日以下、一年以内等）、
金额（五百元、一千元、二千元、三千元、五千元）、情节较轻／较重／严重分档与倍数比例措辞
由外部核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核，不硬编码天数、月数、年数、
金额整数分或周期，不以裸 Nat 表达日期。

架构：全部实质定义均标记语义模型属性并直接绑定 LegalModel 与 LawSource.SourceText，
source 用集中版别家族 .fromFamily 绑定 v2025 版别与普通条号（不写字面版别身份）；
本模块不导入国家语料层、规范核验层或生成层模块；
不含任何未证成的占位声明、公理声明与模块顶层递归上限放宽。
按 article_dedup_index.py --lookup 落入唯一权威目录 CnLaw/Semantics/Administrative/PublicSecurityPenalty；
同法既有登记仅第27、47—60、90—95、102—107、111—116、123—130 条，在审同法专题覆盖第1—26 条，
本区间零覆盖；同题 CLOSED 未合并 PR（第28至35条、第36至46条两件）不构成在审或已合并冲突，
按现行规范重做并合批；全量 3282 个 PR 标题与 101 个 OPEN PR 正文逐候选核查无隐性条款主张；
三层查重零冲突，未认领。
-/

namespace CnLaw.Semantics.Administrative.PublicSecurityPenalty.PublicOrderAndPublicSafetyPenalties
open CnLaw CnLaw.Organization

-- anti-false-negative-ok: 本专题逐条罚则的拘留日数、罚款金额与六个月至一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 有下列行为之一，扰乱体育、文化等大型群众性活动秩序的，处警告或者五百元以下罚款；情节严重的，处五日以上十日以下拘留，可以并处一千元以下罚款 -/
@[legal_model] def art28LargeEventOrderDisruptionPenaltyTiers : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 28) "1"
       "有下列行为之一，扰乱体育、文化等大型群众性活动秩序的，处警告或者五百元以下罚款；情节严重的，处五日以上十日以下拘留，可以并处一千元以下罚款："
     methods := [.literal, .systematic]
     conclusion := "有下列行为之一，扰乱体育、文化等大型群众性活动秩序的，处警告或者五百元以下罚款；情节严重的，处五日以上十日以下拘留，可以并处一千元以下罚款"
     scopeNote := "第28条第1款以六项扰乱体育、文化等大型群众性活动秩序行为之一作门控，六项为开放列举由外部核定、不臆断穷尽；触发警告或者五百元以下罚款、情节严重的处五日以上十日以下拘留可以并处一千元以下罚款，两档处罚分档由外部核定，可以并处罚款为裁量授权不编码为羁束义务。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否有条文所列扰乱大型群众性活动秩序行为之一", "是否按基本档次或者情节严重档次处罚", "是否并处一千元以下罚款"] },
   fun oneOfListedLargeEventDisruptionActs warningOrFineUpTo500OrAggravatedDetentionWithOptionalFine => if oneOfListedLargeEventDisruptionActs = .established then warningOrFineUpTo500OrAggravatedDetentionWithOptionalFine else .undetermined⟩

-- anti-false-negative-ok: 本专题逐条罚则的拘留日数、罚款金额与六个月至一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 因扰乱体育比赛、文艺演出活动秩序被处以拘留处罚的，可以同时责令其六个月至一年以内不得进入体育场馆、演出场馆观看同类比赛、演出；违反规定进入体育场馆、演出场馆的，强行带离现场，可以处五日以下拘留或者一千元以下罚款 -/
@[legal_model] def art28StadiumEntryBanAndViolationPenalty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 28) "2"
       "因扰乱体育比赛、文艺演出活动秩序被处以拘留处罚的，可以同时责令其六个月至一年以内不得进入体育场馆、演出场馆观看同类比赛、演出；违反规定进入体育场馆、演出场馆的，强行带离现场，可以处五日以下拘留或者一千元以下罚款。"
     methods := [.literal, .systematic]
     conclusion := "因扰乱体育比赛、文艺演出活动秩序被处以拘留处罚的，可以同时责令其六个月至一年以内不得进入体育场馆、演出场馆观看同类比赛、演出；违反规定进入体育场馆、演出场馆的，强行带离现场，可以处五日以下拘留或者一千元以下罚款"
     scopeNote := "第28条第2款以因扰乱体育比赛、文艺演出活动秩序被处以拘留处罚作门控，触发可以同时责令六个月至一年以内不得进入体育场馆、演出场馆观看同类比赛、演出，以及违反规定进入时强行带离现场、可以处五日以下拘留或者一千元以下罚款；可以同时责令与可以处拘留罚款均为裁量授权不编码为羁束义务，六个月至一年以内为期限措辞衔接公历期间内核，违反规定进入的后续处置为独立条件由外部核定，不与前段授权互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否因扰乱体育比赛、文艺演出活动秩序被处以拘留处罚", "是否同时责令六个月至一年以内不得进入场馆观看同类比赛演出", "是否违反规定进入并被强行带离现场或者处罚"] },
   fun detentionForDisruptingSportsOrPerformanceOrder entryBanOrRemovalWithOptionalPenalty => if detentionForDisruptingSportsOrPerformanceOrder = .established then entryBanOrRemovalWithOptionalPenalty else .undetermined⟩

-- anti-false-negative-ok: 本专题逐条罚则的拘留日数、罚款金额与六个月至一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 有下列行为之一的，处五日以上十日以下拘留，可以并处一千元以下罚款；情节较轻的，处五日以下拘留或者一千元以下罚款 -/
@[legal_model] def art29FalseInformationPublicOrderPenaltyTiers : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 29) "1"
       "有下列行为之一的，处五日以上十日以下拘留，可以并处一千元以下罚款；情节较轻的，处五日以下拘留或者一千元以下罚款："
     methods := [.literal, .systematic]
     conclusion := "有下列行为之一的，处五日以上十日以下拘留，可以并处一千元以下罚款；情节较轻的，处五日以下拘留或者一千元以下罚款"
     scopeNote := "第29条以故意散布谣言、投放虚假危险物质、扬言实施放火爆炸等犯罪三类扰乱公共秩序行为之一作门控，三类为开放列举由外部核定；触发五日以上十日以下拘留可以并处一千元以下罚款、情节较轻的处五日以下拘留或者一千元以下罚款，情节较轻分档由外部核定，可以并处罚款为裁量授权不编码为羁束义务。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否有条文所列散布谣言、投放虚假危险物质或者扬言实施犯罪扰乱公共秩序行为之一", "是否按基本档次或者情节较轻档次处罚"] },
   fun oneOfListedFalseInformationOrThreatActs detentionWithOptionalFineOrLightTier => if oneOfListedFalseInformationOrThreatActs = .established then detentionWithOptionalFineOrLightTier else .undetermined⟩

-- anti-false-negative-ok: 本专题逐条罚则的拘留日数、罚款金额与六个月至一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 有下列行为之一的，处五日以上十日以下拘留或者一千元以下罚款；情节较重的，处十日以上十五日以下拘留，可以并处二千元以下罚款 -/
@[legal_model] def art30ProvocationAndAffrayPenaltyTiers : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 30) "1"
       "有下列行为之一的，处五日以上十日以下拘留或者一千元以下罚款；情节较重的，处十日以上十五日以下拘留，可以并处二千元以下罚款："
     methods := [.literal, .systematic]
     conclusion := "有下列行为之一的，处五日以上十日以下拘留或者一千元以下罚款；情节较重的，处十日以上十五日以下拘留，可以并处二千元以下罚款"
     scopeNote := "第30条以结伙斗殴或随意殴打他人、追逐拦截他人、强拿硬要或损毁占用财物、其他寻衅滋事行为之一作门控，含其他兜底项的开放列举由外部核定、不臆断穷尽；触发拘留或者罚款与情节较重档次，可以并处二千元以下罚款为裁量授权不编码为羁束义务。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否有条文所列寻衅滋事行为之一", "是否按基本档次或者情节较重档次处罚"] },
   fun oneOfListedProvocationActs detentionOrFineOrAggravatedTierWithOptionalFine => if oneOfListedProvocationActs = .established then detentionOrFineOrAggravatedTierWithOptionalFine else .undetermined⟩

-- anti-false-negative-ok: 本专题逐条罚则的拘留日数、罚款金额与六个月至一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 有下列行为之一的，处十日以上十五日以下拘留，可以并处二千元以下罚款；情节较轻的，处五日以上十日以下拘留，可以并处一千元以下罚款 -/
@[legal_model] def art31CultAndSuperstitionDisruptionPenaltyTiers : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 31) "1"
       "有下列行为之一的，处十日以上十五日以下拘留，可以并处二千元以下罚款；情节较轻的，处五日以上十日以下拘留，可以并处一千元以下罚款："
     methods := [.literal, .systematic]
     conclusion := "有下列行为之一的，处十日以上十五日以下拘留，可以并处二千元以下罚款；情节较轻的，处五日以上十日以下拘留，可以并处一千元以下罚款"
     scopeNote := "第31条以组织教唆胁迫诱骗煽动他人从事邪教活动、冒用宗教气功名义扰乱社会秩序损害健康、制作传播宣扬邪教内容物品信息资料三类行为之一作门控，三类为开放列举由外部核定；触发拘留可以并处罚款与情节较轻档次，两处可以并处罚款均为裁量授权不编码为羁束义务，制作传播范围由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否有条文所列邪教或者冒用宗教气功名义扰乱社会秩序行为之一", "是否按基本档次或者情节较轻档次处罚"] },
   fun oneOfListedCultOrSuperstitionActs detentionWithOptionalFineOrLightTier => if oneOfListedCultOrSuperstitionActs = .established then detentionWithOptionalFineOrLightTier else .undetermined⟩

-- anti-false-negative-ok: 本专题逐条罚则的拘留日数、罚款金额与六个月至一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 违反国家规定，有下列行为之一的，处五日以上十日以下拘留；情节严重的，处十日以上十五日以下拘留 -/
@[legal_model] def art32RadioInterferencePenaltyTiers : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 32) "1"
       "违反国家规定，有下列行为之一的，处五日以上十日以下拘留；情节严重的，处十日以上十五日以下拘留："
     methods := [.literal, .systematic]
     conclusion := "违反国家规定，有下列行为之一的，处五日以上十日以下拘留；情节严重的，处十日以上十五日以下拘留"
     scopeNote := "第32条以违反国家规定与故意干扰无线电业务、产生有害干扰拒不消除、未经批准设置无线电台或非法使用频率从事违法活动三类行为之一两项合取作失败关闭门控，违反国家规定为明确必要条件、未获确证时返回未定不越级；未经批准与拒不消除作审批或程序必要条由外部核定，不外推为已批准或者已消除时仍处罚；三类中其他情形为开放列举由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否违反国家规定", "是否有条文所列无线电干扰或者非法设台行为之一", "是否按基本档次或者情节严重档次处拘留"] },
   fun violationOfStateRules oneOfListedRadioInterferenceActs detention5To10OrAggravatedDetention10To15 => if (violationOfStateRules).and (oneOfListedRadioInterferenceActs) = .established then detention5To10OrAggravatedDetention10To15 else .undetermined⟩

-- anti-false-negative-ok: 本专题逐条罚则的拘留日数、罚款金额与六个月至一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 有下列行为之一，造成危害的，处五日以下拘留；情节较重的，处五日以上十五日以下拘留 -/
@[legal_model] def art33ComputerSystemInterferencePenaltyTiers : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 33) "1"
       "有下列行为之一，造成危害的，处五日以下拘留；情节较重的，处五日以上十五日以下拘留："
     methods := [.literal, .systematic]
     conclusion := "有下列行为之一，造成危害的，处五日以下拘留；情节较重的，处五日以上十五日以下拘留"
     scopeNote := "第33条以非法侵入计算机信息系统或获取数据或非法控制、破坏系统功能、破坏数据应用程序、故意制作传播破坏性程序、提供侵入工具或帮助五类行为之一与造成危害结果要件两项合取作失败关闭门控，造成危害为结果必要条由外部核定、未获确证时返回未定不越级；五类行为为开放列举由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否有条文所列危害计算机信息系统行为之一", "是否造成危害", "是否按基本档次或者情节较重档次处拘留"] },
   fun oneOfListedComputerSystemActs resultingHarm detentionUpTo5OrAggravatedTier => if (oneOfListedComputerSystemActs).and (resultingHarm) = .established then detentionUpTo5OrAggravatedTier else .undetermined⟩

-- anti-false-negative-ok: 本专题逐条罚则的拘留日数、罚款金额与六个月至一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 组织、领导传销活动的，处十日以上十五日以下拘留；情节较轻的，处五日以上十日以下拘留 -/
@[legal_model] def art34PyramidSchemeOrganizerPenaltyTiers : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 34) "1"
       "组织、领导传销活动的，处十日以上十五日以下拘留；情节较轻的，处五日以上十日以下拘留。"
     methods := [.literal, .systematic]
     conclusion := "组织、领导传销活动的，处十日以上十五日以下拘留；情节较轻的，处五日以上十日以下拘留"
     scopeNote := "第34条第1款以组织、领导传销活动作门控，触发十日以上十五日以下拘留、情节较轻的处五日以上十日以下拘留，情节较轻分档由外部核定；与第2款胁迫诱骗他人参加传销按主体与行为类型分列、不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否组织、领导传销活动", "是否按基本档次或者情节较轻档次处拘留"] },
   fun organizingOrLeadingPyramidScheme detention10To15OrLightTier5To10 => if organizingOrLeadingPyramidScheme = .established then detention10To15OrLightTier5To10 else .undetermined⟩

-- anti-false-negative-ok: 本专题逐条罚则的拘留日数、罚款金额与六个月至一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 胁迫、诱骗他人参加传销活动的，处五日以上十日以下拘留；情节较重的，处十日以上十五日以下拘留 -/
@[legal_model] def art34CoercedPyramidSchemeParticipationPenaltyTiers : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 34) "2"
       "胁迫、诱骗他人参加传销活动的，处五日以上十日以下拘留；情节较重的，处十日以上十五日以下拘留。"
     methods := [.literal, .systematic]
     conclusion := "胁迫、诱骗他人参加传销活动的，处五日以上十日以下拘留；情节较重的，处十日以上十五日以下拘留"
     scopeNote := "第34条第2款以胁迫、诱骗他人参加传销活动作门控，触发五日以上十日以下拘留、情节较重的处十日以上十五日以下拘留，手段择一与情节较重分档由外部核定；与第1款组织领导者按行为类型分列、不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否胁迫、诱骗他人参加传销活动", "是否按基本档次或者情节较重档次处拘留"] },
   fun coercingOrEnticingOthersIntoPyramidScheme detention5To10OrAggravatedTier10To15 => if coercingOrEnticingOthersIntoPyramidScheme = .established then detention5To10OrAggravatedTier10To15 else .undetermined⟩

-- anti-false-negative-ok: 本专题逐条罚则的拘留日数、罚款金额与六个月至一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 有下列行为之一的，处五日以上十日以下拘留或者一千元以上三千元以下罚款；情节较重的，处十日以上十五日以下拘留，可以并处五千元以下罚款 -/
@[legal_model] def art35HeroAndMartyrProtectionPenaltyTiers : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 35) "1"
       "有下列行为之一的，处五日以上十日以下拘留或者一千元以上三千元以下罚款；情节较重的，处十日以上十五日以下拘留，可以并处五千元以下罚款："
     methods := [.literal, .systematic]
     conclusion := "有下列行为之一的，处五日以上十日以下拘留或者一千元以上三千元以下罚款；情节较重的，处十日以上十五日以下拘留，可以并处五千元以下罚款"
     scopeNote := "第35条以在国家重要活动场所周边故意从事相违背行为不听劝阻、在英雄烈士纪念设施保护范围内从事有损环境氛围活动不听劝阻或侵占破坏污损设施、侮辱诽谤侵害英雄烈士姓名肖像名誉荣誉损害公共利益、亵渎否定英雄烈士事迹精神或制作传播美化侵略言论物品扰乱公共秩序、在公共场所或强制他人穿着佩戴美化侵略服饰标志不听劝阻造成不良影响五类行为之一作门控，不听劝阻、造成不良影响与损害公共利益为要件由外部核定，开放列举不臆断穷尽；可以并处五千元以下罚款为裁量授权不编码为羁束义务。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否有条文所列侵害英雄烈士保护或者美化侵略行为之一", "是否按基本档次或者情节较重档次处罚"] },
   fun oneOfListedActsContraryToHeroAndMartyrProtection detentionOrFineOrAggravatedTier => if oneOfListedActsContraryToHeroAndMartyrProtection = .established then detentionOrFineOrAggravatedTier else .undetermined⟩

-- anti-false-negative-ok: 本专题逐条罚则的拘留日数、罚款金额与六个月至一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 违反国家规定，制造、买卖、储存、运输、邮寄、携带、使用、提供、处置爆炸性、毒害性、放射性、腐蚀性物质或者传染病病原体等危险物质的，处十日以上十五日以下拘留；情节较轻的，处五日以上十日以下拘留 -/
@[legal_model] def art36HazardousSubstanceHandlingPenaltyTiers : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 36) "1"
       "违反国家规定，制造、买卖、储存、运输、邮寄、携带、使用、提供、处置爆炸性、毒害性、放射性、腐蚀性物质或者传染病病原体等危险物质的，处十日以上十五日以下拘留；情节较轻的，处五日以上十日以下拘留。"
     methods := [.literal, .systematic]
     conclusion := "违反国家规定，制造、买卖、储存、运输、邮寄、携带、使用、提供、处置爆炸性、毒害性、放射性、腐蚀性物质或者传染病病原体等危险物质的，处十日以上十五日以下拘留；情节较轻的，处五日以上十日以下拘留"
     scopeNote := "第36条以违反国家规定与制造买卖储存运输邮寄携带使用提供处置爆炸性毒害性放射性腐蚀性物质或者传染病病原体等危险物质等行为之一两项合取作失败关闭门控，违反国家规定为明确必要条件、未获确证时返回未定不越级；危险物质种类含等为开放列举由外部核定，情节较轻分档由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否违反国家规定", "是否有条文所列制造买卖储存运输邮寄携带使用提供处置危险物质行为之一", "是否按基本档次或者情节较轻档次处拘留"] },
   fun violationOfStateRules oneOfListedHazardousSubstanceActs detention10To15OrLightTier5To10 => if (violationOfStateRules).and (oneOfListedHazardousSubstanceActs) = .established then detention10To15OrLightTier5To10 else .undetermined⟩

-- anti-false-negative-ok: 本专题逐条罚则的拘留日数、罚款金额与六个月至一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 爆炸性、毒害性、放射性、腐蚀性物质或者传染病病原体等危险物质被盗、被抢或者丢失，未按规定报告的，处五日以下拘留；故意隐瞒不报的，处五日以上十日以下拘留 -/
@[legal_model] def art37HazardousSubstanceLossReportingPenaltyTiers : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 37) "1"
       "爆炸性、毒害性、放射性、腐蚀性物质或者传染病病原体等危险物质被盗、被抢或者丢失，未按规定报告的，处五日以下拘留；故意隐瞒不报的，处五日以上十日以下拘留。"
     methods := [.literal, .systematic]
     conclusion := "爆炸性、毒害性、放射性、腐蚀性物质或者传染病病原体等危险物质被盗、被抢或者丢失，未按规定报告的，处五日以下拘留；故意隐瞒不报的，处五日以上十日以下拘留"
     scopeNote := "第37条以危险物质被盗、被抢或者丢失且未按规定报告作门控，被盗被抢丢失择一与未按规定报告转致由外部核定；触发五日以下拘留，故意隐瞒不报作独立加重情形由外部核定，与未按规定报告按主观状态分列、不互推，不外推为已按规定报告时仍处罚。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否危险物质被盗、被抢或者丢失且未按规定报告", "是否属故意隐瞒不报并按加重档次处罚"] },
   fun lossOrTheftOfHazardousSubstanceAndFailureToReportAsRequired detentionUpTo5OrIntentionalConcealmentTier => if lossOrTheftOfHazardousSubstanceAndFailureToReportAsRequired = .established then detentionUpTo5OrIntentionalConcealmentTier else .undetermined⟩

-- anti-false-negative-ok: 本专题逐条罚则的拘留日数、罚款金额与六个月至一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 非法携带枪支、弹药或者弩、匕首等国家规定的管制器具的，处五日以下拘留，可以并处一千元以下罚款；情节较轻的，处警告或者五百元以下罚款 -/
@[legal_model] def art38IllegalCarryingControlledInstrumentsPenaltyTiers : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 38) "1"
       "非法携带枪支、弹药或者弩、匕首等国家规定的管制器具的，处五日以下拘留，可以并处一千元以下罚款；情节较轻的，处警告或者五百元以下罚款。"
     methods := [.literal, .systematic]
     conclusion := "非法携带枪支、弹药或者弩、匕首等国家规定的管制器具的，处五日以下拘留，可以并处一千元以下罚款；情节较轻的，处警告或者五百元以下罚款"
     scopeNote := "第38条第1款以非法携带枪支弹药或者弩匕首等国家规定的管制器具作门控，国家规定为转致由外部核定、器具列举含等不臆断穷尽；触发五日以下拘留可以并处一千元以下罚款、情节较轻的处警告或者五百元以下罚款，可以并处罚款为裁量授权不编码为羁束义务。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否非法携带国家规定的管制器具", "是否按基本档次或者情节较轻档次处罚"] },
   fun illegalCarryingOfStatePrescribedControlledInstruments detentionUpTo5WithOptionalFineOrLightTier => if illegalCarryingOfStatePrescribedControlledInstruments = .established then detentionUpTo5WithOptionalFineOrLightTier else .undetermined⟩

-- anti-false-negative-ok: 本专题逐条罚则的拘留日数、罚款金额与六个月至一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 非法携带枪支、弹药或者弩、匕首等国家规定的管制器具进入公共场所或者公共交通工具的，处五日以上十日以下拘留，可以并处一千元以下罚款 -/
@[legal_model] def art38CarryingControlledInstrumentsIntoPublicPlacePenalty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 38) "2"
       "非法携带枪支、弹药或者弩、匕首等国家规定的管制器具进入公共场所或者公共交通工具的，处五日以上十日以下拘留，可以并处一千元以下罚款。"
     methods := [.literal, .systematic]
     conclusion := "非法携带枪支、弹药或者弩、匕首等国家规定的管制器具进入公共场所或者公共交通工具的，处五日以上十日以下拘留，可以并处一千元以下罚款"
     scopeNote := "第38条第2款以非法携带枪支弹药或者弩匕首等国家规定的管制器具进入公共场所或者公共交通工具作门控，场所与工具择一由外部核定；触发五日以上十日以下拘留可以并处一千元以下罚款，与第1款按场所要素分列、不互推，可以并处罚款为裁量授权不编码为羁束义务。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否非法携带管制器具进入公共场所或者公共交通工具", "是否处拘留并可以并处罚款"] },
   fun illegalCarryingIntoPublicPlaceOrPublicTransport detention5To10WithOptionalFine => if illegalCarryingIntoPublicPlaceOrPublicTransport = .established then detention5To10WithOptionalFine else .undetermined⟩

-- anti-false-negative-ok: 本专题逐条罚则的拘留日数、罚款金额与六个月至一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 有下列行为之一的，处十日以上十五日以下拘留；情节较轻的，处五日以下拘留 -/
@[legal_model] def art39PublicFacilitiesAndBorderMarkersPenaltyTiers : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 39) "1"
       "有下列行为之一的，处十日以上十五日以下拘留；情节较轻的，处五日以下拘留："
     methods := [.literal, .systematic]
     conclusion := "有下列行为之一的，处十日以上十五日以下拘留；情节较轻的，处五日以下拘留"
     scopeNote := "第39条以盗窃损毁公共设施危及公共安全、移动损毁边境标志设施、非法进行影响国（边）界线走向的活动或者修建有碍国（边）境管理的设施三类行为之一作门控，三类为开放列举由外部核定，危及公共安全为结果要件由外部核定；触发拘留与情节较轻档次，情节较轻分档由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否有条文所列盗窃损毁公共设施或者国（边）界标志设施行为之一", "是否按基本档次或者情节较轻档次处拘留"] },
   fun oneOfListedPublicFacilityOrBorderMarkerActs detention10To15OrLightTierUpTo5 => if oneOfListedPublicFacilityOrBorderMarkerActs = .established then detention10To15OrLightTierUpTo5 else .undetermined⟩

-- anti-false-negative-ok: 本专题逐条罚则的拘留日数、罚款金额与六个月至一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 盗窃、损坏、擅自移动使用中的航空设施，或者强行进入航空器驾驶舱的，处十日以上十五日以下拘留 -/
@[legal_model] def art40AviationFacilityTamperingPenalty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 40) "1"
       "盗窃、损坏、擅自移动使用中的航空设施，或者强行进入航空器驾驶舱的，处十日以上十五日以下拘留。"
     methods := [.literal, .systematic]
     conclusion := "盗窃、损坏、擅自移动使用中的航空设施，或者强行进入航空器驾驶舱的，处十日以上十五日以下拘留"
     scopeNote := "第40条第1款以盗窃损坏擅自移动使用中的航空设施或者强行进入航空器驾驶舱作门控，两类行为择一与使用中的状态要件由外部核定；触发十日以上十五日以下拘留，与第2款、第3款按对象分列、不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否盗窃损坏擅自移动使用中的航空设施或者强行进入航空器驾驶舱", "是否处十日以上十五日以下拘留"] },
   fun tamperingWithInUseAviationFacilityOrForcingEntryIntoCockpit detention10To15 => if tamperingWithInUseAviationFacilityOrForcingEntryIntoCockpit = .established then detention10To15 else .undetermined⟩

-- anti-false-negative-ok: 本专题逐条罚则的拘留日数、罚款金额与六个月至一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 在使用中的航空器上使用可能影响导航系统正常功能的器具、工具，不听劝阻的，处五日以下拘留或者一千元以下罚款 -/
@[legal_model] def art40NavigationInterferingDeviceOnAircraftPenalty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 40) "2"
       "在使用中的航空器上使用可能影响导航系统正常功能的器具、工具，不听劝阻的，处五日以下拘留或者一千元以下罚款。"
     methods := [.literal, .systematic]
     conclusion := "在使用中的航空器上使用可能影响导航系统正常功能的器具、工具，不听劝阻的，处五日以下拘留或者一千元以下罚款"
     scopeNote := "第40条第2款以在使用中的航空器上使用可能影响导航系统正常功能的器具工具且不听劝阻两项合取作失败关闭门控，不听劝阻为明确必要条、未获确证时返回未定不越级；可能影响与器具工具范围为开放概念由外部核定，触发五日以下拘留或者一千元以下罚款，与第1款按对象分列、不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否在使用中的航空器上使用可能影响导航系统正常功能的器具工具", "是否不听劝阻", "是否处五日以下拘留或者一千元以下罚款"] },
   fun useOfNavigationInterferingDeviceOnInUseAircraft notListeningToDissuasion detentionUpTo5OrFineUpTo1000 => if (useOfNavigationInterferingDeviceOnInUseAircraft).and (notListeningToDissuasion) = .established then detentionUpTo5OrFineUpTo1000 else .undetermined⟩

-- anti-false-negative-ok: 本专题逐条罚则的拘留日数、罚款金额与六个月至一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 盗窃、损坏、擅自移动使用中的其他公共交通工具设施、设备，或者以抢控驾驶操纵装置、拉扯、殴打驾驶人员等方式，干扰公共交通工具正常行驶的，处五日以下拘留或者一千元以下罚款；情节较重的，处五日以上十日以下拘留 -/
@[legal_model] def art40PublicTransportInterferencePenaltyTiers : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 40) "3"
       "盗窃、损坏、擅自移动使用中的其他公共交通工具设施、设备，或者以抢控驾驶操纵装置、拉扯、殴打驾驶人员等方式，干扰公共交通工具正常行驶的，处五日以下拘留或者一千元以下罚款；情节较重的，处五日以上十日以下拘留。"
     methods := [.literal, .systematic]
     conclusion := "盗窃、损坏、擅自移动使用中的其他公共交通工具设施、设备，或者以抢控驾驶操纵装置、拉扯、殴打驾驶人员等方式，干扰公共交通工具正常行驶的，处五日以下拘留或者一千元以下罚款；情节较重的，处五日以上十日以下拘留"
     scopeNote := "第40条第3款以盗窃损坏擅自移动使用中的其他公共交通工具设施设备或者以抢控驾驶操纵装置、拉扯、殴打驾驶人员等方式干扰公共交通工具正常行驶作门控，列举含等为开放列举由外部核定、不臆断穷尽；触发拘留或者罚款与情节较重档次，与第1款航空设施按对象分列、不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否有条文所列盗窃损坏擅自移动其他公共交通工具设施设备或者干扰正常行驶行为", "是否按基本档次或者情节较重档次处罚"] },
   fun tamperingOrInterferingWithPublicTransportOperation detentionOrFineOrAggravatedTier => if tamperingOrInterferingWithPublicTransportOperation = .established then detentionOrFineOrAggravatedTier else .undetermined⟩

-- anti-false-negative-ok: 本专题逐条罚则的拘留日数、罚款金额与六个月至一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 有下列行为之一的，处五日以上十日以下拘留，可以并处一千元以下罚款；情节较轻的，处五日以下拘留或者一千元以下罚款 -/
@[legal_model] def art41RailAndUrbanRailFacilityPenaltyTiers : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 41) "1"
       "有下列行为之一的，处五日以上十日以下拘留，可以并处一千元以下罚款；情节较轻的，处五日以下拘留或者一千元以下罚款："
     methods := [.literal, .systematic]
     conclusion := "有下列行为之一的，处五日以上十日以下拘留，可以并处一千元以下罚款；情节较轻的，处五日以下拘留或者一千元以下罚款"
     scopeNote := "第41条以盗窃损毁擅自移动铁路城市轨道交通设施设备机车车辆配件或者安全标志、在线路上放置障碍物或故意向列车投掷物品、在线路桥梁隧道涵洞处挖掘坑穴采石取沙、在线路上私设道口或者平交过道四类行为之一作门控，四类为开放列举由外部核定；触发拘留可以并处罚款与情节较轻档次，可以并处罚款为裁量授权不编码为羁束义务。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否有条文所列危害铁路城市轨道交通设施与行车安全行为之一", "是否按基本档次或者情节较轻档次处罚"] },
   fun oneOfListedRailOrUrbanRailFacilityActs detentionWithOptionalFineOrLightTier => if oneOfListedRailOrUrbanRailFacilityActs = .established then detentionWithOptionalFineOrLightTier else .undetermined⟩

-- anti-false-negative-ok: 本专题逐条罚则的拘留日数、罚款金额与六个月至一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 擅自进入铁路、城市轨道交通防护网或者火车、城市轨道交通列车来临时在铁路、城市轨道交通线路上行走坐卧，抢越铁路、城市轨道，影响行车安全的，处警告或者五百元以下罚款 -/
@[legal_model] def art42RailTrackTrespassAffectingTrafficSafetyPenalty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 42) "1"
       "擅自进入铁路、城市轨道交通防护网或者火车、城市轨道交通列车来临时在铁路、城市轨道交通线路上行走坐卧，抢越铁路、城市轨道，影响行车安全的，处警告或者五百元以下罚款。"
     methods := [.literal, .systematic]
     conclusion := "擅自进入铁路、城市轨道交通防护网或者火车、城市轨道交通列车来临时在铁路、城市轨道交通线路上行走坐卧，抢越铁路、城市轨道，影响行车安全的，处警告或者五百元以下罚款"
     scopeNote := "第42条以擅自进入铁路城市轨道交通防护网或者火车列车来临时在线路上行走坐卧、抢越铁路城市轨道并影响行车安全作门控，行为择一与影响行车安全结果要件由外部核定；触发警告或者五百元以下罚款，与第41条设施损毁按行为类型分列、不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否擅自进入防护网或者在线路上行走坐卧抢越并影响行车安全", "是否处警告或者五百元以下罚款"] },
   fun trespassOnRailOrUrbanRailTrackAffectingTrafficSafety warningOrFineUpTo500 => if trespassOnRailOrUrbanRailTrackAffectingTrafficSafety = .established then warningOrFineUpTo500 else .undetermined⟩

-- anti-false-negative-ok: 本专题逐条罚则的拘留日数、罚款金额与六个月至一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 有下列行为之一的，处五日以下拘留或者一千元以下罚款；情节严重的，处十日以上十五日以下拘留，可以并处一千元以下罚款 -/
@[legal_model] def art43PublicSafetyHazardPenaltyTiers : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 43) "1"
       "有下列行为之一的，处五日以下拘留或者一千元以下罚款；情节严重的，处十日以上十五日以下拘留，可以并处一千元以下罚款："
     methods := [.literal, .systematic]
     conclusion := "有下列行为之一的，处五日以下拘留或者一千元以下罚款；情节严重的，处十日以上十五日以下拘留，可以并处一千元以下罚款"
     scopeNote := "第43条以未经批准安装使用电网或安装使用电网不符合安全规定、在车辆行人通行处施工不设覆盖物防围警示标志或故意损毁移动、盗窃损毁路面井盖照明等公共设施、违反有关法律法规规定升放携带明火的升空物体有发生火灾事故危险不听劝阻、从建筑物或者其他高空抛掷物品有危害人身财产安全或者公共安全危险五类行为之一作门控，未经批准为审批必要条、不听劝阻与有发生火灾事故危险为明确必要条由外部核定、列举项由外部核定且不臆断穷尽；触发拘留或者罚款与情节严重档次，可以并处一千元以下罚款为裁量授权不编码为羁束义务。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否有条文所列危害公共安全危险行为之一", "是否按基本档次或者情节严重档次处罚"] },
   fun oneOfListedPublicSafetyHazardActs detentionOrFineOrAggravatedTier => if oneOfListedPublicSafetyHazardActs = .established then detentionOrFineOrAggravatedTier else .undetermined⟩

-- anti-false-negative-ok: 本专题逐条罚则的拘留日数、罚款金额与六个月至一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 举办体育、文化等大型群众性活动，违反有关规定，有发生安全事故危险，经公安机关责令改正而拒不改正或者无法改正的，责令停止活动，立即疏散；对其直接负责的主管人员和其他直接责任人员处五日以上十日以下拘留，并处一千元以上三千元以下罚款；情节较重的，处十日以上十五日以下拘留，并处三千元以上五千元以下罚款，可以同时责令六个月至一年以内不得举办大型群众性活动 -/
@[legal_model] def art44LargeEventSafetyOrderAndPenaltyTiers : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 44) "1"
       "举办体育、文化等大型群众性活动，违反有关规定，有发生安全事故危险，经公安机关责令改正而拒不改正或者无法改正的，责令停止活动，立即疏散；对其直接负责的主管人员和其他直接责任人员处五日以上十日以下拘留，并处一千元以上三千元以下罚款；情节较重的，处十日以上十五日以下拘留，并处三千元以上五千元以下罚款，可以同时责令六个月至一年以内不得举办大型群众性活动。"
     methods := [.literal, .systematic]
     conclusion := "举办体育、文化等大型群众性活动，违反有关规定，有发生安全事故危险，经公安机关责令改正而拒不改正或者无法改正的，责令停止活动，立即疏散；对其直接负责的主管人员和其他直接责任人员处五日以上十日以下拘留，并处一千元以上三千元以下罚款；情节较重的，处十日以上十五日以下拘留，并处三千元以上五千元以下罚款，可以同时责令六个月至一年以内不得举办大型群众性活动"
     scopeNote := "第44条以举办体育文化等大型群众性活动违反有关规定有发生安全事故危险且经公安机关责令改正而拒不改正或者无法改正作门控，拒不改正与无法改正择一由外部核定、经公安机关责令改正为程序必要条由外部核定；触发责令停止活动立即疏散、对直接负责的主管人员和其他直接责任人员处拘留并处罚款与情节较重档次，可以同时责令六个月至一年以内不得举办大型群众性活动为裁量授权不编码为羁束义务；责令停止疏散与处罚按处置类型分列、不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否举办大型群众性活动违反有关规定有发生安全事故危险且经责令拒不改正或者无法改正", "是否责令停止活动立即疏散并对直接责任人员处罚", "是否同时责令六个月至一年以内不得举办大型群众性活动"] },
   fun largeEventSafetyDangerAndRefusalOrInabilityToCorrectAfterPoliceOrder stopAndEvacuationPlusPenaltyTiers => if largeEventSafetyDangerAndRefusalOrInabilityToCorrectAfterPoliceOrder = .established then stopAndEvacuationPlusPenaltyTiers else .undetermined⟩

-- anti-false-negative-ok: 本专题逐条罚则的拘留日数、罚款金额与六个月至一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 旅馆、饭店、影剧院、娱乐场、体育场馆、展览馆或者其他供社会公众活动的场所违反安全规定，致使该场所有发生安全事故危险，经公安机关责令改正而拒不改正的，对其直接负责的主管人员和其他直接责任人员处五日以下拘留；情节较重的，处五日以上十日以下拘留 -/
@[legal_model] def art45PublicVenueSafetyNonCorrectionPenaltyTiers : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 45) "1"
       "旅馆、饭店、影剧院、娱乐场、体育场馆、展览馆或者其他供社会公众活动的场所违反安全规定，致使该场所有发生安全事故危险，经公安机关责令改正而拒不改正的，对其直接负责的主管人员和其他直接责任人员处五日以下拘留；情节较重的，处五日以上十日以下拘留。"
     methods := [.literal, .systematic]
     conclusion := "旅馆、饭店、影剧院、娱乐场、体育场馆、展览馆或者其他供社会公众活动的场所违反安全规定，致使该场所有发生安全事故危险，经公安机关责令改正而拒不改正的，对其直接负责的主管人员和其他直接责任人员处五日以下拘留；情节较重的，处五日以上十日以下拘留"
     scopeNote := "第45条以旅馆饭店影剧院娱乐场体育场馆展览馆或者其他供社会公众活动的场所违反安全规定致使该场所有发生安全事故危险且经公安机关责令改正而拒不改正作门控，场所列举含其他为开放列举由外部核定、拒不改正为明确必要条由外部核定；触发对直接负责人员处拘留与情节较重档次，与第44条大型活动按场景类型分列、不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否供社会公众活动场所违反安全规定有发生安全事故危险且经责令拒不改正", "是否按基本档次或者情节较重档次对直接责任人员处拘留"] },
   fun publicVenueSafetyDangerAndRefusalToCorrectAfterPoliceOrder detentionUpTo5OrAggravatedTier5To10 => if publicVenueSafetyDangerAndRefusalToCorrectAfterPoliceOrder = .established then detentionUpTo5OrAggravatedTier5To10 else .undetermined⟩

-- anti-false-negative-ok: 本专题逐条罚则的拘留日数、罚款金额与六个月至一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 违反有关法律法规关于飞行空域管理规定，飞行民用无人驾驶航空器、航空运动器材，或者升放无人驾驶自由气球、系留气球等升空物体，情节较重的，处五日以上十日以下拘留 -/
@[legal_model] def art46FlightAirspaceViolationPenalty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 46) "1"
       "违反有关法律法规关于飞行空域管理规定，飞行民用无人驾驶航空器、航空运动器材，或者升放无人驾驶自由气球、系留气球等升空物体，情节较重的，处五日以上十日以下拘留。"
     methods := [.literal, .systematic]
     conclusion := "违反有关法律法规关于飞行空域管理规定，飞行民用无人驾驶航空器、航空运动器材，或者升放无人驾驶自由气球、系留气球等升空物体，情节较重的，处五日以上十日以下拘留"
     scopeNote := "第46条第1款以违反有关法律法规关于飞行空域管理规定、飞行民用无人驾驶航空器或航空运动器材或者升放无人驾驶自由气球系留气球等升空物体且情节较重作门控，有关法律法规为转致由外部核定、升空物体列举含等不臆断穷尽、情节较重为分档由外部核定；触发五日以上十日以下拘留。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否违反飞行空域管理规定并飞行或者升放前款物体且情节较重", "是否处五日以上十日以下拘留"] },
   fun violationOfFlightAirspaceRulesAndFlyingOrReleasingObjectsWithAggravatedCircumstances detention5To10 => if violationOfFlightAirspaceRulesAndFlyingOrReleasingObjectsWithAggravatedCircumstances = .established then detention5To10 else .undetermined⟩

-- anti-false-negative-ok: 本专题逐条罚则的拘留日数、罚款金额与六个月至一年以内期限由官方逐条语料与固定镜像逐字披露，数值核定衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查触发要件、情节分档、裁量授权与羁束义务的非定量切面，不在同一文件重复建立同法既有模块未采用的数值档位结构
/-- 飞行、升放前款规定的物体非法穿越国（边）境的，处十日以上十五日以下拘留 -/
@[legal_model] def art46CrossBorderUnmannedObjectFlightPenalty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.CrossReferenceRenumber.securityFamily CnLaw.Semantics.CrossReferenceRenumber.SecurityEdition.v2025 (.ordinary 46) "2"
       "飞行、升放前款规定的物体非法穿越国（边）境的，处十日以上十五日以下拘留。"
     methods := [.literal, .systematic]
     conclusion := "飞行、升放前款规定的物体非法穿越国（边）境的，处十日以上十五日以下拘留"
     scopeNote := "第46条第2款以飞行、升放前款规定的物体非法穿越国（边）境作门控，前款规定的物体为条文转致由外部核定、非法穿越国（边）境为要件由外部核定；触发十日以上十五日以下拘留，与第1款按是否跨境及情节分档分列、不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["是否飞行、升放前款规定的物体非法穿越国（边）境", "是否处十日以上十五日以下拘留"] },
   fun flyingOrReleasingPrecedingParagraphObjectsAcrossNationalBorderIllegally detention10To15 => if flyingOrReleasingPrecedingParagraphObjectsAcrossNationalBorderIllegally = .established then detention10To15 else .undetermined⟩

theorem art28_large_event_order_disruption_penalty_tiers_states :
    art28LargeEventOrderDisruptionPenaltyTiers.expected .established .established = .established ∧
    art28LargeEventOrderDisruptionPenaltyTiers.expected .established .negated = .negated ∧
    art28LargeEventOrderDisruptionPenaltyTiers.expected .established .undetermined = .undetermined := by decide

theorem art28_large_event_order_disruption_penalty_tiers_established_iff (oneOfListedLargeEventDisruptionActs : FactStatus) (warningOrFineUpTo500OrAggravatedDetentionWithOptionalFine : FactStatus) :
    art28LargeEventOrderDisruptionPenaltyTiers.expected oneOfListedLargeEventDisruptionActs warningOrFineUpTo500OrAggravatedDetentionWithOptionalFine = .established ↔ (oneOfListedLargeEventDisruptionActs = .established ∧ warningOrFineUpTo500OrAggravatedDetentionWithOptionalFine = .established) := by
  cases oneOfListedLargeEventDisruptionActs <;> cases warningOrFineUpTo500OrAggravatedDetentionWithOptionalFine <;> decide

theorem art28_large_event_order_disruption_penalty_tiers_negated_iff (oneOfListedLargeEventDisruptionActs : FactStatus) (warningOrFineUpTo500OrAggravatedDetentionWithOptionalFine : FactStatus) :
    art28LargeEventOrderDisruptionPenaltyTiers.expected oneOfListedLargeEventDisruptionActs warningOrFineUpTo500OrAggravatedDetentionWithOptionalFine = .negated ↔ (oneOfListedLargeEventDisruptionActs = .established ∧ warningOrFineUpTo500OrAggravatedDetentionWithOptionalFine = .negated) := by
  cases oneOfListedLargeEventDisruptionActs <;> cases warningOrFineUpTo500OrAggravatedDetentionWithOptionalFine <;> decide

theorem art28_large_event_order_disruption_penalty_tiers_gate_undetermined_witness :
    art28LargeEventOrderDisruptionPenaltyTiers.expected .undetermined .established = .undetermined := by decide

theorem art28_large_event_order_disruption_penalty_tiers_provision_article : art28LargeEventOrderDisruptionPenaltyTiers.provision.article = .ordinary 28 := by decide

theorem art28_stadium_entry_ban_and_violation_penalty_states :
    art28StadiumEntryBanAndViolationPenalty.expected .established .established = .established ∧
    art28StadiumEntryBanAndViolationPenalty.expected .established .negated = .negated ∧
    art28StadiumEntryBanAndViolationPenalty.expected .established .undetermined = .undetermined := by decide

theorem art28_stadium_entry_ban_and_violation_penalty_established_iff (detentionForDisruptingSportsOrPerformanceOrder : FactStatus) (entryBanOrRemovalWithOptionalPenalty : FactStatus) :
    art28StadiumEntryBanAndViolationPenalty.expected detentionForDisruptingSportsOrPerformanceOrder entryBanOrRemovalWithOptionalPenalty = .established ↔ (detentionForDisruptingSportsOrPerformanceOrder = .established ∧ entryBanOrRemovalWithOptionalPenalty = .established) := by
  cases detentionForDisruptingSportsOrPerformanceOrder <;> cases entryBanOrRemovalWithOptionalPenalty <;> decide

theorem art28_stadium_entry_ban_and_violation_penalty_negated_iff (detentionForDisruptingSportsOrPerformanceOrder : FactStatus) (entryBanOrRemovalWithOptionalPenalty : FactStatus) :
    art28StadiumEntryBanAndViolationPenalty.expected detentionForDisruptingSportsOrPerformanceOrder entryBanOrRemovalWithOptionalPenalty = .negated ↔ (detentionForDisruptingSportsOrPerformanceOrder = .established ∧ entryBanOrRemovalWithOptionalPenalty = .negated) := by
  cases detentionForDisruptingSportsOrPerformanceOrder <;> cases entryBanOrRemovalWithOptionalPenalty <;> decide

theorem art28_stadium_entry_ban_and_violation_penalty_gate_undetermined_witness :
    art28StadiumEntryBanAndViolationPenalty.expected .undetermined .established = .undetermined := by decide

theorem art28_stadium_entry_ban_and_violation_penalty_provision_article : art28StadiumEntryBanAndViolationPenalty.provision.article = .ordinary 28 := by decide

theorem art29_false_information_public_order_penalty_tiers_states :
    art29FalseInformationPublicOrderPenaltyTiers.expected .established .established = .established ∧
    art29FalseInformationPublicOrderPenaltyTiers.expected .established .negated = .negated ∧
    art29FalseInformationPublicOrderPenaltyTiers.expected .established .undetermined = .undetermined := by decide

theorem art29_false_information_public_order_penalty_tiers_established_iff (oneOfListedFalseInformationOrThreatActs : FactStatus) (detentionWithOptionalFineOrLightTier : FactStatus) :
    art29FalseInformationPublicOrderPenaltyTiers.expected oneOfListedFalseInformationOrThreatActs detentionWithOptionalFineOrLightTier = .established ↔ (oneOfListedFalseInformationOrThreatActs = .established ∧ detentionWithOptionalFineOrLightTier = .established) := by
  cases oneOfListedFalseInformationOrThreatActs <;> cases detentionWithOptionalFineOrLightTier <;> decide

theorem art29_false_information_public_order_penalty_tiers_negated_iff (oneOfListedFalseInformationOrThreatActs : FactStatus) (detentionWithOptionalFineOrLightTier : FactStatus) :
    art29FalseInformationPublicOrderPenaltyTiers.expected oneOfListedFalseInformationOrThreatActs detentionWithOptionalFineOrLightTier = .negated ↔ (oneOfListedFalseInformationOrThreatActs = .established ∧ detentionWithOptionalFineOrLightTier = .negated) := by
  cases oneOfListedFalseInformationOrThreatActs <;> cases detentionWithOptionalFineOrLightTier <;> decide

theorem art29_false_information_public_order_penalty_tiers_gate_undetermined_witness :
    art29FalseInformationPublicOrderPenaltyTiers.expected .undetermined .established = .undetermined := by decide

theorem art29_false_information_public_order_penalty_tiers_provision_article : art29FalseInformationPublicOrderPenaltyTiers.provision.article = .ordinary 29 := by decide

theorem art30_provocation_and_affray_penalty_tiers_states :
    art30ProvocationAndAffrayPenaltyTiers.expected .established .established = .established ∧
    art30ProvocationAndAffrayPenaltyTiers.expected .established .negated = .negated ∧
    art30ProvocationAndAffrayPenaltyTiers.expected .established .undetermined = .undetermined := by decide

theorem art30_provocation_and_affray_penalty_tiers_established_iff (oneOfListedProvocationActs : FactStatus) (detentionOrFineOrAggravatedTierWithOptionalFine : FactStatus) :
    art30ProvocationAndAffrayPenaltyTiers.expected oneOfListedProvocationActs detentionOrFineOrAggravatedTierWithOptionalFine = .established ↔ (oneOfListedProvocationActs = .established ∧ detentionOrFineOrAggravatedTierWithOptionalFine = .established) := by
  cases oneOfListedProvocationActs <;> cases detentionOrFineOrAggravatedTierWithOptionalFine <;> decide

theorem art30_provocation_and_affray_penalty_tiers_negated_iff (oneOfListedProvocationActs : FactStatus) (detentionOrFineOrAggravatedTierWithOptionalFine : FactStatus) :
    art30ProvocationAndAffrayPenaltyTiers.expected oneOfListedProvocationActs detentionOrFineOrAggravatedTierWithOptionalFine = .negated ↔ (oneOfListedProvocationActs = .established ∧ detentionOrFineOrAggravatedTierWithOptionalFine = .negated) := by
  cases oneOfListedProvocationActs <;> cases detentionOrFineOrAggravatedTierWithOptionalFine <;> decide

theorem art30_provocation_and_affray_penalty_tiers_gate_undetermined_witness :
    art30ProvocationAndAffrayPenaltyTiers.expected .undetermined .established = .undetermined := by decide

theorem art30_provocation_and_affray_penalty_tiers_provision_article : art30ProvocationAndAffrayPenaltyTiers.provision.article = .ordinary 30 := by decide

theorem art31_cult_and_superstition_disruption_penalty_tiers_states :
    art31CultAndSuperstitionDisruptionPenaltyTiers.expected .established .established = .established ∧
    art31CultAndSuperstitionDisruptionPenaltyTiers.expected .established .negated = .negated ∧
    art31CultAndSuperstitionDisruptionPenaltyTiers.expected .established .undetermined = .undetermined := by decide

theorem art31_cult_and_superstition_disruption_penalty_tiers_established_iff (oneOfListedCultOrSuperstitionActs : FactStatus) (detentionWithOptionalFineOrLightTier : FactStatus) :
    art31CultAndSuperstitionDisruptionPenaltyTiers.expected oneOfListedCultOrSuperstitionActs detentionWithOptionalFineOrLightTier = .established ↔ (oneOfListedCultOrSuperstitionActs = .established ∧ detentionWithOptionalFineOrLightTier = .established) := by
  cases oneOfListedCultOrSuperstitionActs <;> cases detentionWithOptionalFineOrLightTier <;> decide

theorem art31_cult_and_superstition_disruption_penalty_tiers_negated_iff (oneOfListedCultOrSuperstitionActs : FactStatus) (detentionWithOptionalFineOrLightTier : FactStatus) :
    art31CultAndSuperstitionDisruptionPenaltyTiers.expected oneOfListedCultOrSuperstitionActs detentionWithOptionalFineOrLightTier = .negated ↔ (oneOfListedCultOrSuperstitionActs = .established ∧ detentionWithOptionalFineOrLightTier = .negated) := by
  cases oneOfListedCultOrSuperstitionActs <;> cases detentionWithOptionalFineOrLightTier <;> decide

theorem art31_cult_and_superstition_disruption_penalty_tiers_gate_undetermined_witness :
    art31CultAndSuperstitionDisruptionPenaltyTiers.expected .undetermined .established = .undetermined := by decide

theorem art31_cult_and_superstition_disruption_penalty_tiers_provision_article : art31CultAndSuperstitionDisruptionPenaltyTiers.provision.article = .ordinary 31 := by decide

theorem art32_radio_interference_penalty_tiers_states :
    art32RadioInterferencePenaltyTiers.expected .established .established .established = .established ∧
    art32RadioInterferencePenaltyTiers.expected .established .established .negated = .negated ∧
    art32RadioInterferencePenaltyTiers.expected .established .established .undetermined = .undetermined := by decide

theorem art32_radio_interference_penalty_tiers_established_iff (violationOfStateRules : FactStatus) (oneOfListedRadioInterferenceActs : FactStatus) (detention5To10OrAggravatedDetention10To15 : FactStatus) :
    art32RadioInterferencePenaltyTiers.expected violationOfStateRules oneOfListedRadioInterferenceActs detention5To10OrAggravatedDetention10To15 = .established ↔ ((violationOfStateRules = .established ∧ oneOfListedRadioInterferenceActs = .established) ∧ detention5To10OrAggravatedDetention10To15 = .established) := by
  cases violationOfStateRules <;> cases oneOfListedRadioInterferenceActs <;> cases detention5To10OrAggravatedDetention10To15 <;> decide

theorem art32_radio_interference_penalty_tiers_negated_iff (violationOfStateRules : FactStatus) (oneOfListedRadioInterferenceActs : FactStatus) (detention5To10OrAggravatedDetention10To15 : FactStatus) :
    art32RadioInterferencePenaltyTiers.expected violationOfStateRules oneOfListedRadioInterferenceActs detention5To10OrAggravatedDetention10To15 = .negated ↔ ((violationOfStateRules = .established ∧ oneOfListedRadioInterferenceActs = .established) ∧ detention5To10OrAggravatedDetention10To15 = .negated) := by
  cases violationOfStateRules <;> cases oneOfListedRadioInterferenceActs <;> cases detention5To10OrAggravatedDetention10To15 <;> decide

theorem art32_radio_interference_penalty_tiers_gate_undetermined_witness :
    art32RadioInterferencePenaltyTiers.expected .established .undetermined .established = .undetermined ∧
    art32RadioInterferencePenaltyTiers.expected .undetermined .established .established = .undetermined ∧
    art32RadioInterferencePenaltyTiers.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art32_radio_interference_penalty_tiers_provision_article : art32RadioInterferencePenaltyTiers.provision.article = .ordinary 32 := by decide

theorem art33_computer_system_interference_penalty_tiers_states :
    art33ComputerSystemInterferencePenaltyTiers.expected .established .established .established = .established ∧
    art33ComputerSystemInterferencePenaltyTiers.expected .established .established .negated = .negated ∧
    art33ComputerSystemInterferencePenaltyTiers.expected .established .established .undetermined = .undetermined := by decide

theorem art33_computer_system_interference_penalty_tiers_established_iff (oneOfListedComputerSystemActs : FactStatus) (resultingHarm : FactStatus) (detentionUpTo5OrAggravatedTier : FactStatus) :
    art33ComputerSystemInterferencePenaltyTiers.expected oneOfListedComputerSystemActs resultingHarm detentionUpTo5OrAggravatedTier = .established ↔ ((oneOfListedComputerSystemActs = .established ∧ resultingHarm = .established) ∧ detentionUpTo5OrAggravatedTier = .established) := by
  cases oneOfListedComputerSystemActs <;> cases resultingHarm <;> cases detentionUpTo5OrAggravatedTier <;> decide

theorem art33_computer_system_interference_penalty_tiers_negated_iff (oneOfListedComputerSystemActs : FactStatus) (resultingHarm : FactStatus) (detentionUpTo5OrAggravatedTier : FactStatus) :
    art33ComputerSystemInterferencePenaltyTiers.expected oneOfListedComputerSystemActs resultingHarm detentionUpTo5OrAggravatedTier = .negated ↔ ((oneOfListedComputerSystemActs = .established ∧ resultingHarm = .established) ∧ detentionUpTo5OrAggravatedTier = .negated) := by
  cases oneOfListedComputerSystemActs <;> cases resultingHarm <;> cases detentionUpTo5OrAggravatedTier <;> decide

theorem art33_computer_system_interference_penalty_tiers_gate_undetermined_witness :
    art33ComputerSystemInterferencePenaltyTiers.expected .undetermined .established .established = .undetermined ∧
    art33ComputerSystemInterferencePenaltyTiers.expected .established .undetermined .established = .undetermined ∧
    art33ComputerSystemInterferencePenaltyTiers.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art33_computer_system_interference_penalty_tiers_provision_article : art33ComputerSystemInterferencePenaltyTiers.provision.article = .ordinary 33 := by decide

theorem art34_pyramid_scheme_organizer_penalty_tiers_states :
    art34PyramidSchemeOrganizerPenaltyTiers.expected .established .established = .established ∧
    art34PyramidSchemeOrganizerPenaltyTiers.expected .established .negated = .negated ∧
    art34PyramidSchemeOrganizerPenaltyTiers.expected .established .undetermined = .undetermined := by decide

theorem art34_pyramid_scheme_organizer_penalty_tiers_established_iff (organizingOrLeadingPyramidScheme : FactStatus) (detention10To15OrLightTier5To10 : FactStatus) :
    art34PyramidSchemeOrganizerPenaltyTiers.expected organizingOrLeadingPyramidScheme detention10To15OrLightTier5To10 = .established ↔ (organizingOrLeadingPyramidScheme = .established ∧ detention10To15OrLightTier5To10 = .established) := by
  cases organizingOrLeadingPyramidScheme <;> cases detention10To15OrLightTier5To10 <;> decide

theorem art34_pyramid_scheme_organizer_penalty_tiers_negated_iff (organizingOrLeadingPyramidScheme : FactStatus) (detention10To15OrLightTier5To10 : FactStatus) :
    art34PyramidSchemeOrganizerPenaltyTiers.expected organizingOrLeadingPyramidScheme detention10To15OrLightTier5To10 = .negated ↔ (organizingOrLeadingPyramidScheme = .established ∧ detention10To15OrLightTier5To10 = .negated) := by
  cases organizingOrLeadingPyramidScheme <;> cases detention10To15OrLightTier5To10 <;> decide

theorem art34_pyramid_scheme_organizer_penalty_tiers_gate_undetermined_witness :
    art34PyramidSchemeOrganizerPenaltyTiers.expected .undetermined .established = .undetermined := by decide

theorem art34_pyramid_scheme_organizer_penalty_tiers_provision_article : art34PyramidSchemeOrganizerPenaltyTiers.provision.article = .ordinary 34 := by decide

theorem art34_coerced_pyramid_scheme_participation_penalty_tiers_states :
    art34CoercedPyramidSchemeParticipationPenaltyTiers.expected .established .established = .established ∧
    art34CoercedPyramidSchemeParticipationPenaltyTiers.expected .established .negated = .negated ∧
    art34CoercedPyramidSchemeParticipationPenaltyTiers.expected .established .undetermined = .undetermined := by decide

theorem art34_coerced_pyramid_scheme_participation_penalty_tiers_established_iff (coercingOrEnticingOthersIntoPyramidScheme : FactStatus) (detention5To10OrAggravatedTier10To15 : FactStatus) :
    art34CoercedPyramidSchemeParticipationPenaltyTiers.expected coercingOrEnticingOthersIntoPyramidScheme detention5To10OrAggravatedTier10To15 = .established ↔ (coercingOrEnticingOthersIntoPyramidScheme = .established ∧ detention5To10OrAggravatedTier10To15 = .established) := by
  cases coercingOrEnticingOthersIntoPyramidScheme <;> cases detention5To10OrAggravatedTier10To15 <;> decide

theorem art34_coerced_pyramid_scheme_participation_penalty_tiers_negated_iff (coercingOrEnticingOthersIntoPyramidScheme : FactStatus) (detention5To10OrAggravatedTier10To15 : FactStatus) :
    art34CoercedPyramidSchemeParticipationPenaltyTiers.expected coercingOrEnticingOthersIntoPyramidScheme detention5To10OrAggravatedTier10To15 = .negated ↔ (coercingOrEnticingOthersIntoPyramidScheme = .established ∧ detention5To10OrAggravatedTier10To15 = .negated) := by
  cases coercingOrEnticingOthersIntoPyramidScheme <;> cases detention5To10OrAggravatedTier10To15 <;> decide

theorem art34_coerced_pyramid_scheme_participation_penalty_tiers_gate_undetermined_witness :
    art34CoercedPyramidSchemeParticipationPenaltyTiers.expected .undetermined .established = .undetermined := by decide

theorem art34_coerced_pyramid_scheme_participation_penalty_tiers_provision_article : art34CoercedPyramidSchemeParticipationPenaltyTiers.provision.article = .ordinary 34 := by decide

theorem art35_hero_and_martyr_protection_penalty_tiers_states :
    art35HeroAndMartyrProtectionPenaltyTiers.expected .established .established = .established ∧
    art35HeroAndMartyrProtectionPenaltyTiers.expected .established .negated = .negated ∧
    art35HeroAndMartyrProtectionPenaltyTiers.expected .established .undetermined = .undetermined := by decide

theorem art35_hero_and_martyr_protection_penalty_tiers_established_iff (oneOfListedActsContraryToHeroAndMartyrProtection : FactStatus) (detentionOrFineOrAggravatedTier : FactStatus) :
    art35HeroAndMartyrProtectionPenaltyTiers.expected oneOfListedActsContraryToHeroAndMartyrProtection detentionOrFineOrAggravatedTier = .established ↔ (oneOfListedActsContraryToHeroAndMartyrProtection = .established ∧ detentionOrFineOrAggravatedTier = .established) := by
  cases oneOfListedActsContraryToHeroAndMartyrProtection <;> cases detentionOrFineOrAggravatedTier <;> decide

theorem art35_hero_and_martyr_protection_penalty_tiers_negated_iff (oneOfListedActsContraryToHeroAndMartyrProtection : FactStatus) (detentionOrFineOrAggravatedTier : FactStatus) :
    art35HeroAndMartyrProtectionPenaltyTiers.expected oneOfListedActsContraryToHeroAndMartyrProtection detentionOrFineOrAggravatedTier = .negated ↔ (oneOfListedActsContraryToHeroAndMartyrProtection = .established ∧ detentionOrFineOrAggravatedTier = .negated) := by
  cases oneOfListedActsContraryToHeroAndMartyrProtection <;> cases detentionOrFineOrAggravatedTier <;> decide

theorem art35_hero_and_martyr_protection_penalty_tiers_gate_undetermined_witness :
    art35HeroAndMartyrProtectionPenaltyTiers.expected .undetermined .established = .undetermined := by decide

theorem art35_hero_and_martyr_protection_penalty_tiers_provision_article : art35HeroAndMartyrProtectionPenaltyTiers.provision.article = .ordinary 35 := by decide

theorem art36_hazardous_substance_handling_penalty_tiers_states :
    art36HazardousSubstanceHandlingPenaltyTiers.expected .established .established .established = .established ∧
    art36HazardousSubstanceHandlingPenaltyTiers.expected .established .established .negated = .negated ∧
    art36HazardousSubstanceHandlingPenaltyTiers.expected .established .established .undetermined = .undetermined := by decide

theorem art36_hazardous_substance_handling_penalty_tiers_established_iff (violationOfStateRules : FactStatus) (oneOfListedHazardousSubstanceActs : FactStatus) (detention10To15OrLightTier5To10 : FactStatus) :
    art36HazardousSubstanceHandlingPenaltyTiers.expected violationOfStateRules oneOfListedHazardousSubstanceActs detention10To15OrLightTier5To10 = .established ↔ ((violationOfStateRules = .established ∧ oneOfListedHazardousSubstanceActs = .established) ∧ detention10To15OrLightTier5To10 = .established) := by
  cases violationOfStateRules <;> cases oneOfListedHazardousSubstanceActs <;> cases detention10To15OrLightTier5To10 <;> decide

theorem art36_hazardous_substance_handling_penalty_tiers_negated_iff (violationOfStateRules : FactStatus) (oneOfListedHazardousSubstanceActs : FactStatus) (detention10To15OrLightTier5To10 : FactStatus) :
    art36HazardousSubstanceHandlingPenaltyTiers.expected violationOfStateRules oneOfListedHazardousSubstanceActs detention10To15OrLightTier5To10 = .negated ↔ ((violationOfStateRules = .established ∧ oneOfListedHazardousSubstanceActs = .established) ∧ detention10To15OrLightTier5To10 = .negated) := by
  cases violationOfStateRules <;> cases oneOfListedHazardousSubstanceActs <;> cases detention10To15OrLightTier5To10 <;> decide

theorem art36_hazardous_substance_handling_penalty_tiers_gate_undetermined_witness :
    art36HazardousSubstanceHandlingPenaltyTiers.expected .established .undetermined .established = .undetermined ∧
    art36HazardousSubstanceHandlingPenaltyTiers.expected .undetermined .established .established = .undetermined ∧
    art36HazardousSubstanceHandlingPenaltyTiers.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art36_hazardous_substance_handling_penalty_tiers_provision_article : art36HazardousSubstanceHandlingPenaltyTiers.provision.article = .ordinary 36 := by decide

theorem art37_hazardous_substance_loss_reporting_penalty_tiers_states :
    art37HazardousSubstanceLossReportingPenaltyTiers.expected .established .established = .established ∧
    art37HazardousSubstanceLossReportingPenaltyTiers.expected .established .negated = .negated ∧
    art37HazardousSubstanceLossReportingPenaltyTiers.expected .established .undetermined = .undetermined := by decide

theorem art37_hazardous_substance_loss_reporting_penalty_tiers_established_iff (lossOrTheftOfHazardousSubstanceAndFailureToReportAsRequired : FactStatus) (detentionUpTo5OrIntentionalConcealmentTier : FactStatus) :
    art37HazardousSubstanceLossReportingPenaltyTiers.expected lossOrTheftOfHazardousSubstanceAndFailureToReportAsRequired detentionUpTo5OrIntentionalConcealmentTier = .established ↔ (lossOrTheftOfHazardousSubstanceAndFailureToReportAsRequired = .established ∧ detentionUpTo5OrIntentionalConcealmentTier = .established) := by
  cases lossOrTheftOfHazardousSubstanceAndFailureToReportAsRequired <;> cases detentionUpTo5OrIntentionalConcealmentTier <;> decide

theorem art37_hazardous_substance_loss_reporting_penalty_tiers_negated_iff (lossOrTheftOfHazardousSubstanceAndFailureToReportAsRequired : FactStatus) (detentionUpTo5OrIntentionalConcealmentTier : FactStatus) :
    art37HazardousSubstanceLossReportingPenaltyTiers.expected lossOrTheftOfHazardousSubstanceAndFailureToReportAsRequired detentionUpTo5OrIntentionalConcealmentTier = .negated ↔ (lossOrTheftOfHazardousSubstanceAndFailureToReportAsRequired = .established ∧ detentionUpTo5OrIntentionalConcealmentTier = .negated) := by
  cases lossOrTheftOfHazardousSubstanceAndFailureToReportAsRequired <;> cases detentionUpTo5OrIntentionalConcealmentTier <;> decide

theorem art37_hazardous_substance_loss_reporting_penalty_tiers_gate_undetermined_witness :
    art37HazardousSubstanceLossReportingPenaltyTiers.expected .undetermined .established = .undetermined := by decide

theorem art37_hazardous_substance_loss_reporting_penalty_tiers_provision_article : art37HazardousSubstanceLossReportingPenaltyTiers.provision.article = .ordinary 37 := by decide

theorem art38_illegal_carrying_controlled_instruments_penalty_tiers_states :
    art38IllegalCarryingControlledInstrumentsPenaltyTiers.expected .established .established = .established ∧
    art38IllegalCarryingControlledInstrumentsPenaltyTiers.expected .established .negated = .negated ∧
    art38IllegalCarryingControlledInstrumentsPenaltyTiers.expected .established .undetermined = .undetermined := by decide

theorem art38_illegal_carrying_controlled_instruments_penalty_tiers_established_iff (illegalCarryingOfStatePrescribedControlledInstruments : FactStatus) (detentionUpTo5WithOptionalFineOrLightTier : FactStatus) :
    art38IllegalCarryingControlledInstrumentsPenaltyTiers.expected illegalCarryingOfStatePrescribedControlledInstruments detentionUpTo5WithOptionalFineOrLightTier = .established ↔ (illegalCarryingOfStatePrescribedControlledInstruments = .established ∧ detentionUpTo5WithOptionalFineOrLightTier = .established) := by
  cases illegalCarryingOfStatePrescribedControlledInstruments <;> cases detentionUpTo5WithOptionalFineOrLightTier <;> decide

theorem art38_illegal_carrying_controlled_instruments_penalty_tiers_negated_iff (illegalCarryingOfStatePrescribedControlledInstruments : FactStatus) (detentionUpTo5WithOptionalFineOrLightTier : FactStatus) :
    art38IllegalCarryingControlledInstrumentsPenaltyTiers.expected illegalCarryingOfStatePrescribedControlledInstruments detentionUpTo5WithOptionalFineOrLightTier = .negated ↔ (illegalCarryingOfStatePrescribedControlledInstruments = .established ∧ detentionUpTo5WithOptionalFineOrLightTier = .negated) := by
  cases illegalCarryingOfStatePrescribedControlledInstruments <;> cases detentionUpTo5WithOptionalFineOrLightTier <;> decide

theorem art38_illegal_carrying_controlled_instruments_penalty_tiers_gate_undetermined_witness :
    art38IllegalCarryingControlledInstrumentsPenaltyTiers.expected .undetermined .established = .undetermined := by decide

theorem art38_illegal_carrying_controlled_instruments_penalty_tiers_provision_article : art38IllegalCarryingControlledInstrumentsPenaltyTiers.provision.article = .ordinary 38 := by decide

theorem art38_carrying_controlled_instruments_into_public_place_penalty_states :
    art38CarryingControlledInstrumentsIntoPublicPlacePenalty.expected .established .established = .established ∧
    art38CarryingControlledInstrumentsIntoPublicPlacePenalty.expected .established .negated = .negated ∧
    art38CarryingControlledInstrumentsIntoPublicPlacePenalty.expected .established .undetermined = .undetermined := by decide

theorem art38_carrying_controlled_instruments_into_public_place_penalty_established_iff (illegalCarryingIntoPublicPlaceOrPublicTransport : FactStatus) (detention5To10WithOptionalFine : FactStatus) :
    art38CarryingControlledInstrumentsIntoPublicPlacePenalty.expected illegalCarryingIntoPublicPlaceOrPublicTransport detention5To10WithOptionalFine = .established ↔ (illegalCarryingIntoPublicPlaceOrPublicTransport = .established ∧ detention5To10WithOptionalFine = .established) := by
  cases illegalCarryingIntoPublicPlaceOrPublicTransport <;> cases detention5To10WithOptionalFine <;> decide

theorem art38_carrying_controlled_instruments_into_public_place_penalty_negated_iff (illegalCarryingIntoPublicPlaceOrPublicTransport : FactStatus) (detention5To10WithOptionalFine : FactStatus) :
    art38CarryingControlledInstrumentsIntoPublicPlacePenalty.expected illegalCarryingIntoPublicPlaceOrPublicTransport detention5To10WithOptionalFine = .negated ↔ (illegalCarryingIntoPublicPlaceOrPublicTransport = .established ∧ detention5To10WithOptionalFine = .negated) := by
  cases illegalCarryingIntoPublicPlaceOrPublicTransport <;> cases detention5To10WithOptionalFine <;> decide

theorem art38_carrying_controlled_instruments_into_public_place_penalty_gate_undetermined_witness :
    art38CarryingControlledInstrumentsIntoPublicPlacePenalty.expected .undetermined .established = .undetermined := by decide

theorem art38_carrying_controlled_instruments_into_public_place_penalty_provision_article : art38CarryingControlledInstrumentsIntoPublicPlacePenalty.provision.article = .ordinary 38 := by decide

theorem art39_public_facilities_and_border_markers_penalty_tiers_states :
    art39PublicFacilitiesAndBorderMarkersPenaltyTiers.expected .established .established = .established ∧
    art39PublicFacilitiesAndBorderMarkersPenaltyTiers.expected .established .negated = .negated ∧
    art39PublicFacilitiesAndBorderMarkersPenaltyTiers.expected .established .undetermined = .undetermined := by decide

theorem art39_public_facilities_and_border_markers_penalty_tiers_established_iff (oneOfListedPublicFacilityOrBorderMarkerActs : FactStatus) (detention10To15OrLightTierUpTo5 : FactStatus) :
    art39PublicFacilitiesAndBorderMarkersPenaltyTiers.expected oneOfListedPublicFacilityOrBorderMarkerActs detention10To15OrLightTierUpTo5 = .established ↔ (oneOfListedPublicFacilityOrBorderMarkerActs = .established ∧ detention10To15OrLightTierUpTo5 = .established) := by
  cases oneOfListedPublicFacilityOrBorderMarkerActs <;> cases detention10To15OrLightTierUpTo5 <;> decide

theorem art39_public_facilities_and_border_markers_penalty_tiers_negated_iff (oneOfListedPublicFacilityOrBorderMarkerActs : FactStatus) (detention10To15OrLightTierUpTo5 : FactStatus) :
    art39PublicFacilitiesAndBorderMarkersPenaltyTiers.expected oneOfListedPublicFacilityOrBorderMarkerActs detention10To15OrLightTierUpTo5 = .negated ↔ (oneOfListedPublicFacilityOrBorderMarkerActs = .established ∧ detention10To15OrLightTierUpTo5 = .negated) := by
  cases oneOfListedPublicFacilityOrBorderMarkerActs <;> cases detention10To15OrLightTierUpTo5 <;> decide

theorem art39_public_facilities_and_border_markers_penalty_tiers_gate_undetermined_witness :
    art39PublicFacilitiesAndBorderMarkersPenaltyTiers.expected .undetermined .established = .undetermined := by decide

theorem art39_public_facilities_and_border_markers_penalty_tiers_provision_article : art39PublicFacilitiesAndBorderMarkersPenaltyTiers.provision.article = .ordinary 39 := by decide

theorem art40_aviation_facility_tampering_penalty_states :
    art40AviationFacilityTamperingPenalty.expected .established .established = .established ∧
    art40AviationFacilityTamperingPenalty.expected .established .negated = .negated ∧
    art40AviationFacilityTamperingPenalty.expected .established .undetermined = .undetermined := by decide

theorem art40_aviation_facility_tampering_penalty_established_iff (tamperingWithInUseAviationFacilityOrForcingEntryIntoCockpit : FactStatus) (detention10To15 : FactStatus) :
    art40AviationFacilityTamperingPenalty.expected tamperingWithInUseAviationFacilityOrForcingEntryIntoCockpit detention10To15 = .established ↔ (tamperingWithInUseAviationFacilityOrForcingEntryIntoCockpit = .established ∧ detention10To15 = .established) := by
  cases tamperingWithInUseAviationFacilityOrForcingEntryIntoCockpit <;> cases detention10To15 <;> decide

theorem art40_aviation_facility_tampering_penalty_negated_iff (tamperingWithInUseAviationFacilityOrForcingEntryIntoCockpit : FactStatus) (detention10To15 : FactStatus) :
    art40AviationFacilityTamperingPenalty.expected tamperingWithInUseAviationFacilityOrForcingEntryIntoCockpit detention10To15 = .negated ↔ (tamperingWithInUseAviationFacilityOrForcingEntryIntoCockpit = .established ∧ detention10To15 = .negated) := by
  cases tamperingWithInUseAviationFacilityOrForcingEntryIntoCockpit <;> cases detention10To15 <;> decide

theorem art40_aviation_facility_tampering_penalty_gate_undetermined_witness :
    art40AviationFacilityTamperingPenalty.expected .undetermined .established = .undetermined := by decide

theorem art40_aviation_facility_tampering_penalty_provision_article : art40AviationFacilityTamperingPenalty.provision.article = .ordinary 40 := by decide

theorem art40_navigation_interfering_device_on_aircraft_penalty_states :
    art40NavigationInterferingDeviceOnAircraftPenalty.expected .established .established .established = .established ∧
    art40NavigationInterferingDeviceOnAircraftPenalty.expected .established .established .negated = .negated ∧
    art40NavigationInterferingDeviceOnAircraftPenalty.expected .established .established .undetermined = .undetermined := by decide

theorem art40_navigation_interfering_device_on_aircraft_penalty_established_iff (useOfNavigationInterferingDeviceOnInUseAircraft : FactStatus) (notListeningToDissuasion : FactStatus) (detentionUpTo5OrFineUpTo1000 : FactStatus) :
    art40NavigationInterferingDeviceOnAircraftPenalty.expected useOfNavigationInterferingDeviceOnInUseAircraft notListeningToDissuasion detentionUpTo5OrFineUpTo1000 = .established ↔ ((useOfNavigationInterferingDeviceOnInUseAircraft = .established ∧ notListeningToDissuasion = .established) ∧ detentionUpTo5OrFineUpTo1000 = .established) := by
  cases useOfNavigationInterferingDeviceOnInUseAircraft <;> cases notListeningToDissuasion <;> cases detentionUpTo5OrFineUpTo1000 <;> decide

theorem art40_navigation_interfering_device_on_aircraft_penalty_negated_iff (useOfNavigationInterferingDeviceOnInUseAircraft : FactStatus) (notListeningToDissuasion : FactStatus) (detentionUpTo5OrFineUpTo1000 : FactStatus) :
    art40NavigationInterferingDeviceOnAircraftPenalty.expected useOfNavigationInterferingDeviceOnInUseAircraft notListeningToDissuasion detentionUpTo5OrFineUpTo1000 = .negated ↔ ((useOfNavigationInterferingDeviceOnInUseAircraft = .established ∧ notListeningToDissuasion = .established) ∧ detentionUpTo5OrFineUpTo1000 = .negated) := by
  cases useOfNavigationInterferingDeviceOnInUseAircraft <;> cases notListeningToDissuasion <;> cases detentionUpTo5OrFineUpTo1000 <;> decide

theorem art40_navigation_interfering_device_on_aircraft_penalty_gate_undetermined_witness :
    art40NavigationInterferingDeviceOnAircraftPenalty.expected .established .undetermined .established = .undetermined ∧
    art40NavigationInterferingDeviceOnAircraftPenalty.expected .undetermined .established .established = .undetermined ∧
    art40NavigationInterferingDeviceOnAircraftPenalty.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art40_navigation_interfering_device_on_aircraft_penalty_provision_article : art40NavigationInterferingDeviceOnAircraftPenalty.provision.article = .ordinary 40 := by decide

theorem art40_public_transport_interference_penalty_tiers_states :
    art40PublicTransportInterferencePenaltyTiers.expected .established .established = .established ∧
    art40PublicTransportInterferencePenaltyTiers.expected .established .negated = .negated ∧
    art40PublicTransportInterferencePenaltyTiers.expected .established .undetermined = .undetermined := by decide

theorem art40_public_transport_interference_penalty_tiers_established_iff (tamperingOrInterferingWithPublicTransportOperation : FactStatus) (detentionOrFineOrAggravatedTier : FactStatus) :
    art40PublicTransportInterferencePenaltyTiers.expected tamperingOrInterferingWithPublicTransportOperation detentionOrFineOrAggravatedTier = .established ↔ (tamperingOrInterferingWithPublicTransportOperation = .established ∧ detentionOrFineOrAggravatedTier = .established) := by
  cases tamperingOrInterferingWithPublicTransportOperation <;> cases detentionOrFineOrAggravatedTier <;> decide

theorem art40_public_transport_interference_penalty_tiers_negated_iff (tamperingOrInterferingWithPublicTransportOperation : FactStatus) (detentionOrFineOrAggravatedTier : FactStatus) :
    art40PublicTransportInterferencePenaltyTiers.expected tamperingOrInterferingWithPublicTransportOperation detentionOrFineOrAggravatedTier = .negated ↔ (tamperingOrInterferingWithPublicTransportOperation = .established ∧ detentionOrFineOrAggravatedTier = .negated) := by
  cases tamperingOrInterferingWithPublicTransportOperation <;> cases detentionOrFineOrAggravatedTier <;> decide

theorem art40_public_transport_interference_penalty_tiers_gate_undetermined_witness :
    art40PublicTransportInterferencePenaltyTiers.expected .undetermined .established = .undetermined := by decide

theorem art40_public_transport_interference_penalty_tiers_provision_article : art40PublicTransportInterferencePenaltyTiers.provision.article = .ordinary 40 := by decide

theorem art41_rail_and_urban_rail_facility_penalty_tiers_states :
    art41RailAndUrbanRailFacilityPenaltyTiers.expected .established .established = .established ∧
    art41RailAndUrbanRailFacilityPenaltyTiers.expected .established .negated = .negated ∧
    art41RailAndUrbanRailFacilityPenaltyTiers.expected .established .undetermined = .undetermined := by decide

theorem art41_rail_and_urban_rail_facility_penalty_tiers_established_iff (oneOfListedRailOrUrbanRailFacilityActs : FactStatus) (detentionWithOptionalFineOrLightTier : FactStatus) :
    art41RailAndUrbanRailFacilityPenaltyTiers.expected oneOfListedRailOrUrbanRailFacilityActs detentionWithOptionalFineOrLightTier = .established ↔ (oneOfListedRailOrUrbanRailFacilityActs = .established ∧ detentionWithOptionalFineOrLightTier = .established) := by
  cases oneOfListedRailOrUrbanRailFacilityActs <;> cases detentionWithOptionalFineOrLightTier <;> decide

theorem art41_rail_and_urban_rail_facility_penalty_tiers_negated_iff (oneOfListedRailOrUrbanRailFacilityActs : FactStatus) (detentionWithOptionalFineOrLightTier : FactStatus) :
    art41RailAndUrbanRailFacilityPenaltyTiers.expected oneOfListedRailOrUrbanRailFacilityActs detentionWithOptionalFineOrLightTier = .negated ↔ (oneOfListedRailOrUrbanRailFacilityActs = .established ∧ detentionWithOptionalFineOrLightTier = .negated) := by
  cases oneOfListedRailOrUrbanRailFacilityActs <;> cases detentionWithOptionalFineOrLightTier <;> decide

theorem art41_rail_and_urban_rail_facility_penalty_tiers_gate_undetermined_witness :
    art41RailAndUrbanRailFacilityPenaltyTiers.expected .undetermined .established = .undetermined := by decide

theorem art41_rail_and_urban_rail_facility_penalty_tiers_provision_article : art41RailAndUrbanRailFacilityPenaltyTiers.provision.article = .ordinary 41 := by decide

theorem art42_rail_track_trespass_affecting_traffic_safety_penalty_states :
    art42RailTrackTrespassAffectingTrafficSafetyPenalty.expected .established .established = .established ∧
    art42RailTrackTrespassAffectingTrafficSafetyPenalty.expected .established .negated = .negated ∧
    art42RailTrackTrespassAffectingTrafficSafetyPenalty.expected .established .undetermined = .undetermined := by decide

theorem art42_rail_track_trespass_affecting_traffic_safety_penalty_established_iff (trespassOnRailOrUrbanRailTrackAffectingTrafficSafety : FactStatus) (warningOrFineUpTo500 : FactStatus) :
    art42RailTrackTrespassAffectingTrafficSafetyPenalty.expected trespassOnRailOrUrbanRailTrackAffectingTrafficSafety warningOrFineUpTo500 = .established ↔ (trespassOnRailOrUrbanRailTrackAffectingTrafficSafety = .established ∧ warningOrFineUpTo500 = .established) := by
  cases trespassOnRailOrUrbanRailTrackAffectingTrafficSafety <;> cases warningOrFineUpTo500 <;> decide

theorem art42_rail_track_trespass_affecting_traffic_safety_penalty_negated_iff (trespassOnRailOrUrbanRailTrackAffectingTrafficSafety : FactStatus) (warningOrFineUpTo500 : FactStatus) :
    art42RailTrackTrespassAffectingTrafficSafetyPenalty.expected trespassOnRailOrUrbanRailTrackAffectingTrafficSafety warningOrFineUpTo500 = .negated ↔ (trespassOnRailOrUrbanRailTrackAffectingTrafficSafety = .established ∧ warningOrFineUpTo500 = .negated) := by
  cases trespassOnRailOrUrbanRailTrackAffectingTrafficSafety <;> cases warningOrFineUpTo500 <;> decide

theorem art42_rail_track_trespass_affecting_traffic_safety_penalty_gate_undetermined_witness :
    art42RailTrackTrespassAffectingTrafficSafetyPenalty.expected .undetermined .established = .undetermined := by decide

theorem art42_rail_track_trespass_affecting_traffic_safety_penalty_provision_article : art42RailTrackTrespassAffectingTrafficSafetyPenalty.provision.article = .ordinary 42 := by decide

theorem art43_public_safety_hazard_penalty_tiers_states :
    art43PublicSafetyHazardPenaltyTiers.expected .established .established = .established ∧
    art43PublicSafetyHazardPenaltyTiers.expected .established .negated = .negated ∧
    art43PublicSafetyHazardPenaltyTiers.expected .established .undetermined = .undetermined := by decide

theorem art43_public_safety_hazard_penalty_tiers_established_iff (oneOfListedPublicSafetyHazardActs : FactStatus) (detentionOrFineOrAggravatedTier : FactStatus) :
    art43PublicSafetyHazardPenaltyTiers.expected oneOfListedPublicSafetyHazardActs detentionOrFineOrAggravatedTier = .established ↔ (oneOfListedPublicSafetyHazardActs = .established ∧ detentionOrFineOrAggravatedTier = .established) := by
  cases oneOfListedPublicSafetyHazardActs <;> cases detentionOrFineOrAggravatedTier <;> decide

theorem art43_public_safety_hazard_penalty_tiers_negated_iff (oneOfListedPublicSafetyHazardActs : FactStatus) (detentionOrFineOrAggravatedTier : FactStatus) :
    art43PublicSafetyHazardPenaltyTiers.expected oneOfListedPublicSafetyHazardActs detentionOrFineOrAggravatedTier = .negated ↔ (oneOfListedPublicSafetyHazardActs = .established ∧ detentionOrFineOrAggravatedTier = .negated) := by
  cases oneOfListedPublicSafetyHazardActs <;> cases detentionOrFineOrAggravatedTier <;> decide

theorem art43_public_safety_hazard_penalty_tiers_gate_undetermined_witness :
    art43PublicSafetyHazardPenaltyTiers.expected .undetermined .established = .undetermined := by decide

theorem art43_public_safety_hazard_penalty_tiers_provision_article : art43PublicSafetyHazardPenaltyTiers.provision.article = .ordinary 43 := by decide

theorem art44_large_event_safety_order_and_penalty_tiers_states :
    art44LargeEventSafetyOrderAndPenaltyTiers.expected .established .established = .established ∧
    art44LargeEventSafetyOrderAndPenaltyTiers.expected .established .negated = .negated ∧
    art44LargeEventSafetyOrderAndPenaltyTiers.expected .established .undetermined = .undetermined := by decide

theorem art44_large_event_safety_order_and_penalty_tiers_established_iff (largeEventSafetyDangerAndRefusalOrInabilityToCorrectAfterPoliceOrder : FactStatus) (stopAndEvacuationPlusPenaltyTiers : FactStatus) :
    art44LargeEventSafetyOrderAndPenaltyTiers.expected largeEventSafetyDangerAndRefusalOrInabilityToCorrectAfterPoliceOrder stopAndEvacuationPlusPenaltyTiers = .established ↔ (largeEventSafetyDangerAndRefusalOrInabilityToCorrectAfterPoliceOrder = .established ∧ stopAndEvacuationPlusPenaltyTiers = .established) := by
  cases largeEventSafetyDangerAndRefusalOrInabilityToCorrectAfterPoliceOrder <;> cases stopAndEvacuationPlusPenaltyTiers <;> decide

theorem art44_large_event_safety_order_and_penalty_tiers_negated_iff (largeEventSafetyDangerAndRefusalOrInabilityToCorrectAfterPoliceOrder : FactStatus) (stopAndEvacuationPlusPenaltyTiers : FactStatus) :
    art44LargeEventSafetyOrderAndPenaltyTiers.expected largeEventSafetyDangerAndRefusalOrInabilityToCorrectAfterPoliceOrder stopAndEvacuationPlusPenaltyTiers = .negated ↔ (largeEventSafetyDangerAndRefusalOrInabilityToCorrectAfterPoliceOrder = .established ∧ stopAndEvacuationPlusPenaltyTiers = .negated) := by
  cases largeEventSafetyDangerAndRefusalOrInabilityToCorrectAfterPoliceOrder <;> cases stopAndEvacuationPlusPenaltyTiers <;> decide

theorem art44_large_event_safety_order_and_penalty_tiers_gate_undetermined_witness :
    art44LargeEventSafetyOrderAndPenaltyTiers.expected .undetermined .established = .undetermined := by decide

theorem art44_large_event_safety_order_and_penalty_tiers_provision_article : art44LargeEventSafetyOrderAndPenaltyTiers.provision.article = .ordinary 44 := by decide

theorem art45_public_venue_safety_non_correction_penalty_tiers_states :
    art45PublicVenueSafetyNonCorrectionPenaltyTiers.expected .established .established = .established ∧
    art45PublicVenueSafetyNonCorrectionPenaltyTiers.expected .established .negated = .negated ∧
    art45PublicVenueSafetyNonCorrectionPenaltyTiers.expected .established .undetermined = .undetermined := by decide

theorem art45_public_venue_safety_non_correction_penalty_tiers_established_iff (publicVenueSafetyDangerAndRefusalToCorrectAfterPoliceOrder : FactStatus) (detentionUpTo5OrAggravatedTier5To10 : FactStatus) :
    art45PublicVenueSafetyNonCorrectionPenaltyTiers.expected publicVenueSafetyDangerAndRefusalToCorrectAfterPoliceOrder detentionUpTo5OrAggravatedTier5To10 = .established ↔ (publicVenueSafetyDangerAndRefusalToCorrectAfterPoliceOrder = .established ∧ detentionUpTo5OrAggravatedTier5To10 = .established) := by
  cases publicVenueSafetyDangerAndRefusalToCorrectAfterPoliceOrder <;> cases detentionUpTo5OrAggravatedTier5To10 <;> decide

theorem art45_public_venue_safety_non_correction_penalty_tiers_negated_iff (publicVenueSafetyDangerAndRefusalToCorrectAfterPoliceOrder : FactStatus) (detentionUpTo5OrAggravatedTier5To10 : FactStatus) :
    art45PublicVenueSafetyNonCorrectionPenaltyTiers.expected publicVenueSafetyDangerAndRefusalToCorrectAfterPoliceOrder detentionUpTo5OrAggravatedTier5To10 = .negated ↔ (publicVenueSafetyDangerAndRefusalToCorrectAfterPoliceOrder = .established ∧ detentionUpTo5OrAggravatedTier5To10 = .negated) := by
  cases publicVenueSafetyDangerAndRefusalToCorrectAfterPoliceOrder <;> cases detentionUpTo5OrAggravatedTier5To10 <;> decide

theorem art45_public_venue_safety_non_correction_penalty_tiers_gate_undetermined_witness :
    art45PublicVenueSafetyNonCorrectionPenaltyTiers.expected .undetermined .established = .undetermined := by decide

theorem art45_public_venue_safety_non_correction_penalty_tiers_provision_article : art45PublicVenueSafetyNonCorrectionPenaltyTiers.provision.article = .ordinary 45 := by decide

theorem art46_flight_airspace_violation_penalty_states :
    art46FlightAirspaceViolationPenalty.expected .established .established = .established ∧
    art46FlightAirspaceViolationPenalty.expected .established .negated = .negated ∧
    art46FlightAirspaceViolationPenalty.expected .established .undetermined = .undetermined := by decide

theorem art46_flight_airspace_violation_penalty_established_iff (violationOfFlightAirspaceRulesAndFlyingOrReleasingObjectsWithAggravatedCircumstances : FactStatus) (detention5To10 : FactStatus) :
    art46FlightAirspaceViolationPenalty.expected violationOfFlightAirspaceRulesAndFlyingOrReleasingObjectsWithAggravatedCircumstances detention5To10 = .established ↔ (violationOfFlightAirspaceRulesAndFlyingOrReleasingObjectsWithAggravatedCircumstances = .established ∧ detention5To10 = .established) := by
  cases violationOfFlightAirspaceRulesAndFlyingOrReleasingObjectsWithAggravatedCircumstances <;> cases detention5To10 <;> decide

theorem art46_flight_airspace_violation_penalty_negated_iff (violationOfFlightAirspaceRulesAndFlyingOrReleasingObjectsWithAggravatedCircumstances : FactStatus) (detention5To10 : FactStatus) :
    art46FlightAirspaceViolationPenalty.expected violationOfFlightAirspaceRulesAndFlyingOrReleasingObjectsWithAggravatedCircumstances detention5To10 = .negated ↔ (violationOfFlightAirspaceRulesAndFlyingOrReleasingObjectsWithAggravatedCircumstances = .established ∧ detention5To10 = .negated) := by
  cases violationOfFlightAirspaceRulesAndFlyingOrReleasingObjectsWithAggravatedCircumstances <;> cases detention5To10 <;> decide

theorem art46_flight_airspace_violation_penalty_gate_undetermined_witness :
    art46FlightAirspaceViolationPenalty.expected .undetermined .established = .undetermined := by decide

theorem art46_flight_airspace_violation_penalty_provision_article : art46FlightAirspaceViolationPenalty.provision.article = .ordinary 46 := by decide

theorem art46_cross_border_unmanned_object_flight_penalty_states :
    art46CrossBorderUnmannedObjectFlightPenalty.expected .established .established = .established ∧
    art46CrossBorderUnmannedObjectFlightPenalty.expected .established .negated = .negated ∧
    art46CrossBorderUnmannedObjectFlightPenalty.expected .established .undetermined = .undetermined := by decide

theorem art46_cross_border_unmanned_object_flight_penalty_established_iff (flyingOrReleasingPrecedingParagraphObjectsAcrossNationalBorderIllegally : FactStatus) (detention10To15 : FactStatus) :
    art46CrossBorderUnmannedObjectFlightPenalty.expected flyingOrReleasingPrecedingParagraphObjectsAcrossNationalBorderIllegally detention10To15 = .established ↔ (flyingOrReleasingPrecedingParagraphObjectsAcrossNationalBorderIllegally = .established ∧ detention10To15 = .established) := by
  cases flyingOrReleasingPrecedingParagraphObjectsAcrossNationalBorderIllegally <;> cases detention10To15 <;> decide

theorem art46_cross_border_unmanned_object_flight_penalty_negated_iff (flyingOrReleasingPrecedingParagraphObjectsAcrossNationalBorderIllegally : FactStatus) (detention10To15 : FactStatus) :
    art46CrossBorderUnmannedObjectFlightPenalty.expected flyingOrReleasingPrecedingParagraphObjectsAcrossNationalBorderIllegally detention10To15 = .negated ↔ (flyingOrReleasingPrecedingParagraphObjectsAcrossNationalBorderIllegally = .established ∧ detention10To15 = .negated) := by
  cases flyingOrReleasingPrecedingParagraphObjectsAcrossNationalBorderIllegally <;> cases detention10To15 <;> decide

theorem art46_cross_border_unmanned_object_flight_penalty_gate_undetermined_witness :
    art46CrossBorderUnmannedObjectFlightPenalty.expected .undetermined .established = .undetermined := by decide

theorem art46_cross_border_unmanned_object_flight_penalty_provision_article : art46CrossBorderUnmannedObjectFlightPenalty.provision.article = .ordinary 46 := by decide

end CnLaw.Semantics.Administrative.PublicSecurityPenalty.PublicOrderAndPublicSafetyPenalties
