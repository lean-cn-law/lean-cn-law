import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国会计法 — 会计监督（第26—31条）

1985-01-21 第六届全国人大常委会第九次会议通过，历经 1993、1999、2017、2024
四次修正；现行文本为 2024-06-28 第十四届全国人大常委会第十次会议《关于修改
〈中华人民共和国会计法〉的决定》第三次修正（主席令第二十八号），2024-07-01
施行，全法 51 条。第三章「会计监督」第26—31条。

原文逐字核对财政部会计司官方全文（kjs.mof.gov.cn，2024 年修正版）与全国人大
法律法规库 PDF（wb.flk.npc.gov.cn）第三章第26—31条，并与仓库固定镜像的逐条
规范层（CnLawNational.N.Economic.S004，Layer-1 骨架与 Layer-2 霍菲尔德规范层，
施行日 2024-07-01，锚点 lexifina/china-law@8cfb75cfc5）双向一致。

版本条号陷阱（已排除）：2017 修正旧版中「单位负责人应当保证会计机构、
会计人员依法履行职责」为第28条、「有权拒绝办理或者按照职权予以纠正」亦在第28条、
「有权检举」为第30条；2024 修正后因总则新增第2条、会计核算新增条款，本章条款
整体前移——保证/拒绝为第26条、检举为第28条。本专题一律采用 2024 修正版条号，
与现行镜像一致，不混用旧版条号。

本专题只核第26—31条共六条：
第26条单位负责人保证义务与禁止授意指使强令、会计机构拒绝纠正权；
第27条账实不符的有权处理/无权处理分流；第28条检举权与保密禁止；
第29条须经审计单位的如实提供义务、禁止要求不实报告、财政监督权；
第30条财政部门监督授权与重大违法嫌疑查询权、有关单位配合义务；
第31条各部门监督检查职责与检查结论互认（避免重复查账）。

已登记的会计法第36条（会计人员资格，market-duties.json）与在审贡献 PR #2284
（覆盖第11、12、14、15、20、21、22、25、35、36、38、40、41、42条的核算链条、
内部监督与罚则）所涉条款，与本专题第26—31条区间不重叠，不重证；同法不同条款
可并存，登记分片支持同一 law_id 多分片。

反隐藏冲突处理（严守 No-Hiding Rule）：
1. 第26条第1款「应当保证」为羁束义务、「不得授意、指使、强令」为禁止，分列建模；
   禁止以「被禁止事实（授意/指使/强令违法办理）成立」为触发，事实未定时保持未定，
   不臆断禁止成立，也不静默当作义务违反。
2. 第26条第2款「有权拒绝办理或者按照职权予以纠正」为相同主体（会计机构、
   会计人员）的裁量授权，非羁束义务；单位负责人（义务/禁止主体）与会计机构
   （权利主体）分列，术语相对性不共享单一全局谓词。
3. 第27条账实不符按「有权自行处理」/「无权处理」两种情形分流：前者应及时处理，
   后者应立即报告；用嵌套 match 门控表达——权限状态未核定时保持未定，不越级
   假定任一路径（《会计法》第27条仅就这两种封闭情形设定义务）。
4. 第28条「有权检举」为任何单位和个人的裁量授权；收到检举的部门按「有权处理」/
   「无权处理」分流为及时处理/及时移送，门控未定保持未定；「应当为检举人保密、
   不得将姓名和材料转给被检举方」为羁束义务+禁止对偶，禁止以「转给被检举方」
   这一被禁止事实成立为触发。
5. 第29条如实提供义务以「依法须经注册会计师审计」且「已受委托」两项合取为条件
   （negated 主导、fail-closed）；「不得以任何方式要求或示意出具不实或不当报告」
   为禁止（以被禁止事实成立为触发）；「财政部门有权监督」为授权，与义务/禁止分列。镜像引文省略
   「有关法律、行政法规规定，」前缀，仅用镜像真实子串，前缀含于 scopeNote
   与 externalFacts，不伪造引文字句。
6. 第30条财政部门四项监督为授权（明列情形，属授权范围而非对未列事项的禁止）；
   「发现重大违法嫌疑时」的金融机构查询权以「对第（二）项实施监督」且
   「发现重大违法嫌疑」合取为必要条件（fail-closed）；「有关单位和金融机构
   应当给予支持」为羁束义务，触发事实由外部核定。
7. 第31条各部门依职责监督检查并出具结论为授权；「检查结论能够满足其他部门
   履职需要」时其他部门应当加以利用、避免重复查账为羁束义务，以「结论已作出」
   且「能够满足需要」合取为条件（negated 主导、fail-closed）。

三值语义一律复用 Organization.FactStatus 强克莱尼：
negated 主导 and、established 主导 or、not 保持 undetermined；
范围外返回未定（undetermined），不得编码为禁止或义务否定。
「可以」为裁量授权、「应当」为羁束义务、「不得」为禁止，三者分列建模；
许可/审批/权限作必要条件一律 fail-closed；开放列举不臆断穷尽；
主体、权限状态、违法嫌疑、委托关系、结论满足需要等由外部核定，
模型只计算规范效果，不臆断事实。
-/

namespace CnLaw.Semantics.Economic.Accounting.Supervision
open CnLaw CnLaw.Organization

-- ============ 第26条 单位负责人义务/禁止 与 会计机构拒绝权 ============

@[legal_source] def srcArt26p1Guarantee : LawSource.SourceText where
  provision := ⟨.registered "cn_05_004", "2024-07-01", 26, "1"⟩
  quotation := "单位负责人应当保证会计机构、会计人员依法履行职责"

@[legal_source] def srcArt26p1Ban : LawSource.SourceText where
  provision := ⟨.registered "cn_05_004", "2024-07-01", 26, "1"⟩
  quotation := "不得授意、指使、强令会计机构、会计人员违法办理会计事项。"

/-- 第26条第1款前段：单位负责人应当保证会计机构、会计人员依法履行职责（羁束义务）。
义务成立为恒真规范，是否被违反（未保证）由外部核定，模型只给出义务本身。 -/
@[legal_model] def guaranteeDuty : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt26p1Guarantee
     methods := [.literal]
     conclusion := "单位负责人负有保证会计机构、会计人员依法履行职责的羁束义务。"
     scopeNote := "本模型给出义务规范本身（恒 established）；义务是否实际被违反由外部核定，未核定时不编码为违反；保证义务主体限于单位负责人，不与会计机构的拒绝权共享谓词。"
     externalFacts := ["单位负责人是否实际保证会计机构、会计人员依法履行职责"] },
   fun _ => .established⟩

theorem guaranteeDuty_always_established (a : FactStatus) :
    guaranteeDuty.expected a = .established := by rfl

theorem guaranteeDuty_unknown_not_violation :
    guaranteeDuty.expected .undetermined = .established := by rfl

@[legal_source] def srcArt26p2Right : LawSource.SourceText where
  provision := ⟨.registered "cn_05_004", "2024-07-01", 26, "2"⟩
  quotation := "会计机构、会计人员对违反本法和国家统一的会计制度规定的会计事项，有权拒绝办理或者按照职权予以纠正。"

/-- 第26条第1款后段：不得授意、指使、强令会计机构、会计人员违法办理会计事项（禁止）。
以「被禁止事实（授意/指使/强令违法办理）成立」为触发给出禁止是否成立。 -/
@[legal_model] def instigationBarred : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt26p1Ban
     methods := [.literal]
     supporting := [⟨srcArt26p1Guarantee, .companionNorm,
       "同一款前段为单位负责人的保证义务，后段为禁止性规范，二者分列；义务主体与禁止主体均为单位负责人。"⟩]
     conclusion := "单位负责人不得授意、指使、强令会计机构、会计人员违法办理会计事项；以违法办理的授意/指使/强令事实为禁止触发。"
     scopeNote := "以被禁止事实（授意/指使/强令违法办理）成立为触发：该事实 established 时禁止成立、negated 时禁止不成立；是否发生由外部核定，未核定时保持未定，不臆断禁止成立；与第26条第2款会计机构拒绝权主体相对，术语相对性不共享谓词。"
     externalFacts := ["是否存在授意、指使、强令会计机构、会计人员违法办理会计事项的事实"] },
   fun instigated => instigated⟩

theorem instigationBarred_established_iff (a : FactStatus) :
    instigationBarred.expected a = .established ↔ a = .established := by
  cases a <;> decide

theorem instigationBarred_unknown_stays :
    instigationBarred.expected .undetermined = .undetermined := by decide

theorem instigationBarred_no_instigation_not_barred :
    instigationBarred.expected .negated = .negated := by decide

/-- 第26条第2款：会计机构、会计人员对违法会计事项有权拒绝办理或按职权予以纠正（裁量授权）。 -/
@[legal_model] def refusalCorrectionRight : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt26p2Right
     methods := [.literal]
     supporting := [⟨srcArt26p1Ban, .companionNorm,
       "第26条第1款禁止单位负责人授意指使强令；第2款赋予会计机构拒绝/纠正权，主体相对、规范性质不同（禁止 vs 授权），分列不共享谓词。"⟩]
     conclusion := "会计机构、会计人员对违反本法和国家统一会计制度规定的会计事项，有权拒绝办理或者按照职权予以纠正。"
     scopeNote := "『有权』为裁量授权而非羁束义务；本模型给出授权是否成立（以违法会计事项事实为触发），事实未定时保持未定；拒绝办理与按职权纠正是两种可选行使方式（择一），本模型不强制行使，也不编码为义务违反；主体为会计机构、会计人员，与单位负责人义务/禁止分列。"
     externalFacts := ["是否存在违反本法和国家统一会计制度规定的会计事项"] },
   fun unlawfulMatter => unlawfulMatter⟩

theorem refusalCorrectionRight_identity (a : FactStatus) :
    refusalCorrectionRight.expected a = a := by rfl

theorem refusalCorrectionRight_unknown_not_excluded :
    refusalCorrectionRight.expected .undetermined = .undetermined := by decide

-- ============ 第27条 账实不符的权限分流 ============

@[legal_source] def srcArt27 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_004", "2024-07-01", 27, "1"⟩
  quotation := "无权处理的，应当立即向单位负责人报告，请求查明原因，作出处理。"

@[legal_source] def srcArt27SelfHandle : LawSource.SourceText where
  provision := ⟨.registered "cn_05_004", "2024-07-01", 27, "1"⟩
  quotation := "按照国家统一的会计制度的规定有权自行处理的，应当及时处理"

/-- 第27条：发现账实不符后按「有权自行处理」/「无权处理」分流。
本模型把权限状态作为输入：established=有权自行处理（应及时处理），
negated=无权处理（应立即报告），undetermined=权限未核定→保持未定不越级。 -/
@[legal_model] def discrepancyHandling : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt27
     methods := [.literal, .systematic]
     supporting := [⟨srcArt27SelfHandle, .relatedProvision,
       "第27条前半段为有权自行处理时应及时处理，后半段为无权处理时应立即报告；两支对立分流，同条并列。"⟩]
     conclusion := "账实不符时，有权自行处理的应当及时处理，无权处理的应当立即向单位负责人报告；两种情形互斥分流。"
     scopeNote := "输入为是否已核定『有权自行处理』：established→及时处理路径成立，negated→立即报告路径成立，undetermined→保持未定、不越级假定任一路径。『及时』『立即』为未量化期间，不由模型填充具体天数；发现账实不符的事实与权限状态均由外部核定。"
     externalFacts := ["是否发现会计账簿记录与实物、款项及有关资料不相符", "是否按国家统一会计制度规定有权自行处理"] },
   fun selfHandle =>
     match selfHandle with
     | .established => .established
     | .negated => .established
     | .undetermined => .undetermined⟩

theorem discrepancyHandling_self_handle_established (a : FactStatus) :
    discrepancyHandling.expected .established = .established := by decide

theorem discrepancyHandling_no_authority_established :
    discrepancyHandling.expected .negated = .established := by decide

theorem discrepancyHandling_unknown_blocks :
    discrepancyHandling.expected .undetermined = .undetermined := by decide

-- ============ 第28条 检举权、检举处理分流与保密禁止 ============

@[legal_source] def srcArt28ReportRight : LawSource.SourceText where
  provision := ⟨.registered "cn_05_004", "2024-07-01", 28, "1"⟩
  quotation := "任何单位和个人对违反本法和国家统一的会计制度规定的行为，有权检举。"

@[legal_source] def srcArt28Handle : LawSource.SourceText where
  provision := ⟨.registered "cn_05_004", "2024-07-01", 28, "1"⟩
  quotation := "收到检举的部门有权处理的，应当依法按照职责分工及时处理"

@[legal_source] def srcArt28Transfer : LawSource.SourceText where
  provision := ⟨.registered "cn_05_004", "2024-07-01", 28, "1"⟩
  quotation := "无权处理的，应当及时移送有权处理的部门处理。"

@[legal_source] def srcArt28Confidentiality : LawSource.SourceText where
  provision := ⟨.registered "cn_05_004", "2024-07-01", 28, "1"⟩
  quotation := "收到检举的部门、负责处理的部门应当为检举人保密，不得将检举人姓名和检举材料转给被检举单位和被检举人个人。"

/-- 第28条第1句：任何单位和个人有权检举（裁量授权）。 -/
@[legal_model] def reportingRight : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt28ReportRight
     methods := [.literal]
     conclusion := "任何单位和个人对违反本法和国家统一会计制度规定的行为，有权检举。"
     scopeNote := "『有权检举』为裁量授权而非羁束义务；本模型给出授权是否以违法事实成立为触发，事实未定时保持未定，不编码为义务；不强制检举。"
     externalFacts := ["是否存在违反本法和国家统一会计制度规定的行为"] },
   fun unlawful => unlawful⟩

theorem reportingRight_identity (a : FactStatus) :
    reportingRight.expected a = a := by rfl

theorem reportingRight_unknown_not_excluded :
    reportingRight.expected .undetermined = .undetermined := by decide

/-- 第28条第2、3句：收到检举的部门按有权处理/无权处理分流（及时处理/及时移送）。 -/
@[legal_model] def reportHandling : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt28Handle
     methods := [.literal, .systematic]
     supporting := [⟨srcArt28Transfer, .relatedProvision,
       "有权处理时及时处理、无权处理时及时移送；同条两支对偶分流。"⟩]
     conclusion := "收到检举的部门有权处理的应当依法及时处理，无权处理的应当及时移送有权处理的部门。"
     scopeNote := "输入为是否已核定『有权处理』：established→及时处理路径成立，negated→移送路径成立，undetermined→保持未定不越级假定任一路径；『及时』为未量化期间不填充天数；是否收到检举与权限状态由外部核定。"
     externalFacts := ["是否收到检举", "收到检举的部门是否有权处理"] },
   fun hasAuthority =>
     match hasAuthority with
     | .established => .established
     | .negated => .established
     | .undetermined => .undetermined⟩

theorem reportHandling_authorized_established :
    reportHandling.expected .established = .established := by decide

theorem reportHandling_no_authority_established :
    reportHandling.expected .negated = .established := by decide

theorem reportHandling_unknown_blocks :
    reportHandling.expected .undetermined = .undetermined := by decide

/-- 第28条第4句：为检举人保密（羁束义务）与不得转交被检举方（禁止）对偶。 -/
@[legal_model] def informationDisclosureBarred : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt28Confidentiality
     methods := [.literal]
     conclusion := "收到检举的部门、负责处理的部门应当为检举人保密，不得将检举人姓名和检举材料转给被检举单位和被检举人个人。"
     scopeNote := "保密为羁束义务、不得转交为禁止；本模型给出禁止是否成立，以被禁止事实（已转给被检举单位或个人）成立为触发：该事实 established 时禁止成立、negated 时不成立。是否实际转交由外部核定，未核定时保持未定，不臆断禁止成立；义务与禁止分列，本模型只承载禁止一支。"
     externalFacts := ["是否将检举人姓名和检举材料转给被检举单位或被检举人个人"] },
   fun disclosed => disclosed⟩

theorem informationDisclosureBarred_established_iff (a : FactStatus) :
    informationDisclosureBarred.expected a = .established ↔ a = .established := by
  cases a <;> decide

theorem informationDisclosureBarred_unknown_stays :
    informationDisclosureBarred.expected .undetermined = .undetermined := by decide

-- ============ 第29条 审计配合义务、禁止要求不实报告、财政监督权 ============

@[legal_source] def srcArt29p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_004", "2024-07-01", 29, "1"⟩
  quotation := "须经注册会计师进行审计的单位，应当向受委托的会计师事务所如实提供会计凭证、会计账簿、财务会计报告和其他会计资料以及有关情况。"

@[legal_source] def srcArt29p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_004", "2024-07-01", 29, "2"⟩
  quotation := "任何单位或者个人不得以任何方式要求或者示意注册会计师及其所在的会计师事务所出具不实或者不当的审计报告。"

@[legal_source] def srcArt29p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_004", "2024-07-01", 29, "3"⟩
  quotation := "财政部门有权对会计师事务所出具审计报告的程序和内容进行监督。"

/-- 第29条第1款：如实提供义务以「依法须经注册会计师审计」且「已受委托」合取为条件。 -/
@[legal_model] def auditProvideDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt29p1
     methods := [.literal, .systematic]
     conclusion := "依法须经注册会计师审计的单位，应当向受委托的会计师事务所如实提供会计凭证、会计账簿、财务会计报告和其他会计资料以及有关情况。"
     scopeNote := "镜像 quotation 省略「有关法律、行政法规规定，」前缀，仅用镜像真实子串；该前缀与「须经审计」由外部核定并记于 externalFacts，不伪造引文。两项合取（依法须经审计、已受委托），negated 主导、fail-closed：任一明确不成立时本条提供义务不适用（非义务否定），未定时保持未定。"
     externalFacts := ["有关法律、行政法规是否规定须经注册会计师审计", "是否已受委托的会计师事务所"] },
   fun statutorilyAudited engaged => statutorilyAudited.and engaged⟩

theorem auditProvideDuty_established_iff (a b : FactStatus) :
    auditProvideDuty.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem auditProvideDuty_negated_dominates (a b : FactStatus) :
    auditProvideDuty.expected .negated b = .negated ∧
      auditProvideDuty.expected a .negated = .negated := by
  cases a <;> cases b <;> decide

theorem auditProvideDuty_both_undetermined :
    auditProvideDuty.expected .undetermined .undetermined = .undetermined := by decide

/-- 第29条第2款：不得以任何方式要求或示意出具不实/不当审计报告（禁止）。 -/
@[legal_model] def falseReportRequestBarred : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt29p2
     methods := [.literal]
     conclusion := "任何单位或者个人不得以任何方式要求或者示意注册会计师及其会计师事务所出具不实或者不当的审计报告。"
     scopeNote := "本模型给出禁止是否成立，以被禁止事实（已要求或示意出具不实/不当报告）成立为触发：该事实 established 时禁止成立、negated 时不成立；是否实际要求或示意由外部核定，未核定时保持未定，不臆断禁止成立；『任何方式』为开放列举，不枚举穷尽。"
     externalFacts := ["是否存在要求或示意出具不实或不当审计报告的行为"] },
   fun requested => requested⟩

theorem falseReportRequestBarred_established_iff (a : FactStatus) :
    falseReportRequestBarred.expected a = .established ↔ a = .established := by
  cases a <;> decide

theorem falseReportRequestBarred_unknown_stays :
    falseReportRequestBarred.expected .undetermined = .undetermined := by decide

/-- 第29条第3款：财政部门有权对会计师事务所审计报告的程序和内容进行监督（授权）。 -/
@[legal_model] def auditSupervisionPower : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt29p3
     methods := [.literal]
     conclusion := "财政部门有权对会计师事务所出具审计报告的程序和内容进行监督。"
     scopeNote := "『有权』为授权，恒 established；与禁止/义务分列；监督对象限于会计师事务所出具审计报告的程序和内容，不扩张到范围外事项。"
     externalFacts := [] },
   fun _ => .established⟩

theorem auditSupervisionPower_always_established (a : FactStatus) :
    auditSupervisionPower.expected a = .established := by rfl

-- ============ 第30条 财政监督授权、重大违法嫌疑查询权、配合义务 ============

@[legal_source] def srcArt30p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_004", "2024-07-01", 30, "1"⟩
  quotation := "财政部门对各单位的下列情况实施监督："

@[legal_source] def srcArt30p2Query : LawSource.SourceText where
  provision := ⟨.registered "cn_05_004", "2024-07-01", 30, "2"⟩
  quotation := "国务院财政部门及其派出机构可以向与被监督单位有经济业务往来的单位和被监督单位开立账户的金融机构查询有关情况"

@[legal_source] def srcArt30p2Support : LawSource.SourceText where
  provision := ⟨.registered "cn_05_004", "2024-07-01", 30, "2"⟩
  quotation := "有关单位和金融机构应当给予支持。"

/-- 第30条第1款：财政部门对各单位四项情况实施监督（授权；明列四项属授权范围）。 -/
@[legal_model] def fiscalSupervisionScope : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt30p1
     methods := [.literal]
     conclusion := "财政部门有权对各单位的会计账簿设置、会计资料真实完整、会计核算合规、会计人员专业能力等四项情况实施监督。"
     scopeNote := "镜像引文止于引导句『实施监督：』，四项列举记于本结论并按官方全文核对，不伪造引文字句；四项为授权范围的明列，不编码为对未列事项的禁止；本模型给出授权恒 established。"
     externalFacts := [] },
   fun _ => .established⟩

theorem fiscalSupervisionScope_always_established (a : FactStatus) :
    fiscalSupervisionScope.expected a = .established := by rfl

/-- 第30条第2款：金融机构查询权以「对第（二）项监督」且「发现重大违法嫌疑」合取为必要条件。 -/
@[legal_model] def financialInquiryPower : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt30p2Query
     methods := [.literal, .systematic]
     supporting := [⟨srcArt30p1, .relatedProvision,
       "查询权限于对第（二）项（会计资料是否真实、完整）实施监督时发现重大违法嫌疑的情形，与第1款监督事项关联。"⟩]
     conclusion := "在对会计资料是否真实完整实施监督、发现重大违法嫌疑时，国务院财政部门及其派出机构可以向有关单位和金融机构查询有关情况。"
     scopeNote := "两项合取（对第（二）项实施监督、发现重大违法嫌疑）为查询授权的必要条件，negated 主导、fail-closed：任一明确不成立时本条查询授权不成立，未定时保持未定；『重大违法嫌疑』为开放概念由外部核定，不臆断。"
     externalFacts := ["是否对第（二）项（会计资料真实完整）实施监督", "是否发现重大违法嫌疑"] },
   fun onItemTwo seriousSuspect => onItemTwo.and seriousSuspect⟩

theorem financialInquiryPower_established_iff (a b : FactStatus) :
    financialInquiryPower.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem financialInquiryPower_negated_dominates (a b : FactStatus) :
    financialInquiryPower.expected .negated b = .negated ∧
      financialInquiryPower.expected a .negated = .negated := by
  cases a <;> cases b <;> decide

theorem financialInquiryPower_both_undetermined :
    financialInquiryPower.expected .undetermined .undetermined = .undetermined := by decide

/-- 第30条第2款末句：有关单位和金融机构应当给予支持（羁束义务，触发事实外部核定）。 -/
@[legal_model] def inquirySupportDuty : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt30p2Support
     methods := [.literal]
     conclusion := "国务院财政部门及其派出机构依法查询有关情况时，有关单位和金融机构应当给予支持。"
     scopeNote := "义务以『依法实施查询』为触发事实，由外部核定；模型给出义务是否成立，事实未定时保持未定，不编码为义务违反；义务主体为有关单位和金融机构，与财政部门查询权分列（术语相对性）。"
     externalFacts := ["国务院财政部门及其派出机构是否依法查询有关情况"] },
   fun lawfulInquiry => lawfulInquiry⟩

theorem inquirySupportDuty_identity (a : FactStatus) :
    inquirySupportDuty.expected a = a := by rfl

theorem inquirySupportDuty_unknown_not_violation :
    inquirySupportDuty.expected .undetermined = .undetermined := by decide

-- ============ 第31条 部门检查职责与检查结论互认 ============

@[legal_source] def srcArt31p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_004", "2024-07-01", 31, "1"⟩
  quotation := "财政、审计、税务、金融管理等部门应当依照有关法律、行政法规规定的职责，对有关单位的会计资料实施监督检查，并出具检查结论。"

@[legal_source] def srcArt31p2Cooperate : LawSource.SourceText where
  provision := ⟨.registered "cn_05_004", "2024-07-01", 31, "2"⟩
  quotation := "财政、审计、税务、金融管理等部门应当加强监督检查协作"

@[legal_source] def srcArt31p2Reuse : LawSource.SourceText where
  provision := ⟨.registered "cn_05_004", "2024-07-01", 31, "2"⟩
  quotation := "有关监督检查部门已经作出的检查结论能够满足其他监督检查部门履行本部门职责需要的，其他监督检查部门应当加以利用，避免重复查账。"

/-- 第31条第1款：财政、审计、税务、金融管理等部门依职责监督检查并出具结论（授权+羁束）。 -/
@[legal_model] def departmentalInspection : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt31p1
     methods := [.literal]
     conclusion := "财政、审计、税务、金融管理等部门应当依照有关法律、行政法规规定的职责，对有关单位的会计资料实施监督检查，并出具检查结论。"
     scopeNote := "『依照有关法律、行政法规规定的职责』表明权限与职责以外部法源核定，本模型给出职责规范本身（恒 established）；具体部门是否有权、是否实际实施检查由外部核定；未核定不编码为职责违反。"
     externalFacts := ["具体部门是否依有关法律、行政法规负有该项监督检查职责", "是否实际实施检查并出具结论"] },
   fun _ => .established⟩

theorem departmentalInspection_always_established (a : FactStatus) :
    departmentalInspection.expected a = .established := by rfl

/-- 第31条第2款前句：各部门应当加强监督检查协作（羁束义务）。 -/
@[legal_model] def inspectionCooperationDuty : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt31p2Cooperate
     methods := [.literal]
     conclusion := "财政、审计、税务、金融管理等部门应当加强监督检查协作。"
     scopeNote := "原则性羁束义务，恒 established；协作的具体方式与程度由外部核定，模型不臆断，也不把未协作事实编码为义务违反。"
     externalFacts := [] },
   fun _ => .established⟩

theorem inspectionCooperationDuty_always_established (a : FactStatus) :
    inspectionCooperationDuty.expected a = .established := by rfl

/-- 第31条第2款后句：结论互认义务以「结论已作出」且「能够满足需要」合取为条件。 -/
@[legal_model] def conclusionReuseDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt31p2Reuse
     methods := [.literal, .systematic]
     supporting := [⟨srcArt31p2Cooperate, .companionNorm,
       "加强监督检查协作是原则义务，结论互认、避免重复查账是其具体化；二者同款并列。"⟩]
     conclusion := "有关监督检查部门已作出的检查结论能够满足其他部门履职需要的，其他部门应当加以利用，避免重复查账。"
     scopeNote := "两项合取（结论已作出、能够满足需要），negated 主导、fail-closed：任一明确不成立时本条互认义务不适用（范围外保持未定，不编码为义务否定）；『能够满足需要』为开放判断由外部核定；未定时保持未定。"
     externalFacts := ["有关监督检查部门是否已作出检查结论", "该结论是否能够满足其他部门履行本部门职责的需要"] },
   fun concluded satisfies => concluded.and satisfies⟩

theorem conclusionReuseDuty_established_iff (a b : FactStatus) :
    conclusionReuseDuty.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem conclusionReuseDuty_negated_dominates (a b : FactStatus) :
    conclusionReuseDuty.expected .negated b = .negated ∧
      conclusionReuseDuty.expected a .negated = .negated := by
  cases a <;> cases b <;> decide

theorem conclusionReuseDuty_both_undetermined :
    conclusionReuseDuty.expected .undetermined .undetermined = .undetermined := by decide

end CnLaw.Semantics.Economic.Accounting.Supervision
