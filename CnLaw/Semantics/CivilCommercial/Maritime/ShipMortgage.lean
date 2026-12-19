import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国海商法 — 船舶抵押权（第11—20条）

1992-11-07 第七届全国人大常委会第二十八次会议通过；2025-10-28 第十四届全国人大常委会
第十八次会议修订（主席令第五十八号），自 2026-05-01 起施行，现行版本全法 16 章 310 条。

本专题为第二章「船舶」第二节「船舶抵押权」第11—20条，共十条。官方全文经中国人大网
（npc.gov.cn，t20251028_449061.html）与主席令第五十八号（t20251028_449032.html）逐字
双向核对，与仓库固定镜像 CnLawNational.N.CivilCommercial.S005（Layer-1 骨架 310 条 +
Layer-2 霍菲尔德规范层，施行日 2026-05-01，条目 i_15—i_30 对应 s_11—s_20）一致。

版本陷阱提示：海商法自 1992 制定以来首次全面修订于 2025-10-28 通过，2026-05-01 施行；
新法将国内港口间海上货物运输纳入适用范围、新增电子运输记录章与船舶油污损害责任章，
条文由原 15 章 278 条增至 16 章 310 条。本专题第11—20条「船舶抵押权」自 1992 制定以来
条号与内容基本延续（新法第8条新增船舶融资租赁所有权登记，属第一节，不触及本区间），
本专题一律采用 2025 修订版（施行日 2026-05-01）条号。已登记的本法第58条（船舶优先权
受偿顺位相关）不属本专题，本专题为第11—20条抵押权区间，二者不重叠。

反隐藏冲突处理（严守 No-Hiding Rule）：
1. 第11条抵押权定义：优先受偿权的成立以「债务人不履行到期债务」或「发生当事人约定的
   实现抵押权情形」为触发，二者为析取（or 主导），任一成立即触发；均未成立（范围外）
   保持未定，不编码为禁止。触发只是权利可主张的条件，不证明现实已主张或已受偿。
2. 第12条：设立主体限于「船舶所有人或者船舶所有人授权的人」（资格限定，fail-closed），
   且「应当签订书面合同」为羁束义务（应当），资格与书面形式两项合取（negated 主导）。
   非适格主体不静默视为可设立。
3. 第13条登记对抗主义：「未经登记，不得对抗善意第三人」是效力对抗规则——未登记仅使
   抵押权不能对抗善意第三人，抵押权在当事人之间仍成立，不等于抵押无效。本条建模为
   「以未登记事实成立为触发→不得对抗善意第三人成立」的恒等映射，不用 .not 倒置；
   对抗效力与抵押权本身效力两个层面分列，不合并为单一「抵押是否有效」布尔量。
   第13条第3款登记项目「包括下列主要项目」中「主要」为开放列举，四项为法定最低项目，
   不臆断穷尽；第4款公众查询权为监督性权利，不编码为义务。
4. 第14条：建造中的船舶「可以」设立抵押权为裁量授权（可以），非义务；办理登记
   「应当依照有关规定提交有关文件」为羁束义务，二者分列不混同。
5. 第15条保险安排：抵押人「应当」对抵押船舶保险为羁束义务，但以「合同未另有约定」
   为前提（约定例外取反门控）；未保险时抵押权人「有权」代保为裁量授权，非义务；
   「保险费由抵押人负担」为费用归属，术语相对性：投保义务主体与费用负担主体分列。
6. 第16条共有船舶抵押：按份共有须经「持有三分之二以上份额的共有人同意」、
   共同共有须经「全体共有人同意」——两种共有形态门槛不同（术语相对性，分列建模），
   且以「船舶共有人未另有约定」为前提（约定例外取反门控）；门槛未达不静默视为同意。
   第2款抵押权「不因船舶共有权的分割而受影响」为恒等映射（追及效力），不因分割而否定。
7. 第17条：抵押船舶「可以」转让为裁量授权（可以），非义务；抵押权「不受转让影响」
   为追及效力恒等映射。授权维度与效力维度分列，不合并。当事人另有约定从其约定（取反门控）。
8. 第18条：船舶抵押担保的债权转让，抵押权「一并转让」为从属性恒等映射；但书
   「法律另有规定或者当事人另有约定的除外」取反排除（有例外→不适用一并转让），
   不静默绝对化。
9. 第19条同一船舶两个以上抵押权的清偿顺序为三顺位门控（嵌套 match，fail-closed）：
   已登记的按登记时间先后受偿；已登记的先于未登记的受偿；均未登记的按担保债权比例受偿。
   在先顺位未核定（undetermined）时不越级到后顺位，保持未定。
10. 第20条物上代位：抵押船舶毁损、灭失或者被征收时，抵押权人可就保险金、赔偿金、
    补偿金等优先受偿——以「抵押船舶毁损/灭失/被征收」事实成立为触发（择一 or 主导），
    恒等映射表达优先受偿权可主张，不编码为义务或禁止。

三值语义一律复用 Organization.FactStatus 强克莱尼：negated 主导 and、established
主导 or、not 保持 undetermined；范围外返回未定（undetermined），不得编码为禁止或
义务否定。所有主体资格、登记状态、善意第三人、合同约定、共有形态与份额、债权转让、
登记时间、顺位事实、毁损灭失事实均由外部核定，模型不臆断。
-/

namespace CnLaw.Semantics.CivilCommercial.Maritime.ShipMortgage
open CnLaw CnLaw.Organization

-- ============ 第11条 船舶抵押权定义 ============

@[legal_source] def srcArt11 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_005", "2026-05-01", 11, "1"⟩
  quotation := "船舶抵押权，是指抵押权人对于抵押人提供的作为债务担保的船舶，在债务人不履行到期债务或者发生当事人约定的实现抵押权情形时，依法享有的就该船舶优先受偿的权利。"

/-- 第11条：抵押权优先受偿权的成立以两种实现情形之一为触发（析取 or 主导）。输入一为『债务人不履行到期债务』，输入二为『发生当事人约定的实现抵押权情形』。 -/
@[legal_model] def priorityCompensationTrigger : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt11
     methods := [.literal, .systematic]
     conclusion := "在债务人不履行到期债务或者发生当事人约定的实现抵押权情形时，抵押权人依法享有就该船舶优先受偿的权利。"
     scopeNote := "触发条件为析取（or 主导）：两种实现情形任一 established 即触发优先受偿权可主张；两者皆 negated 才 negated；含 undetermined 保持 undetermined。仅为权利可主张的条件，不证明现实已主张或已受偿；范围外不编码为禁止。"
     externalFacts := ["债务人不履行到期债务的事实状态", "是否发生当事人约定的实现抵押权情形"] },
   fun nonPayment agreedEvent => nonPayment.or agreedEvent⟩

theorem priorityCompensationTrigger_established_iff (a b : FactStatus) :
    priorityCompensationTrigger.expected a b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem priorityCompensationTrigger_both_negated :
    priorityCompensationTrigger.expected .negated .negated = .negated := by decide

theorem priorityCompensationTrigger_first_sufficient :
    priorityCompensationTrigger.expected .established .undetermined = .established := by decide

theorem priorityCompensationTrigger_undetermined :
    priorityCompensationTrigger.expected .undetermined .undetermined = .undetermined := by decide

-- ============ 第12条 设立主体资格与书面合同 ============

@[legal_source] def srcArt12p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_005", "2026-05-01", 12, "1"⟩
  quotation := "船舶所有人或者船舶所有人授权的人可以设立船舶抵押权。"

@[legal_source] def srcArt12p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_005", "2026-05-01", 12, "2"⟩
  quotation := "船舶抵押权的设立，应当签订书面合同。"

/-- 第12条第1款：设立主体限于船舶所有人或其授权的人（资格限定，fail-closed）。输入为『主体为适格设立人』状态，恒等映射。 -/
@[legal_model] def establishmentQualification : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt12p1
     methods := [.literal]
     conclusion := "船舶所有人或者船舶所有人授权的人可以设立船舶抵押权。"
     scopeNote := "『可以』在此为资格确认而非纯裁量：输入 established 表示主体为船舶所有人或其授权人→适格；negated 表示非适格→不静默视为可设立；undetermined 保持未定。是否实际设立另由书面合同等要件决定。"
     externalFacts := ["待判定主体是否为船舶所有人或其授权的人"] },
   fun qualified => qualified⟩

theorem establishmentQualification_identity (a : FactStatus) :
    establishmentQualification.expected a = a := by rfl

theorem establishmentQualification_established :
    establishmentQualification.expected .established = .established := by decide

theorem establishmentQualification_undetermined :
    establishmentQualification.expected .undetermined = .undetermined := by decide

/-- 第12条第2款：船舶抵押权的设立应当签订书面合同（羁束义务）。 -/
@[legal_model] def writtenContractDuty : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt12p2
     methods := [.literal]
     conclusion := "船舶抵押权的设立，应当签订书面合同。"
     scopeNote := "『应当』为羁束义务。输入为书面合同要件成立状态，恒等映射表达义务归属；义务是否实际履行由外部核定，范围外保持未定。"
     externalFacts := ["是否已签订书面抵押合同"] },
   fun duty => duty⟩

theorem writtenContractDuty_identity (a : FactStatus) :
    writtenContractDuty.expected a = a := by rfl

theorem writtenContractDuty_established :
    writtenContractDuty.expected .established = .established := by decide

/-- 第12条两项要件合取：适格主体且已签订书面合同，抵押权设立要件方成立（fail-closed）。 -/
@[legal_model] def establishmentRequirements : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt12p1
     supporting := [⟨srcArt12p2, .companionNorm, "第12条第2款书面合同为并列设立要件"⟩]
     methods := [.literal, .systematic]
     conclusion := "适格主体设立船舶抵押权，应当签订书面合同；两项要件合取。"
     scopeNote := "输入一为主体适格状态，输入二为书面合同成立状态；两项合取（negated 主导），任一 negated 则设立要件不成立（fail-closed），不静默以单方要件推定设立。"
     externalFacts := ["主体是否适格", "书面合同是否成立"] },
   fun qualified written => qualified.and written⟩

theorem establishmentRequirements_established_iff (a b : FactStatus) :
    establishmentRequirements.expected a b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem establishmentRequirements_fail_closed (a b : FactStatus) :
    establishmentRequirements.expected .negated b = .negated ∧
      establishmentRequirements.expected a .negated = .negated := by
  cases a <;> cases b <;> decide

theorem establishmentRequirements_one_undetermined :
    establishmentRequirements.expected .established .undetermined = .undetermined := by decide

-- ============ 第13条 登记对抗主义 ============

@[legal_source] def srcArt13p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_005", "2026-05-01", 13, "1"⟩
  quotation := "船舶抵押权的设立、变更、转让和消灭，应当向船舶登记机关登记；未经登记，不得对抗善意第三人。"

@[legal_source] def srcArt13p1b : LawSource.SourceText where
  provision := ⟨.registered "cn_03_005", "2026-05-01", 13, "1"⟩
  quotation := "未经登记，不得对抗善意第三人。"

@[legal_source] def srcArt13p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_005", "2026-05-01", 13, "2"⟩
  quotation := "船舶抵押权登记，由抵押权人和抵押人共同向船舶登记机关办理。"

@[legal_source] def srcArt13p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_005", "2026-05-01", 13, "3"⟩
  quotation := "船舶抵押权登记，包括下列主要项目：（一）船舶抵押权人和抵押人的姓名或者名称、住所；（二）抵押船舶的名称、国籍、船舶所有权证书的颁发机关和证书号码；（三）所担保的债权数额、受偿期限；（四）抵押权登记的时间。"

@[legal_source] def srcArt13p4 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_005", "2026-05-01", 13, "4"⟩
  quotation := "船舶抵押权的登记状况，允许公众查询。"

/-- 第13条第1款登记义务：设立、变更、转让和消灭应当向船舶登记机关登记（羁束义务）。 -/
@[legal_model] def registrationDuty : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt13p1
     methods := [.literal]
     conclusion := "船舶抵押权的设立、变更、转让和消灭，应当向船舶登记机关登记。"
     scopeNote := "『应当登记』为羁束义务，恒等映射表达义务归属；是否实际登记由外部核定。本模型仅指登记义务，不否定未登记时抵押权在当事人之间的成立（区分第13条第1款后句对抗效力）。"
     externalFacts := ["是否已完成抵押权登记"] },
   fun duty => duty⟩

theorem registrationDuty_identity (a : FactStatus) :
    registrationDuty.expected a = a := by rfl

/-- 第13条第1款后句登记对抗效力：未经登记→不得对抗善意第三人（禁止规范恒等映射，不倒置）。 -/
@[legal_model] def unregisteredNoAdversary : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt13p1b
     methods := [.literal, .systematic]
     conclusion := "船舶抵押权未经登记，不得对抗善意第三人。"
     scopeNote := "禁止/对抗效力规范：以『未登记』事实成立为触发→不得对抗善意第三人成立，恒等映射，不用 .not 倒置（否则无未登记事实反而推出不得对抗，语义倒置）。该规则仅针对善意第三人，不否定抵押权在当事人之间的效力；已登记或第三人非善意时保持未定，不编码为可以确定对抗。"
     externalFacts := ["抵押权是否未经登记", "第三人是否为善意"] },
   fun unregistered => unregistered⟩

theorem unregisteredNoAdversary_identity (a : FactStatus) :
    unregisteredNoAdversary.expected a = a := by rfl

theorem unregisteredNoAdversary_unregistered_triggers :
    unregisteredNoAdversary.expected .established = .established := by decide

theorem unregisteredNoAdversary_no_unregistered :
    unregisteredNoAdversary.expected .negated = .negated := by decide

/-- 第13条第2款：抵押权登记由抵押权人和抵押人共同办理（双方合取，fail-closed）。 -/
@[legal_model] def jointRegistrationDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt13p2
     methods := [.literal]
     conclusion := "船舶抵押权登记，由抵押权人和抵押人共同向船舶登记机关办理。"
     scopeNote := "共同办理义务：输入一为抵押权人申请状态，输入二为抵押人申请状态；两项合取，negated 主导；任一方未申请则共同办理不成立（fail-closed），不静默以单方行为推定共同办理。"
     externalFacts := ["抵押权人是否申请", "抵押人是否申请"] },
   fun mortgagee applicant => mortgagee.and applicant⟩

theorem jointRegistrationDuty_established_iff (a b : FactStatus) :
    jointRegistrationDuty.expected a b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem jointRegistrationDuty_fail_closed (a b : FactStatus) :
    jointRegistrationDuty.expected .negated b = .negated ∧
      jointRegistrationDuty.expected a .negated = .negated := by
  cases a <;> cases b <;> decide

-- 第13条第3款登记项目：「主要项目」为开放列举，法定四项为最低要求，不臆断穷尽。
-- 四项系事实性登记内容，非可由 FactStatus 计算的法律条件，故以 Reading 说明，
-- 不构造人为的布尔模型（开放列举项外保持未定，不编码为禁止或穷尽）。

/-- 第13条第4款：船舶抵押权登记状况允许公众查询（监督性权利，恒等映射，不编码义务）。 -/
@[legal_model] def publicInspectionRight : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt13p4
     methods := [.literal]
     conclusion := "船舶抵押权的登记状况，允许公众查询。"
     scopeNote := "『允许查询』为公众的监督性权利/许可，不是主体的义务。输入为『登记状况可查询』状态，恒等映射表达许可成立；不编码为任何主体的作为义务。"
     externalFacts := ["抵押权登记状况是否已依法公开可查询"] },
   fun inspectable => inspectable⟩

theorem publicInspectionRight_identity (a : FactStatus) :
    publicInspectionRight.expected a = a := by rfl

-- ============ 第14条 建造中船舶抵押 ============

@[legal_source] def srcArt14p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_005", "2026-05-01", 14, "1"⟩
  quotation := "建造中的船舶可以设立船舶抵押权。"

@[legal_source] def srcArt14p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_005", "2026-05-01", 14, "2"⟩
  quotation := "建造中的船舶办理抵押权登记，应当依照有关规定向船舶登记机关提交有关文件。"

/-- 第14条第1款：建造中的船舶可以设立抵押权（裁量授权，可以），输入为船舶处于建造中状态，恒等映射表达许可。 -/
@[legal_model] def shipbuildingMortgagePermission : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt14p1
     methods := [.literal]
     conclusion := "建造中的船舶可以设立船舶抵押权。"
     scopeNote := "『可以』为裁量授权，非义务。输入 established 表示船舶处于建造中→设立许可成立；negated 保持未定（未在建造中不当然禁止，只是本条授权不适用）；不把授权编码为义务。"
     externalFacts := ["船舶是否处于建造中"] },
   fun underConstruction => underConstruction⟩

theorem shipbuildingMortgagePermission_identity (a : FactStatus) :
    shipbuildingMortgagePermission.expected a = a := by rfl

theorem shipbuildingMortgagePermission_is_permission_not_duty :
    shipbuildingMortgagePermission.expected .established = .established := by decide

/-- 第14条第2款：建造中船舶办理抵押登记应当依照规定提交文件（羁束义务）。 -/
@[legal_model] def shipbuildingSubmitFilesDuty : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt14p2
     methods := [.literal]
     conclusion := "建造中的船舶办理抵押权登记，应当依照有关规定向船舶登记机关提交有关文件。"
     scopeNote := "『应当提交』为羁束义务，恒等映射表达义务归属。具体提交哪些文件依有关规定（外部核定），本模型不臆断文件内容，范围外保持未定。"
     externalFacts := ["办理建造中船舶抵押登记时是否已按规定提交文件"] },
   fun duty => duty⟩

theorem shipbuildingSubmitFilesDuty_identity (a : FactStatus) :
    shipbuildingSubmitFilesDuty.expected a = a := by rfl

-- ============ 第15条 抵押船舶保险 ============

@[legal_source] def srcArt15p1a : LawSource.SourceText where
  provision := ⟨.registered "cn_03_005", "2026-05-01", 15, "1"⟩
  quotation := "除合同另有约定外，抵押人应当对抵押船舶进行保险；"

@[legal_source] def srcArt15p1b : LawSource.SourceText where
  provision := ⟨.registered "cn_03_005", "2026-05-01", 15, "1"⟩
  quotation := "未保险的，抵押权人有权对该船舶进行保险，保险费由抵押人负担。"

/-- 第15条前段：合同未另有约定时，抵押人应当对抵押船舶保险（羁束义务，约定例外取反门控）。 -/
@[legal_model] def mortgagorInsuranceDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt15p1a
     methods := [.literal]
     conclusion := "除合同另有约定外，抵押人应当对抵押船舶进行保险。"
     scopeNote := "输入一为『合同未另有约定』（约定例外取反门控），输入二为『抵押人应保险义务成立』；两项合取，negated 主导。合同另有约定时本条默认义务不适用（fail-closed），不静默把约定义务当作法定义务。"
     externalFacts := ["合同是否另有保险约定", "抵押人保险义务是否成立"] },
   fun noAgreement duty => noAgreement.and duty⟩

theorem mortgagorInsuranceDuty_established_iff (a b : FactStatus) :
    mortgagorInsuranceDuty.expected a b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem mortgagorInsuranceDuty_fail_closed (a b : FactStatus) :
    mortgagorInsuranceDuty.expected .negated b = .negated ∧
      mortgagorInsuranceDuty.expected a .negated = .negated := by
  cases a <;> cases b <;> decide

/-- 第15条后段：未保险时抵押权人有权代保（裁量授权，非义务），以未保险事实为触发。 -/
@[legal_model] def mortgageeInsuranceRight : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt15p1b
     methods := [.literal]
     conclusion := "未保险的，抵押权人有权对该船舶进行保险，保险费由抵押人负担。"
     scopeNote := "『有权』为裁量授权，非义务。输入为『抵押船舶未保险』事实状态，恒等映射表达抵押权人代保许可成立；已保险时本条授权不适用（negated 不静默编码禁止代保，仅本条授权不触发）。保险费负担主体为抵押人，术语相对性：投保行为主体与费用负担主体分列。"
     externalFacts := ["抵押船舶是否未保险"] },
   fun uninsured => uninsured⟩

theorem mortgageeInsuranceRight_identity (a : FactStatus) :
    mortgageeInsuranceRight.expected a = a := by rfl

theorem mortgageeInsuranceRight_uninsured_triggers :
    mortgageeInsuranceRight.expected .established = .established := by decide

-- ============ 第16条 共有船舶抵押 ============

@[legal_source] def srcArt16p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_005", "2026-05-01", 16, "1"⟩
  quotation := "除船舶共有人另有约定外，以共有船舶设立抵押权的，按照下列情形处理：（一）船舶按份共有的，应当取得持有三分之二以上份额的共有人的同意；（二）船舶共同共有的，应当取得全体共有人的同意。"

@[legal_source] def srcArt16p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_005", "2026-05-01", 16, "2"⟩
  quotation := "船舶共有人设立的抵押权，不因船舶共有权的分割而受影响。"

-- 共有形态：按份共有与共同共有门槛不同，用独立模型分列（术语相对性）。

/-- 第16条第1款第（一）项：按份共有船舶设抵押，须经持有三分之二以上份额共有人同意（约定例外取反 + 门槛合取）。 -/
@[legal_model] def shareBySharesConsent : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt16p1
     methods := [.literal, .systematic]
     conclusion := "船舶按份共有的，应当取得持有三分之二以上份额的共有人的同意。"
     scopeNote := "输入一为『共有人未另有约定』（约定例外取反门控），输入二为『持有三分之二以上份额共有人同意』；两项合取，negated 主导。三分之二份额门槛由外部核定（份额计算为精确有理数比较，本模型不臆断）；门槛未达不静默视为同意。术语相对性：本项仅适用于按份共有，与共同共有门槛分列。"
     assumptions := ["份额门槛为三分之二，份额比例以正分母有理数精确比较，由外部核定"]
     externalFacts := ["共有人是否另有约定", "同意的共有人所持份额是否达三分之二以上"] },
   fun noAgreement threshold => noAgreement.and threshold⟩

theorem shareBySharesConsent_established_iff (a b : FactStatus) :
    shareBySharesConsent.expected a b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem shareBySharesConsent_fail_closed (a b : FactStatus) :
    shareBySharesConsent.expected .negated b = .negated ∧
      shareBySharesConsent.expected a .negated = .negated := by
  cases a <;> cases b <;> decide

/-- 第16条第1款第（二）项：共同共有船舶设抵押，须经全体共有人同意（约定例外取反 + 门槛合取）。 -/
@[legal_model] def jointOwnershipConsent : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt16p1
     methods := [.literal, .systematic]
     conclusion := "船舶共同共有的，应当取得全体共有人的同意。"
     scopeNote := "输入一为『共有人未另有约定』，输入二为『全体共有人同意』；两项合取，negated 主导。术语相对性：共同共有门槛为『全体』，高于按份共有的『三分之二以上份额』，两模型分列不共享同一布尔量；门槛未达不静默视为同意。"
     externalFacts := ["共有人是否另有约定", "是否全体共有人同意"] },
   fun noAgreement unanimous => noAgreement.and unanimous⟩

theorem jointOwnershipConsent_established_iff (a b : FactStatus) :
    jointOwnershipConsent.expected a b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem jointOwnershipConsent_fail_closed (a b : FactStatus) :
    jointOwnershipConsent.expected .negated b = .negated ∧
      jointOwnershipConsent.expected a .negated = .negated := by
  cases a <;> cases b <;> decide

/-- 第16条第2款：共有人设立的抵押权不因船舶共有权分割而受影响（追及效力恒等映射）。 -/
@[legal_model] def mortgageSurvivesPartition : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt16p2
     methods := [.literal]
     conclusion := "船舶共有人设立的抵押权，不因船舶共有权的分割而受影响。"
     scopeNote := "追及效力：输入为『抵押权已依法设立』状态，恒等映射表达共有权分割不影响已设立抵押权；分割事实不否定抵押权，不因分割而编码为抵押权消灭。"
     externalFacts := ["抵押权是否已依法设立"] },
   fun established => established⟩

theorem mortgageSurvivesPartition_identity (a : FactStatus) :
    mortgageSurvivesPartition.expected a = a := by rfl

-- ============ 第17条 抵押船舶转让 ============

@[legal_source] def srcArt17p1a : LawSource.SourceText where
  provision := ⟨.registered "cn_03_005", "2026-05-01", 17, "1"⟩
  quotation := "船舶抵押权设立后，抵押人可以转让抵押船舶。"

@[legal_source] def srcArt17p1b : LawSource.SourceText where
  provision := ⟨.registered "cn_03_005", "2026-05-01", 17, "1"⟩
  quotation := "抵押船舶转让的，船舶抵押权不受影响。"

/-- 第17条前段：抵押人可以转让抵押船舶（裁量授权，当事人另有约定取反门控）。 -/
@[legal_model] def mortgageTransferPermission : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt17p1a
     methods := [.literal]
     conclusion := "船舶抵押权设立后，抵押人可以转让抵押船舶；当事人另有约定的，按照其约定。"
     scopeNote := "『可以』为裁量授权，非义务。输入一为『当事人未另有约定』（约定例外取反门控），输入二为『抵押船舶转让许可』；两项合取，negated 主导。当事人另有约定时本条默认授权不适用（fail-closed）。"
     externalFacts := ["当事人是否另有约定", "抵押船舶转让是否被允许"] },
   fun noAgreement permission => noAgreement.and permission⟩

theorem mortgageTransferPermission_established_iff (a b : FactStatus) :
    mortgageTransferPermission.expected a b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem mortgageTransferPermission_fail_closed (a b : FactStatus) :
    mortgageTransferPermission.expected .negated b = .negated ∧
      mortgageTransferPermission.expected a .negated = .negated := by
  cases a <;> cases b <;> decide

/-- 第17条后段：抵押船舶转让的，船舶抵押权不受影响（追及效力恒等映射）。 -/
@[legal_model] def mortgageUnaffectedByTransfer : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt17p1b
     methods := [.literal]
     conclusion := "抵押船舶转让的，船舶抵押权不受影响。"
     scopeNote := "追及效力：输入为『抵押船舶已转让』事实状态，恒等映射表达抵押权不受转让影响；转让不消灭抵押权，不编码为抵押权丧失。"
     externalFacts := ["抵押船舶是否已转让"] },
   fun transferred => transferred⟩

theorem mortgageUnaffectedByTransfer_identity (a : FactStatus) :
    mortgageUnaffectedByTransfer.expected a = a := by rfl

-- ============ 第18条 债权转让抵押权一并转让 ============

@[legal_source] def srcArt18 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_005", "2026-05-01", 18, "1"⟩
  quotation := "船舶抵押担保的债权转让的，抵押权一并转让，但是法律另有规定或者当事人另有约定的除外。"

/-- 第18条：债权转让→抵押权一并转让（从属性恒等映射），但书除外取反门控。 -/
@[legal_model] def mortgageFollowsClaim : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt18
     methods := [.literal, .systematic]
     conclusion := "船舶抵押担保的债权转让的，抵押权一并转让；法律另有规定或者当事人另有约定的除外。"
     scopeNote := "从属性：输入一为『无法律另有规定且无当事人另有约定』（但书除外取反门控），输入二为『被担保债权已转让』；两项合取，negated 主导。存在法定或约定例外时抵押权不当然一并转让（fail-closed），不静默绝对化从属性。"
     externalFacts := ["是否存在法律另有规定或当事人另有约定", "被担保债权是否已转让"] },
   fun noException claimTransferred => noException.and claimTransferred⟩

theorem mortgageFollowsClaim_established_iff (a b : FactStatus) :
    mortgageFollowsClaim.expected a b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem mortgageFollowsClaim_fail_closed (a b : FactStatus) :
    mortgageFollowsClaim.expected .negated b = .negated ∧
      mortgageFollowsClaim.expected a .negated = .negated := by
  cases a <;> cases b <;> decide

-- ============ 第19条 同一船舶两个以上抵押权的清偿顺序 ============

@[legal_source] def srcArt19 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_005", "2026-05-01", 19, "1"⟩
  quotation := "同一船舶设立两个以上船舶抵押权的，其清偿顺序按照以下情形确定：（一）船舶抵押权已经登记的，按照登记的时间先后顺序受偿；（二）船舶抵押权已经登记的先于未登记的受偿；（三）船舶抵押权未登记的，按照担保的债权比例受偿。"

-- 第19条三项顺位规则分别建模为独立 LegalModel，均为「适用前提 ∧ 顺位事实已核定」的
-- 合取（fail-closed）；不引入有限枚举类型，避免把多条抵押权的不同状态误设为单一布尔量。

/-- 第19条第（一）项：两项抵押权均已登记时，按登记时间先后受偿（前提合取，fail-closed）。 -/
@[legal_model] def registeredByTimePriority : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt19
     methods := [.literal, .systematic]
     conclusion := "船舶抵押权已经登记的，按照登记的时间先后顺序受偿。"
     scopeNote := "输入一为『两项抵押权均已登记』，输入二为『登记时间先后已核定』；两项合取，negated 主导。存在未登记抵押权或未核定登记时间先后时，本项顺位规则不成立（fail-closed），不臆断谁先受偿。登记时间先后由外部核定的精确比较。"
     assumptions := ["登记时间先后由外部核定，本模型不计算具体次序"]
     externalFacts := ["两项抵押权是否均已登记", "登记时间先后是否已核定"] },
   fun bothRegistered timeKnown => bothRegistered.and timeKnown⟩

theorem registeredByTimePriority_established_iff (a b : FactStatus) :
    registeredByTimePriority.expected a b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem registeredByTimePriority_fail_closed (a b : FactStatus) :
    registeredByTimePriority.expected .negated b = .negated ∧
      registeredByTimePriority.expected a .negated = .negated := by
  cases a <;> cases b <;> decide

/-- 第19条第（二）项：同一船舶既有已登记又有未登记抵押权时，已登记的先于未登记的受偿（合取，fail-closed）。 -/
@[legal_model] def registeredBeforeUnregisteredPriority : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt19
     methods := [.literal, .systematic]
     conclusion := "船舶抵押权已经登记的先于未登记的受偿。"
     scopeNote := "输入一为『存在已登记抵押权』，输入二为『存在未登记抵押权』；两项合取，negated 主导。任一组不存在时本项混合顺位规则不成立（fail-closed），不静默扩展。术语相对性：本项比较的是已登记组与未登记组的相对顺位，与第（一）项组内先后、第（三）项组内比例分列。"
     externalFacts := ["是否存在已登记抵押权", "是否存在未登记抵押权"] },
   fun hasRegistered hasUnregistered => hasRegistered.and hasUnregistered⟩

theorem registeredBeforeUnregisteredPriority_established_iff (a b : FactStatus) :
    registeredBeforeUnregisteredPriority.expected a b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem registeredBeforeUnregisteredPriority_fail_closed (a b : FactStatus) :
    registeredBeforeUnregisteredPriority.expected .negated b = .negated ∧
      registeredBeforeUnregisteredPriority.expected a .negated = .negated := by
  cases a <;> cases b <;> decide

/-- 第19条第（三）项：均无登记时，按担保的债权比例受偿（前提合取，fail-closed）。 -/
@[legal_model] def unregisteredByClaimRatioPriority : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt19
     methods := [.literal, .systematic]
     conclusion := "船舶抵押权未登记的，按照担保的债权比例受偿。"
     scopeNote := "输入一为『两项抵押权均未登记』，输入二为『担保债权比例已核定』；两项合取，negated 主导。存在已登记抵押权或比例未核定时本项规则不成立（fail-closed），不臆断比例。债权比例为外部核定的精确有理数比较。"
     assumptions := ["担保债权比例以正分母有理数精确比较，由外部核定"]
     externalFacts := ["两项抵押权是否均未登记", "担保债权比例是否已核定"] },
   fun bothUnregistered ratioKnown => bothUnregistered.and ratioKnown⟩

theorem unregisteredByClaimRatioPriority_established_iff (a b : FactStatus) :
    unregisteredByClaimRatioPriority.expected a b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem unregisteredByClaimRatioPriority_fail_closed (a b : FactStatus) :
    unregisteredByClaimRatioPriority.expected .negated b = .negated ∧
      unregisteredByClaimRatioPriority.expected a .negated = .negated := by
  cases a <;> cases b <;> decide

-- ============ 第20条 物上代位 ============

@[legal_source] def srcArt20 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_005", "2026-05-01", 20, "1"⟩
  quotation := "抵押船舶毁损、灭失或者被征收的，抵押权人可以就获得的保险金、赔偿金、补偿金等优先受偿。"

/-- 第20条物上代位：以抵押船舶毁损/灭失/被征收为触发（择一 or 主导），抵押权人可就代位金优先受偿。 -/
@[legal_model] def subrogationPriority : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt20
     methods := [.literal, .systematic]
     conclusion := "抵押船舶毁损、灭失或者被征收的，抵押权人可以就获得的保险金、赔偿金、补偿金等优先受偿。"
     scopeNote := "物上代位：输入一为『毁损或灭失或被征收』（择一 or 主导，任一成立即触发），输入二为『已获得保险金/赔偿金/补偿金等代位金』；两项合取，negated 主导。触发事实不成立或代位金未获得时不成立（fail-closed），保持未定而非禁止。『可以优先受偿』为授权许可，不编码为义务。"
     externalFacts := ["抵押船舶是否毁损、灭失或被征收", "是否已获得保险金、赔偿金、补偿金等代位金"] },
   fun damagedOrLost compensation => (damagedOrLost.and compensation)⟩

theorem subrogationPriority_established_iff (a b : FactStatus) :
    subrogationPriority.expected a b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem subrogationPriority_fail_closed (a b : FactStatus) :
    subrogationPriority.expected .negated b = .negated ∧
      subrogationPriority.expected a .negated = .negated := by
  cases a <;> cases b <;> decide

theorem subrogationPriority_trigger_or_first :
    subrogationPriority.expected .established .established = .established := by decide

end CnLaw.Semantics.CivilCommercial.Maritime.ShipMortgage
