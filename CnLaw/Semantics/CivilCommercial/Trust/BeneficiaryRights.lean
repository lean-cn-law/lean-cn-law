import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国信托法 — 受益人资格与受益权（第43—48条）

2001-04-28 第九届全国人大常委会第二十一次会议通过，2001-10-01 施行，
全法 74 条，施行以来未作修正。第四章「信托当事人」第三节「受益人」第43—48条。

原文逐字核对中国人大网现行全文（主席令第五十号、国务院公报 2001 年第 20 号）
与仓库固定镜像的逐条规范层（CnLawNational.N.CivilCommercial.S016，
Layer-1 骨架与 Layer-2 霍菲尔德规范层，施行日 2001-10-01，
锚点 lexifina/china-law@8cfb75cfc5）。

本专题只核第43—48条共六条：
第43条受益人定义与主体范围、委托人／受托人可否为受益人的相对性；
第44条受益权生效时点与文件例外；第45条共同受益人利益分配与均等默认；
第46条放弃受益权、全体放弃致信托终止、部分放弃的顺位归属；
第47条受益权用于清偿债务及限制性规定除外；第48条受益权转让继承及文件限制除外。

已登记的信托法第17、22、23、30、31、32、49、54—58条（信托财产执行隔离、
受托人处分救济、共同受托人、信托终止）与本专题条款区间不重叠，不重证。

反隐藏冲突处理（严守 No-Hiding Rule）：
1. 第43条第1款「自然人、法人或者依法成立的其他组织」为开放列举，
   主体是否已核定属该范围由外部事实给出；未核定保持未定，
   不因未穷尽具体组织形态而否定受益人资格。
2. 第43条术语相对性：委托人可以是同一信托的唯一受益人（授权），
   受托人可以是受益人但不得是唯一受益人（禁止）。把「受托人可否为唯一受益人」
   建模为以「是唯一受益人」为触发的禁止：仅当该事实成立时禁止成立，
   委托人情形以 supporting 并列，不共享单一全局谓词；事实未定时保持未定。
3. 第44条受益权自信托生效日起享有为羁束规则，「信托文件另有规定的从其规定」
   为自治例外；以「文件无另外规定」作法定默认适用条件，有例外时默认规则不适用，
   具体时点由文件外部核定——默认不适用不等于受益权被否定。
4. 第45条均等比例是「共同受益人」且「文件未规定分配比例／方法」两项合取的
   兜底默认（negated 主导、fail-closed）；文件已有规定时从文件，
   未定项不得臆断为均等或不等。
5. 第46条全体放弃与部分放弃分流：全体放弃致信托终止（羁束）；
   部分放弃按「文件规定的人→其他受益人→委托人或其继承人」顺位归属，
   顺位门控 fail-closed——在先顺位未核定时保持未定，不得越级跳到后顺位；
   放弃为「可以」（裁量授权），未声明放弃不编码为义务违反。
6. 第47条受益权清偿债务以「不能清偿到期债务」且「无法定／文件限制性规定」
   两项合取为条件（negated 主导、fail-closed）；「可以」为裁量授权，
   授权成立不等于必须清偿；存在限制性规定时禁止取反，不静默当作授权。
7. 第48条受益权「可以依法转让和继承」以依法（外部核定）且无文件限制为条件，
   文件有限制性规定时禁止取反；依法的形式要件由外部核定，模型不臆断。

三值语义一律复用 Organization.FactStatus 强克莱尼：
negated 主导 and、established 主导 or、not 保持 undetermined；
范围外返回未定（undetermined），不得编码为禁止或义务否定。
主体类型、是否唯一受益人、文件例外、文件分配规定、放弃声明、
各顺位归属人、不能清偿、限制性规定、依法形式均由外部核定，
模型只计算规范效果，不臆断事实。
-/

namespace CnLaw.Semantics.CivilCommercial.Trust.BeneficiaryRights
open CnLaw CnLaw.Organization

-- ============ 第43条 受益人定义与主体范围 ============

@[legal_source] def srcArt43p1Def : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 43, "1"⟩
  quotation := "受益人是在信托中享有信托受益权的人。"

@[legal_source] def srcArt43p1Scope : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 43, "1"⟩
  quotation := "受益人可以是自然人、法人或者依法成立的其他组织。"

/-- 第43条第1款：受益人主体范围为开放列举，是否已核定属该范围由外部事实给出。 -/
@[legal_model] def beneficiaryEligible : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt43p1Scope
     methods := [.literal, .systematic]
     supporting := [⟨srcArt43p1Def, .relatedProvision,
       "第43条第1款先定义受益人为在信托中享有信托受益权的人，再以开放列举给出主体范围。"⟩]
     conclusion := "受益人可以是自然人、法人或者依法成立的其他组织；主体已核定属该范围方具受益人资格。"
     scopeNote := "『其他组织』为开放兜底，不枚举穷尽；主体是否属该范围由外部核定，未核定时保持未定，不编码为资格被排除；不证明现实主体已获核定。"
     externalFacts := ["主体是否已核定为自然人、法人或依法成立的其他组织之一"] },
   fun subjectQualified => subjectQualified⟩

theorem beneficiaryEligible_identity (a : FactStatus) :
    beneficiaryEligible.expected a = a := by rfl

theorem beneficiaryEligible_unknown_not_excluded :
    beneficiaryEligible.expected .undetermined = .undetermined := by decide

-- ============ 第43条 委托人与受托人的主体相对性 ============

@[legal_source] def srcArt43p2Settlor : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 43, "2"⟩
  quotation := "委托人可以是受益人，也可以是同一信托的唯一受益人。"

@[legal_source] def srcArt43p3Perm : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 43, "3"⟩
  quotation := "受托人可以是受益人"

@[legal_source] def srcArt43p3Ban : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 43, "3"⟩
  quotation := "但不得是同一信托的唯一受益人。"

/-- 第43条第3款：受托人得为受益人，但不得为同一信托的唯一受益人（禁止）。 -/
@[legal_model] def trusteeSoleBeneficiaryBarred : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt43p3Ban
     methods := [.literal, .systematic]
     supporting := [⟨srcArt43p3Perm, .relatedProvision,
       "受托人可以是受益人；禁止的仅是其为同一信托的唯一受益人，二者分列。"⟩,
       ⟨srcArt43p2Settlor, .companionNorm,
         "委托人可以是同一信托的唯一受益人；同一术语对不同主体效果相反，术语相对性并列，不共享全局谓词。"⟩]
     conclusion := "受托人可以是受益人，但不得是同一信托的唯一受益人；禁止以『是唯一受益人』为触发。"
     scopeNote := "模型给出禁止是否成立（established）；受托人是否为唯一受益人由外部核定，未核定时保持未定，不臆断禁止或许可；委托人可为唯一受益人的授权另列 supporting，不并入本禁止谓词。"
     externalFacts := ["该受益人是否为受托人", "该受托人是否为同一信托的唯一受益人"] },
   fun isSoleBeneficiary => isSoleBeneficiary⟩

theorem trusteeSoleBeneficiaryBarred_identity (a : FactStatus) :
    trusteeSoleBeneficiaryBarred.expected a = a := by rfl

theorem trusteeSoleBeneficiaryBarred_not_sole_no_bar :
    trusteeSoleBeneficiaryBarred.expected .negated = .negated := by decide

-- ============ 第44条 受益权生效时点与文件例外 ============

@[legal_source] def srcArt44 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 44, "1"⟩
  quotation := "受益人自信托生效之日起享有信托受益权。信托文件另有规定的，从其规定。"

/-- 第44条：文件无另外规定时法定生效时点默认规则适用；有例外时改从文件。 -/
@[legal_model] def statutoryVestingApplies : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt44
     methods := [.literal]
     conclusion := "受益人自信托生效之日起享有信托受益权；信托文件无另外规定时该法定默认时点适用。"
     scopeNote := "『信托文件另有规定的从其规定』为自治例外：文件有规定时模型返回 negated，仅表示法定默认时点不适用、改由文件决定，不表示受益权被否定；具体时点由文件外部核定；例外是否存在未核定时保持未定。"
     externalFacts := ["信托文件是否对受益权取得时点另有规定", "信托生效日"] },
   fun docOverride => docOverride.not⟩

theorem statutoryVestingApplies_established_iff (a : FactStatus) :
    statutoryVestingApplies.expected a = .established ↔ a = .negated := by
  cases a <;> decide

theorem statutoryVestingApplies_override_defers :
    statutoryVestingApplies.expected .established = .negated := by decide

theorem statutoryVestingApplies_unknown_stays :
    statutoryVestingApplies.expected .undetermined = .undetermined := by decide

-- ============ 第45条 共同受益人利益分配 ============

@[legal_source] def srcArt45File : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 45, "1"⟩
  quotation := "共同受益人按照信托文件的规定享受信托利益。"

@[legal_source] def srcArt45Equal : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 45, "1"⟩
  quotation := "信托文件对信托利益的分配比例或者分配方法未作规定的，各受益人按照均等的比例享受信托利益。"

/-- 第45条：均等比例为「共同受益人」且「文件未规定比例／方法」的兜底默认。 -/
@[legal_model] def coBeneficiaryEqualShare : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt45Equal
     methods := [.literal, .systematic]
     supporting := [⟨srcArt45File, .companionNorm,
       "共同受益人先按信托文件规定享受利益；均等比例仅在文件未作规定时兜底。"⟩]
     conclusion := "共同受益人且信托文件未规定分配比例或分配方法时，各受益人按均等比例享受信托利益。"
     scopeNote := "两项合取，negated 主导、fail-closed：非共同受益人关系或文件已有分配规定时均等默认不适用（从文件或按其他规则），不臆断均等；任一项未核定时保持未定。"
     externalFacts := ["是否为共同受益人关系", "信托文件是否未规定分配比例及分配方法"] },
   fun multipleBeneficiaries docSilent => multipleBeneficiaries.and docSilent⟩

theorem coBeneficiaryEqualShare_established_iff (a b : FactStatus) :
    coBeneficiaryEqualShare.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem coBeneficiaryEqualShare_negated_dominates (a b : FactStatus) :
    coBeneficiaryEqualShare.expected .negated b = .negated ∧
      coBeneficiaryEqualShare.expected a .negated = .negated := by
  cases a <;> cases b <;> decide

theorem coBeneficiaryEqualShare_both_undetermined :
    coBeneficiaryEqualShare.expected .undetermined .undetermined = .undetermined := by decide

-- ============ 第46条 放弃受益权 ============

@[legal_source] def srcArt46p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 46, "1"⟩
  quotation := "受益人可以放弃信托受益权。"

@[legal_source] def srcArt46p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 46, "2"⟩
  quotation := "全体受益人放弃信托受益权的，信托终止。"

@[legal_source] def srcArt46p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 46, "3"⟩
  quotation := "部分受益人放弃信托受益权的，被放弃的信托受益权按下列顺序确定归属："

/-- 第46条第1款：受益人可以放弃受益权（裁量授权），放弃是否作出由外部核定。 -/
@[legal_model] def waiverDeclared : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt46p1
     methods := [.literal]
     conclusion := "受益人可以放弃信托受益权；放弃以明确作出为条件。"
     scopeNote := "『可以』为裁量授权，非羁束义务；未声明放弃不等于义务违反，模型只计算放弃是否被声明；声明是否作出由外部核定，未核定时保持未定。"
     externalFacts := ["受益人是否已明确作出放弃受益权的意思表示"] },
   fun declared => declared⟩

theorem waiverDeclared_identity (a : FactStatus) :
    waiverDeclared.expected a = a := by rfl

theorem waiverDeclared_unknown_stays :
    waiverDeclared.expected .undetermined = .undetermined := by decide

/-- 第46条第2款：全体受益人放弃致信托终止（羁束），触发事实由外部核定。 -/
@[legal_model] def terminationByAllWaiver : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt46p2
     methods := [.literal]
     conclusion := "全体受益人放弃信托受益权的，信托终止。"
     scopeNote := "本模型只计算『全体放弃』这一条终止路径是否成立（established 即经此路径终止）；非全体放弃仅表示本路径未触发，不等于信托确定不终止（第53条另有终止事由，范围外保持未定）；全体放弃事实由外部核定。"
     externalFacts := ["是否已由全体受益人放弃受益权"] },
   fun allWaived => allWaived⟩

theorem terminationByAllWaiver_identity (a : FactStatus) :
    terminationByAllWaiver.expected a = a := by rfl

theorem terminationByAllWaiver_unknown_not_denied :
    terminationByAllWaiver.expected .undetermined = .undetermined := by decide

/-- 第46条第3款：部分放弃的受益权按文件规定的人→其他受益人→委托人或其继承人顺位归属。 -/
@[legal_model] def waiverAttributionOrder : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt46p3
     methods := [.literal, .systematic]
     conclusion := "部分受益人放弃受益权的，被放弃的受益权依次归属于信托文件规定的人、其他受益人、委托人或者其继承人。"
     scopeNote := "顺位门控 fail-closed：第一顺位（文件规定的人）成立即确定归属；第一顺位明确不存在才检查第二顺位（其他受益人）；前两位均不存在才落第三顺位（委托人或其继承人）。在先顺位未核定时保持未定，不得越级。三个顺位的具体归属人均由外部核定；镜像引文止于引导句，三项列举记于 scopeNote 并按官方全文核对，不伪造引文字句。"
     externalFacts := ["信托文件是否规定归属人", "是否有其他受益人", "是否有委托人或者其继承人"] },
   fun docDesignated otherBeneficiaries settlorOrHeir =>
     match docDesignated with
     | .established => .established
     | .undetermined => .undetermined
     | .negated =>
       match otherBeneficiaries with
       | .established => .established
       | .undetermined => .undetermined
       | .negated => settlorOrHeir⟩

theorem waiverAttributionOrder_first_priority (b c : FactStatus) :
    waiverAttributionOrder.expected .established b c = .established := by
  cases b <;> cases c <;> decide

theorem waiverAttributionOrder_first_undetermined_blocks (b c : FactStatus) :
    waiverAttributionOrder.expected .undetermined b c = .undetermined := by
  cases b <;> cases c <;> decide

theorem waiverAttributionOrder_second_priority (c : FactStatus) :
    waiverAttributionOrder.expected .negated .established c = .established := by
  cases c <;> decide

theorem waiverAttributionOrder_third_fallback :
    waiverAttributionOrder.expected .negated .negated .established = .established := by decide

theorem waiverAttributionOrder_all_absent :
    waiverAttributionOrder.expected .negated .negated .negated = .negated := by decide

-- ============ 第47条 受益权用于清偿债务 ============

@[legal_source] def srcArt47 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 47, "1"⟩
  quotation := "受益人不能清偿到期债务的，其信托受益权可以用于清偿债务，但法律、行政法规以及信托文件有限制性规定的除外。"

/-- 第47条：受益权清偿债务以不能清偿且无限制性规定为条件（裁量授权）。 -/
@[legal_model] def debtSatisfactionPermitted : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt47
     methods := [.literal, .systematic]
     conclusion := "受益人不能清偿到期债务且法律、行政法规、信托文件无限制性规定的，其信托受益权可以用于清偿债务。"
     scopeNote := "两项合取，negated 主导、fail-closed：存在限制性规定时禁止取反（不适用该授权）；『可以』为裁量授权，条件成立不等于必须用以清偿；不能清偿与限制性规定是否存在均由外部核定，未核定时保持未定。"
     externalFacts := ["受益人是否不能清偿到期债务", "法律、行政法规或信托文件是否有禁止／限制性规定"] },
   fun unableToPay noRestriction => unableToPay.and noRestriction⟩

theorem debtSatisfactionPermitted_established_iff (a b : FactStatus) :
    debtSatisfactionPermitted.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem debtSatisfactionPermitted_restriction_bars (a : FactStatus) :
    debtSatisfactionPermitted.expected a .negated = .negated := by
  cases a <;> decide

theorem debtSatisfactionPermitted_both_undetermined :
    debtSatisfactionPermitted.expected .undetermined .undetermined = .undetermined := by decide

-- ============ 第48条 受益权转让与继承 ============

@[legal_source] def srcArt48 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 48, "1"⟩
  quotation := "受益人的信托受益权可以依法转让和继承，但信托文件有限制性规定的除外。"

/-- 第48条：受益权依法转让继承以依法且无文件限制为条件（裁量授权）。 -/
@[legal_model] def transferPermitted : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt48
     methods := [.literal, .systematic]
     conclusion := "受益人的信托受益权可以依法转让和继承，但信托文件有限制性规定的除外。"
     scopeNote := "两项合取，negated 主导、fail-closed：信托文件有限制性规定时禁止取反；『依法』所含形式与程序要件由外部核定；『可以』为裁量授权，非羁束义务；任一事实未核定时保持未定。"
     externalFacts := ["转让或继承是否符合法定形式与程序", "信托文件是否有限制性规定"] },
   fun lawfulForm noDocRestriction => lawfulForm.and noDocRestriction⟩

theorem transferPermitted_established_iff (a b : FactStatus) :
    transferPermitted.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem transferPermitted_doc_restriction_bars (a : FactStatus) :
    transferPermitted.expected a .negated = .negated := by
  cases a <;> decide

theorem transferPermitted_both_undetermined :
    transferPermitted.expected .undetermined .undetermined = .undetermined := by decide

end CnLaw.Semantics.CivilCommercial.Trust.BeneficiaryRights
