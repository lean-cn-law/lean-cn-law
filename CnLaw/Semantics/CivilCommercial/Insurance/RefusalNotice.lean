import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国保险法》第二十四条：拒绝赔付通知及理由说明

现行《中华人民共和国保险法》（`cn_03_010`，2015-04-24 修正并施行）第二十四条：

保险人依照本法第二十三条的规定作出核定后，对不属于保险责任的，应当自作出核定之日起三日内向被保险人或者受益人发出拒绝赔偿或者拒绝给付保险金通知书，并说明理由。

本模块核验第24条：依照第23条作出核定 ∧ 不属于保险责任 ∧ 自作出核定之日起三日内（`daysSinceAssessment ≤ 3`）∧ 发出拒绝赔偿或者拒绝给付保险金通知书 ∧ 说明理由 → 第24条要求成立。
上述概念的认定，均由外部事实或有权解释核定。

本模块不认定立法缺陷。
-/

namespace CnLaw.Semantics.CivilCommercial.Insurance.RefusalNotice

open CnLaw CnLaw.Organization

@[legal_model] structure RefusalNoticeFacts where
  /-- 保险人依照本法第二十三条的规定作出核定。 -/
  assessmentMadePerArt23 : FactStatus
  /-- 不属于保险责任。 -/
  doesNotBelongToInsuranceLiability : FactStatus
  /-- 自作出核定之日起到发出通知书所经过的天数（自然日，精确整数）。 -/
  daysSinceAssessment : Nat
  /-- 向被保险人或者受益人发出拒绝赔偿或者拒绝给付保险金通知书。 -/
  issuedRefusalNotice : FactStatus
  /-- 说明理由。 -/
  statedReasons : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art24RefusalNotice :
    LegalModel (RefusalNoticeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_010", "2015-04-24"⟩ 24 "1"
       "保险人依照本法第二十三条的规定作出核定后，对不属于保险责任的，应当自作出核定之日起三日内向被保险人或者受益人发出拒绝赔偿或者拒绝给付保险金通知书，并说明理由。"
     methods := [.literal]
     conclusion := "依照第23条作出核定 ∧ 不属于保险责任 ∧ 自作出核定之日起三日内（daysSinceAssessment ≤ 3）∧ 发出拒绝赔偿或者拒绝给付保险金通知书 ∧ 说明理由的，第24条要求成立；否则不成立。"
     scopeNote := "只核第24条：核定、责任归属、通知与理由的认定由外部事实或有权解释核定；三日期限以精确整数天数表达。"
     externalFacts := ["是否依照第23条作出核定，是否不属于保险责任，自作出核定之日起已过几日，是否发出拒绝赔偿或者拒绝给付保险金通知书，是否说明理由。"] },
   fun f =>
     (((f.assessmentMadePerArt23.and f.doesNotBelongToInsuranceLiability).and
          (FactStatus.ofBool (decide (f.daysSinceAssessment ≤ 3)))).and
        f.issuedRefusalNotice).and f.statedReasons⟩

theorem art24_refusal_notice_iff (f : RefusalNoticeFacts) :
    art24RefusalNotice.expected f = .established ↔
      (f.assessmentMadePerArt23 = .established ∧
        f.doesNotBelongToInsuranceLiability = .established ∧
        f.daysSinceAssessment ≤ 3 ∧
        f.issuedRefusalNotice = .established ∧
        f.statedReasons = .established) := by
  unfold art24RefusalNotice
  by_cases h : f.daysSinceAssessment ≤ 3 <;>
    simp [FactStatus.and_eq_established_iff, FactStatus.ofBool, h] <;>
    grind

theorem art24_refusal_notice_negated_iff (f : RefusalNoticeFacts) :
    art24RefusalNotice.expected f = .negated ↔
      (f.assessmentMadePerArt23 = .negated ∨
        f.doesNotBelongToInsuranceLiability = .negated ∨
        ¬ f.daysSinceAssessment ≤ 3 ∨
        f.issuedRefusalNotice = .negated ∨
        f.statedReasons = .negated) := by
  unfold art24RefusalNotice
  by_cases h : f.daysSinceAssessment ≤ 3 <;>
    simp [FactStatus.and_eq_negated_iff, FactStatus.ofBool, h] <;>
    grind

theorem art24_refusal_notice_edges :
    art24RefusalNotice.expected ⟨.established, .established, 3, .established, .established⟩ = .established ∧
    art24RefusalNotice.expected ⟨.established, .established, 4, .established, .established⟩ = .negated ∧
    art24RefusalNotice.expected ⟨.negated, .established, 1, .established, .established⟩ = .negated ∧
    art24RefusalNotice.expected ⟨.established, .established, 1, .negated, .established⟩ = .negated ∧
    art24RefusalNotice.expected ⟨.established, .established, 1, .established, .negated⟩ = .negated ∧
    art24RefusalNotice.expected ⟨.undetermined, .established, 3, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art24RefusalNotice.reading.source.provision.article.base,
        art24RefusalNotice.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(24, "1")] := rfl

end CnLaw.Semantics.CivilCommercial.Insurance.RefusalNotice
