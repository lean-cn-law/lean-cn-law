import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国献血法》第一条：立法目的

现行《中华人民共和国献血法》（`cn_04_032`，1997-12-29 通过，1998-10-01 施行）第一条：

为保证医疗临床用血需要和安全，保障献血者和用血者身体健康，发扬人道主义精神，促进社会主义物质文明和精神文明建设，制定本法。

本模块核验第1条：保证医疗临床用血需要和安全 ∧ 保障献血者和用血者身体健康 ∧ 发扬人道主义精神 ∧ 促进社会主义物质文明和精神文明建设 → 第1条要求成立。
上述目的的实现及具体认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.BloodDonation.Purpose

open CnLaw CnLaw.Organization

@[legal_model] structure PurposeFacts where
  /-- 保证医疗临床用血需要和安全。 -/
  ensuresClinicalBloodUseNeedAndSafety : FactStatus
  /-- 保障献血者和用血者身体健康。 -/
  protectsHealthOfDonorsAndRecipients : FactStatus
  /-- 发扬人道主义精神。 -/
  promotesHumanitarianSpirit : FactStatus
  /-- 促进社会主义物质文明和精神文明建设。 -/
  promotesMaterialAndSpiritualCivilization : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art1Purpose :
    LegalModel (PurposeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_032", "1997-12-29"⟩ 1 "1"
       "为保证医疗临床用血需要和安全，保障献血者和用血者身体健康，发扬人道主义精神，促进社会主义物质文明和精神文明建设，制定本法。"
     methods := [.literal]
     conclusion := "保证医疗临床用血需要和安全 ∧ 保障献血者和用血者身体健康 ∧ 发扬人道主义精神 ∧ 促进社会主义物质文明和精神文明建设的，第1条要求成立；四项目的之一不成立的不成立。"
     scopeNote := "只核第1条四项目的：临床用血需要安全、献血用血者健康、人道主义精神及两个文明建设的认定由外部事实或有权解释核定。"
     externalFacts := ["是否保证医疗临床用血需要和安全，是否保障献血者和用血者身体健康，是否发扬人道主义精神，是否促进社会主义物质文明和精神文明建设。"] },
   fun f =>
     ((f.ensuresClinicalBloodUseNeedAndSafety.and
        f.protectsHealthOfDonorsAndRecipients).and
        f.promotesHumanitarianSpirit).and
        f.promotesMaterialAndSpiritualCivilization⟩

theorem art1_purpose_iff (f : PurposeFacts) :
    art1Purpose.expected f = .established ↔
      (f.ensuresClinicalBloodUseNeedAndSafety = .established ∧
        f.protectsHealthOfDonorsAndRecipients = .established ∧
        f.promotesHumanitarianSpirit = .established ∧
        f.promotesMaterialAndSpiritualCivilization = .established) := by
  unfold art1Purpose
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art1_purpose_negated_iff (f : PurposeFacts) :
    art1Purpose.expected f = .negated ↔
      (f.ensuresClinicalBloodUseNeedAndSafety = .negated ∨
        f.protectsHealthOfDonorsAndRecipients = .negated ∨
        f.promotesHumanitarianSpirit = .negated ∨
        f.promotesMaterialAndSpiritualCivilization = .negated) := by
  unfold art1Purpose
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art1_purpose_edges :
    art1Purpose.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art1Purpose.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art1Purpose.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art1Purpose.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art1Purpose.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art1Purpose.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art1Purpose.reading.source.provision.article.base,
        art1Purpose.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(1, "1")] := rfl

end CnLaw.Semantics.Administrative.BloodDonation.Purpose
