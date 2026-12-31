import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第九条：开展和参加体育活动的原则

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第九条：

开展和参加体育活动，应当遵循依法合规、诚实守信、尊重科学、因地制宜、勤俭节约、保障安全的原则。

本模块核验第9条：开展和参加体育活动 ∧ 依法合规 ∧ 诚实守信 ∧ 尊重科学 ∧ 因地制宜 ∧ 勤俭节约 ∧ 保障安全 → 第9条要求成立。
各项原则的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.ActivityPrinciples

open CnLaw CnLaw.Organization

@[legal_model] structure ActivityPrinciplesFacts where
  /-- 开展和参加体育活动。 -/
  conductsOrParticipatesInSportsActivities : FactStatus
  /-- 依法合规。 -/
  lawfullyAndCompliantly : FactStatus
  /-- 诚实守信。 -/
  honestlyAndInGoodFaith : FactStatus
  /-- 尊重科学。 -/
  respectsScience : FactStatus
  /-- 因地制宜。 -/
  adaptsToLocalConditions : FactStatus
  /-- 勤俭节约。 -/
  practisesDiligenceAndThrift : FactStatus
  /-- 保障安全。 -/
  ensuresSafety : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art9ActivityPrinciples :
    LegalModel (ActivityPrinciplesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 9 "1"
       "开展和参加体育活动，应当遵循依法合规、诚实守信、尊重科学、因地制宜、勤俭节约、保障安全的原则。"
     methods := [.literal]
     conclusion := "开展和参加体育活动 ∧ 依法合规 ∧ 诚实守信 ∧ 尊重科学 ∧ 因地制宜 ∧ 勤俭节约 ∧ 保障安全的，第9条要求成立；七要件之一不成立的不成立。"
     scopeNote := "只核第9条七要件：开展和参加体育活动及六项原则的认定由外部事实或有权解释核定。"
     externalFacts := ["是否开展或参加体育活动，是否依法合规，是否诚实守信，是否尊重科学，是否因地制宜，是否勤俭节约，是否保障安全。"] },
   fun f =>
     (((((f.conductsOrParticipatesInSportsActivities.and
        f.lawfullyAndCompliantly).and f.honestlyAndInGoodFaith).and
        f.respectsScience).and f.adaptsToLocalConditions).and
        f.practisesDiligenceAndThrift).and f.ensuresSafety⟩

theorem art9_activity_principles_iff (f : ActivityPrinciplesFacts) :
    art9ActivityPrinciples.expected f = .established ↔
      (f.conductsOrParticipatesInSportsActivities = .established ∧
        f.lawfullyAndCompliantly = .established ∧
        f.honestlyAndInGoodFaith = .established ∧
        f.respectsScience = .established ∧
        f.adaptsToLocalConditions = .established ∧
        f.practisesDiligenceAndThrift = .established ∧
        f.ensuresSafety = .established) := by
  unfold art9ActivityPrinciples
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art9_activity_principles_negated_iff (f : ActivityPrinciplesFacts) :
    art9ActivityPrinciples.expected f = .negated ↔
      (f.conductsOrParticipatesInSportsActivities = .negated ∨
        f.lawfullyAndCompliantly = .negated ∨
        f.honestlyAndInGoodFaith = .negated ∨
        f.respectsScience = .negated ∨
        f.adaptsToLocalConditions = .negated ∨
        f.practisesDiligenceAndThrift = .negated ∨
        f.ensuresSafety = .negated) := by
  unfold art9ActivityPrinciples
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art9_activity_principles_edges :
    art9ActivityPrinciples.expected ⟨.established, .established, .established, .established, .established, .established, .established⟩ = .established ∧
    art9ActivityPrinciples.expected ⟨.negated, .established, .established, .established, .established, .established, .established⟩ = .negated ∧
    art9ActivityPrinciples.expected ⟨.established, .negated, .established, .established, .established, .established, .established⟩ = .negated ∧
    art9ActivityPrinciples.expected ⟨.established, .established, .negated, .established, .established, .established, .established⟩ = .negated ∧
    art9ActivityPrinciples.expected ⟨.established, .established, .established, .negated, .established, .established, .established⟩ = .negated ∧
    art9ActivityPrinciples.expected ⟨.established, .established, .established, .established, .negated, .established, .established⟩ = .negated ∧
    art9ActivityPrinciples.expected ⟨.established, .established, .established, .established, .established, .negated, .established⟩ = .negated ∧
    art9ActivityPrinciples.expected ⟨.established, .established, .established, .established, .established, .established, .negated⟩ = .negated ∧
    art9ActivityPrinciples.expected ⟨.undetermined, .established, .established, .established, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art9ActivityPrinciples.reading.source.provision.article.base,
        art9ActivityPrinciples.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(9, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.ActivityPrinciples
