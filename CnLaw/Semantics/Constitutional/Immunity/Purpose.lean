import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国外国国家豁免法》第一条：立法目的

现行《中华人民共和国外国国家豁免法》（`cn_02_052`，2023-09-01 通过，2024-01-01 施行）第一条：

为了健全外国国家豁免制度，明确中华人民共和国的法院对涉及外国国家及其财产民事案件的管辖，保护当事人合法权益，维护国家主权平等，促进对外友好交往，根据宪法，制定本法。

本模块核验第1条：健全外国国家豁免制度 ∧ 明确中国法院对涉及外国国家及其财产民事案件的管辖 ∧ 保护当事人合法权益 ∧ 维护国家主权平等 ∧ 促进对外友好交往 ∧ 根据宪法 → 第1条目的成立。
各项目的的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.Immunity.Purpose

open CnLaw CnLaw.Organization

@[legal_model] structure PurposeFacts where
  /-- 健全外国国家豁免制度。 -/
  perfectsForeignStateImmunitySystem : FactStatus
  /-- 明确中华人民共和国法院对涉及外国国家及其财产民事案件的管辖。 -/
  clarifiesPRCCourtsJurisdictionOverCivilCases : FactStatus
  /-- 保护当事人合法权益。 -/
  protectsPartiesLawfulRightsAndInterests : FactStatus
  /-- 维护国家主权平等。 -/
  safeguardsSovereignEqualityOfStates : FactStatus
  /-- 促进对外友好交往。 -/
  promotesFriendlyForeignExchanges : FactStatus
  /-- 根据宪法。 -/
  enactedPerConstitution : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art1Purpose :
    LegalModel (PurposeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_052", "2023-09-01"⟩ 1 "1"
       "为了健全外国国家豁免制度，明确中华人民共和国的法院对涉及外国国家及其财产民事案件的管辖，保护当事人合法权益，维护国家主权平等，促进对外友好交往，根据宪法，制定本法。"
     methods := [.literal]
     conclusion := "健全豁免制度 ∧ 明确涉外国家及财产民事案件管辖 ∧ 保护当事人权益 ∧ 维护国家主权平等 ∧ 促进对外友好交往 ∧ 根据宪法的，第1条立法目的成立；六要件之一不成立的不成立。"
     scopeNote := "只核第1条六项目的；各项内涵的认定由外部事实或有权解释核定。"
     externalFacts := ["是否健全外国国家豁免制度，是否明确中国法院对涉及外国国家及其财产民事案件的管辖，是否保护当事人合法权益，是否维护国家主权平等，是否促进对外友好交往，是否根据宪法制定。"] },
   fun f =>
     (((((f.perfectsForeignStateImmunitySystem.and
        f.clarifiesPRCCourtsJurisdictionOverCivilCases).and
        f.protectsPartiesLawfulRightsAndInterests).and
        f.safeguardsSovereignEqualityOfStates).and
        f.promotesFriendlyForeignExchanges).and
        f.enactedPerConstitution)⟩

theorem art1_purpose_iff (f : PurposeFacts) :
    art1Purpose.expected f = .established ↔
      (f.perfectsForeignStateImmunitySystem = .established ∧
        f.clarifiesPRCCourtsJurisdictionOverCivilCases = .established ∧
        f.protectsPartiesLawfulRightsAndInterests = .established ∧
        f.safeguardsSovereignEqualityOfStates = .established ∧
        f.promotesFriendlyForeignExchanges = .established ∧
        f.enactedPerConstitution = .established) := by
  unfold art1Purpose
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art1_purpose_negated_iff (f : PurposeFacts) :
    art1Purpose.expected f = .negated ↔
      (f.perfectsForeignStateImmunitySystem = .negated ∨
        f.clarifiesPRCCourtsJurisdictionOverCivilCases = .negated ∨
        f.protectsPartiesLawfulRightsAndInterests = .negated ∨
        f.safeguardsSovereignEqualityOfStates = .negated ∨
        f.promotesFriendlyForeignExchanges = .negated ∨
        f.enactedPerConstitution = .negated) := by
  unfold art1Purpose
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art1_purpose_edges :
    art1Purpose.expected ⟨.established, .established, .established, .established, .established, .established⟩ = .established ∧
    art1Purpose.expected ⟨.negated, .established, .established, .established, .established, .established⟩ = .negated ∧
    art1Purpose.expected ⟨.established, .negated, .established, .established, .established, .established⟩ = .negated ∧
    art1Purpose.expected ⟨.established, .established, .negated, .established, .established, .established⟩ = .negated ∧
    art1Purpose.expected ⟨.established, .established, .established, .negated, .established, .established⟩ = .negated ∧
    art1Purpose.expected ⟨.established, .established, .established, .established, .negated, .established⟩ = .negated ∧
    art1Purpose.expected ⟨.established, .established, .established, .established, .established, .negated⟩ = .negated ∧
    art1Purpose.expected ⟨.undetermined, .established, .established, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art1Purpose.reading.source.provision.article.base,
        art1Purpose.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(1, "1")] := rfl

end CnLaw.Semantics.Constitutional.Immunity.Purpose
