import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国律师法》第一条：立法目的

现行《中华人民共和国律师法》（`cn_04_027`，2026-08-28 第四次修正，2026-09-01 施行）第一条：

为了完善律师制度，规范律师执业行为，保障律师依法执业，发挥律师在社会主义法治建设中的作用，根据宪法，制定本法。

本模块核验第1条：完善律师制度 ∧ 规范律师执业行为 ∧ 保障律师依法执业 ∧ 发挥律师在社会主义法治建设中的作用 ∧ 根据宪法制定 → 第1条目的成立。
各项目的的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.LawyersAndNotarization.LawyerPurpose

open CnLaw CnLaw.Organization

@[legal_model] structure LawyerPurposeFacts where
  /-- 完善律师制度。 -/
  perfectsLawyerSystem : FactStatus
  /-- 规范律师执业行为。 -/
  regulatesLawyerPracticeConduct : FactStatus
  /-- 保障律师依法执业。 -/
  safeguardsLawyersPracticingPerLaw : FactStatus
  /-- 发挥律师在社会主义法治建设中的作用。 -/
  givesPlayToLawyersRoleInSocialistRuleOfLawConstruction : FactStatus
  /-- 根据宪法制定本法。 -/
  enactedPerConstitution : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art1LawyerPurpose :
    LegalModel (LawyerPurposeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_027", "2026-09-01"⟩ 1 "1"
       "为了完善律师制度，规范律师执业行为，保障律师依法执业，发挥律师在社会主义法治建设中的作用，根据宪法，制定本法。"
     methods := [.literal]
     conclusion := "完善律师制度 ∧ 规范律师执业行为 ∧ 保障律师依法执业 ∧ 发挥律师在社会主义法治建设中的作用 ∧ 根据宪法的，第1条立法目的成立；五要件之一不成立的不成立。"
     scopeNote := "只核第1条五项目的；制度完善、执业规范、执业保障、作用发挥与宪法依据的认定由外部事实或有权解释核定。"
     externalFacts := ["是否完善律师制度，是否规范律师执业行为，是否保障律师依法执业，是否发挥律师在社会主义法治建设中的作用，是否根据宪法制定本法。"] },
   fun f =>
     ((((f.perfectsLawyerSystem.and
        f.regulatesLawyerPracticeConduct).and
        f.safeguardsLawyersPracticingPerLaw).and
        f.givesPlayToLawyersRoleInSocialistRuleOfLawConstruction).and
        f.enactedPerConstitution)⟩

theorem art1_lawyer_purpose_iff (f : LawyerPurposeFacts) :
    art1LawyerPurpose.expected f = .established ↔
      (f.perfectsLawyerSystem = .established ∧
        f.regulatesLawyerPracticeConduct = .established ∧
        f.safeguardsLawyersPracticingPerLaw = .established ∧
        f.givesPlayToLawyersRoleInSocialistRuleOfLawConstruction = .established ∧
        f.enactedPerConstitution = .established) := by
  unfold art1LawyerPurpose
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art1_lawyer_purpose_negated_iff (f : LawyerPurposeFacts) :
    art1LawyerPurpose.expected f = .negated ↔
      (f.perfectsLawyerSystem = .negated ∨
        f.regulatesLawyerPracticeConduct = .negated ∨
        f.safeguardsLawyersPracticingPerLaw = .negated ∨
        f.givesPlayToLawyersRoleInSocialistRuleOfLawConstruction = .negated ∨
        f.enactedPerConstitution = .negated) := by
  unfold art1LawyerPurpose
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art1_lawyer_purpose_edges :
    art1LawyerPurpose.expected ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art1LawyerPurpose.expected ⟨.negated, .established, .established, .established, .established⟩ = .negated ∧
    art1LawyerPurpose.expected ⟨.established, .negated, .established, .established, .established⟩ = .negated ∧
    art1LawyerPurpose.expected ⟨.established, .established, .negated, .established, .established⟩ = .negated ∧
    art1LawyerPurpose.expected ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art1LawyerPurpose.expected ⟨.established, .established, .established, .established, .negated⟩ = .negated ∧
    art1LawyerPurpose.expected ⟨.undetermined, .established, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art1LawyerPurpose.reading.source.provision.article.base,
        art1LawyerPurpose.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(1, "1")] := rfl

end CnLaw.Semantics.Administrative.LawyersAndNotarization.LawyerPurpose
