import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国集会游行示威法》第一条：立法目的与宪法依据

现行《中华人民共和国集会游行示威法》（`cn_02_015`，2009-08-27 修正并施行）第一条：

为了保障公民依法行使集会、游行、示威的权利，维护社会安定和公共秩序，根据宪法，制定本法。

本模块核验第1条：保障公民依法行使集会、游行、示威权利 ∧ 维护社会安定和公共秩序 ∧ 根据宪法 → 第1条要求成立。
上述目的与依据的实现及具体认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.Assembly.Purpose

open CnLaw CnLaw.Organization

@[legal_model] structure PurposeFacts where
  /-- 保障公民依法行使集会、游行、示威的权利。 -/
  safeguardsCitizensExerciseRightsPerLaw : FactStatus
  /-- 维护社会安定和公共秩序。 -/
  maintainsSocialStabilityAndPublicOrder : FactStatus
  /-- 根据宪法。 -/
  basedOnConstitution : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art1Purpose :
    LegalModel (PurposeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_015", "2009-08-27"⟩ 1 "1"
       "为了保障公民依法行使集会、游行、示威的权利，维护社会安定和公共秩序，根据宪法，制定本法。"
     methods := [.literal]
     conclusion := "保障公民依法行使集会、游行、示威权利 ∧ 维护社会安定和公共秩序 ∧ 根据宪法的，第1条要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第1条三要件：权利保障、社会安定与公共秩序、宪法依据的认定由外部事实或有权解释核定。"
     externalFacts := ["是否保障公民依法行使集会、游行、示威的权利，是否维护社会安定和公共秩序，是否根据宪法。"] },
   fun f =>
     (f.safeguardsCitizensExerciseRightsPerLaw.and
        f.maintainsSocialStabilityAndPublicOrder).and
        f.basedOnConstitution⟩

theorem art1_purpose_iff (f : PurposeFacts) :
    art1Purpose.expected f = .established ↔
      (f.safeguardsCitizensExerciseRightsPerLaw = .established ∧
        f.maintainsSocialStabilityAndPublicOrder = .established ∧
        f.basedOnConstitution = .established) := by
  unfold art1Purpose
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art1_purpose_negated_iff (f : PurposeFacts) :
    art1Purpose.expected f = .negated ↔
      (f.safeguardsCitizensExerciseRightsPerLaw = .negated ∨
        f.maintainsSocialStabilityAndPublicOrder = .negated ∨
        f.basedOnConstitution = .negated) := by
  unfold art1Purpose
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art1_purpose_edges :
    art1Purpose.expected ⟨.established, .established, .established⟩ = .established ∧
    art1Purpose.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art1Purpose.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art1Purpose.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art1Purpose.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art1Purpose.reading.source.provision.article.base,
        art1Purpose.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(1, "1")] := rfl

end CnLaw.Semantics.Constitutional.Assembly.Purpose
