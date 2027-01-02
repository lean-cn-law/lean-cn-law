import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第二十三条：特殊群体参加全民健身活动的关心与保障

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第二十三条：

全社会应当关心和支持未成年人、妇女、老年人、残疾人参加全民健身活动。各级人民政府应当采取措施，为未成年人、妇女、老年人、残疾人安全参加全民健身活动提供便利和保障。

本模块核验第23条：全社会关心和支持特殊群体参加全民健身活动 ∧ 各级人民政府采取措施 ∧ 为特殊群体安全参加全民健身活动提供便利和保障 → 第23条要求成立。
关心、支持、措施、便利与保障的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.SpecialGroupsFitnessSupport

open CnLaw CnLaw.Organization

@[legal_model] structure SpecialGroupsFitnessSupportFacts where
  /-- 全社会关心和支持未成年人、妇女、老年人、残疾人参加全民健身活动。 -/
  societyCaresForAndSupportsSpecialGroupsParticipation : FactStatus
  /-- 各级人民政府应当采取措施。 -/
  governmentsAtAllLevelsTakeMeasures : FactStatus
  /-- 为未成年人、妇女、老年人、残疾人安全参加全民健身活动提供便利和保障。 -/
  providesConvenienceAndSafeguardsForSafeParticipation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art23SpecialGroupsFitnessSupport :
    LegalModel (SpecialGroupsFitnessSupportFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 23 "1"
       "全社会应当关心和支持未成年人、妇女、老年人、残疾人参加全民健身活动。各级人民政府应当采取措施，为未成年人、妇女、老年人、残疾人安全参加全民健身活动提供便利和保障。"
     methods := [.literal]
     conclusion := "全社会关心和支持特殊群体参加全民健身活动 ∧ 各级人民政府采取措施 ∧ 为特殊群体安全参加全民健身活动提供便利和保障的，第23条要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第23条三要件：关心、支持、措施、便利与保障的认定由外部事实或有权解释核定。"
     externalFacts := ["是否全社会关心和支持特殊群体参加全民健身活动，是否各级人民政府采取措施，是否为特殊群体安全参加全民健身活动提供便利和保障。"] },
   fun f =>
     (f.societyCaresForAndSupportsSpecialGroupsParticipation.and
        f.governmentsAtAllLevelsTakeMeasures).and
        f.providesConvenienceAndSafeguardsForSafeParticipation⟩

theorem art23_special_groups_fitness_support_iff (f : SpecialGroupsFitnessSupportFacts) :
    art23SpecialGroupsFitnessSupport.expected f = .established ↔
      (f.societyCaresForAndSupportsSpecialGroupsParticipation = .established ∧
        f.governmentsAtAllLevelsTakeMeasures = .established ∧
        f.providesConvenienceAndSafeguardsForSafeParticipation = .established) := by
  unfold art23SpecialGroupsFitnessSupport
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art23_special_groups_fitness_support_negated_iff (f : SpecialGroupsFitnessSupportFacts) :
    art23SpecialGroupsFitnessSupport.expected f = .negated ↔
      (f.societyCaresForAndSupportsSpecialGroupsParticipation = .negated ∨
        f.governmentsAtAllLevelsTakeMeasures = .negated ∨
        f.providesConvenienceAndSafeguardsForSafeParticipation = .negated) := by
  unfold art23SpecialGroupsFitnessSupport
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art23_special_groups_fitness_support_edges :
    art23SpecialGroupsFitnessSupport.expected ⟨.established, .established, .established⟩ = .established ∧
    art23SpecialGroupsFitnessSupport.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art23SpecialGroupsFitnessSupport.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art23SpecialGroupsFitnessSupport.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art23SpecialGroupsFitnessSupport.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art23SpecialGroupsFitnessSupport.reading.source.provision.article.base,
        art23SpecialGroupsFitnessSupport.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(23, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.SpecialGroupsFitnessSupport
