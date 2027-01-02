import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第十条：青少年和学校体育

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第十条：

国家优先发展青少年和学校体育，坚持体育和教育融合，文化学习和体育锻炼协调，体魄与人格并重，促进青少年全面发展。

本模块核验第10条：优先发展青少年和学校体育 ∧ 坚持体育和教育融合 ∧ 文化学习和体育锻炼协调 ∧ 体魄与人格并重 ∧ 促进青少年全面发展 → 第10条要求成立。
各项要求与青少年全面发展的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.YouthAndSchoolSports

open CnLaw CnLaw.Organization

@[legal_model] structure YouthAndSchoolSportsFacts where
  /-- 国家优先发展青少年和学校体育。 -/
  prioritizesYouthAndSchoolSports : FactStatus
  /-- 坚持体育和教育融合。 -/
  adheresToIntegrationOfSportsAndEducation : FactStatus
  /-- 文化学习和体育锻炼协调。 -/
  coordinatesCulturalStudyAndPhysicalExercise : FactStatus
  /-- 体魄与人格并重。 -/
  givesEqualWeightToPhysiqueAndCharacter : FactStatus
  /-- 促进青少年全面发展。 -/
  promotesAllRoundDevelopmentOfYouth : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art10YouthAndSchoolSports :
    LegalModel (YouthAndSchoolSportsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 10 "1"
       "国家优先发展青少年和学校体育，坚持体育和教育融合，文化学习和体育锻炼协调，体魄与人格并重，促进青少年全面发展。"
     methods := [.literal]
     conclusion := "优先发展青少年和学校体育 ∧ 坚持体育和教育融合 ∧ 文化学习和体育锻炼协调 ∧ 体魄与人格并重 ∧ 促进青少年全面发展的，第10条要求成立；五要件之一不成立的不成立。"
     scopeNote := "只核第10条五要件：各项要求与青少年全面发展的认定由外部事实或有权解释核定。"
     externalFacts := ["是否优先发展青少年和学校体育，是否坚持体育和教育融合，是否文化学习和体育锻炼协调，是否体魄与人格并重，是否促进青少年全面发展。"] },
   fun f =>
     (((f.prioritizesYouthAndSchoolSports.and
        f.adheresToIntegrationOfSportsAndEducation).and
        f.coordinatesCulturalStudyAndPhysicalExercise).and
        f.givesEqualWeightToPhysiqueAndCharacter).and
        f.promotesAllRoundDevelopmentOfYouth⟩

theorem art10_youth_school_sports_iff (f : YouthAndSchoolSportsFacts) :
    art10YouthAndSchoolSports.expected f = .established ↔
      (f.prioritizesYouthAndSchoolSports = .established ∧
        f.adheresToIntegrationOfSportsAndEducation = .established ∧
        f.coordinatesCulturalStudyAndPhysicalExercise = .established ∧
        f.givesEqualWeightToPhysiqueAndCharacter = .established ∧
        f.promotesAllRoundDevelopmentOfYouth = .established) := by
  unfold art10YouthAndSchoolSports
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art10_youth_school_sports_negated_iff (f : YouthAndSchoolSportsFacts) :
    art10YouthAndSchoolSports.expected f = .negated ↔
      (f.prioritizesYouthAndSchoolSports = .negated ∨
        f.adheresToIntegrationOfSportsAndEducation = .negated ∨
        f.coordinatesCulturalStudyAndPhysicalExercise = .negated ∨
        f.givesEqualWeightToPhysiqueAndCharacter = .negated ∨
        f.promotesAllRoundDevelopmentOfYouth = .negated) := by
  unfold art10YouthAndSchoolSports
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art10_youth_school_sports_edges :
    art10YouthAndSchoolSports.expected ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art10YouthAndSchoolSports.expected ⟨.negated, .established, .established, .established, .established⟩ = .negated ∧
    art10YouthAndSchoolSports.expected ⟨.established, .negated, .established, .established, .established⟩ = .negated ∧
    art10YouthAndSchoolSports.expected ⟨.established, .established, .negated, .established, .established⟩ = .negated ∧
    art10YouthAndSchoolSports.expected ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art10YouthAndSchoolSports.expected ⟨.established, .established, .established, .established, .negated⟩ = .negated ∧
    art10YouthAndSchoolSports.expected ⟨.undetermined, .established, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art10YouthAndSchoolSports.reading.source.provision.article.base,
        art10YouthAndSchoolSports.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(10, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.YouthAndSchoolSports
