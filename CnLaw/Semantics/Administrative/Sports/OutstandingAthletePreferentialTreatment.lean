import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第四十六条：优秀运动员就业升学优待

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第四十六条：

国家对优秀运动员在就业和升学方面给予优待。

本模块核验第46条：国家对优秀运动员就业方面给予优待 ∧ 国家对优秀运动员升学方面给予优待 → 第46条要求成立。
“优秀运动员”“就业和升学”“优待”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.OutstandingAthletePreferentialTreatment

open CnLaw CnLaw.Organization

@[legal_model] structure OutstandingAthletePreferentialTreatmentFacts where
  /-- 国家对优秀运动员在就业方面给予优待。 -/
  preferentialTreatmentInEmployment : FactStatus
  /-- 国家对优秀运动员在升学方面给予优待。 -/
  preferentialTreatmentInFurtherEducation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art46OutstandingAthletePreferentialTreatment :
    LegalModel (OutstandingAthletePreferentialTreatmentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 46 "1"
       "国家对优秀运动员在就业和升学方面给予优待。"
     methods := [.literal]
     conclusion := "国家对优秀运动员就业方面给予优待 ∧ 国家对优秀运动员升学方面给予优待的，第46条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第46条两要件：“优秀运动员”“就业和升学”“优待”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否在就业方面给予优秀运动员优待，是否在升学方面给予优秀运动员优待。"] },
   fun f =>
     f.preferentialTreatmentInEmployment.and
       f.preferentialTreatmentInFurtherEducation⟩

theorem art46_outstanding_athlete_treatment_iff (f : OutstandingAthletePreferentialTreatmentFacts) :
    art46OutstandingAthletePreferentialTreatment.expected f = .established ↔
      (f.preferentialTreatmentInEmployment = .established ∧
        f.preferentialTreatmentInFurtherEducation = .established) := by
  unfold art46OutstandingAthletePreferentialTreatment
  simp only [FactStatus.and_eq_established_iff]

theorem art46_outstanding_athlete_treatment_negated_iff (f : OutstandingAthletePreferentialTreatmentFacts) :
    art46OutstandingAthletePreferentialTreatment.expected f = .negated ↔
      (f.preferentialTreatmentInEmployment = .negated ∨
        f.preferentialTreatmentInFurtherEducation = .negated) := by
  unfold art46OutstandingAthletePreferentialTreatment
  simp only [FactStatus.and_eq_negated_iff]

theorem art46_outstanding_athlete_treatment_edges :
    art46OutstandingAthletePreferentialTreatment.expected ⟨.established, .established⟩ = .established ∧
    art46OutstandingAthletePreferentialTreatment.expected ⟨.negated, .established⟩ = .negated ∧
    art46OutstandingAthletePreferentialTreatment.expected ⟨.established, .negated⟩ = .negated ∧
    art46OutstandingAthletePreferentialTreatment.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art46OutstandingAthletePreferentialTreatment.reading.source.provision.article.base,
        art46OutstandingAthletePreferentialTreatment.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(46, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.OutstandingAthletePreferentialTreatment
