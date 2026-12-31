import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国献血法》第四条：卫生行政部门监督管理与红十字会参与推动

现行《中华人民共和国献血法》（`cn_04_032`，1997-12-29 通过，1998-10-01 施行）第四条：

县级以上各级人民政府卫生行政部门监督管理献血工作。

各级红十字会依法参与、推动献血工作。

本模块分款核验第4条：
- 第1款：县级以上各级人民政府卫生行政部门 ∧ 监督管理献血工作 → 第1款要求成立。
- 第2款：各级红十字会 ∧ 依法参与、推动献血工作 → 第2款要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.BloodDonation.SupervisionAndRedCross

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_032", "1997-12-29", 4, "1"⟩
  quotation := "县级以上各级人民政府卫生行政部门监督管理献血工作。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_032", "1997-12-29", 4, "2"⟩
  quotation := "各级红十字会依法参与、推动献血工作。"

@[legal_model] structure HealthDepartmentSupervisionFacts where
  /-- 县级以上各级人民政府卫生行政部门。 -/
  countyOrAboveHealthDepartment : FactStatus
  /-- 监督管理献血工作。 -/
  supervisesBloodDonationWork : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art4HealthDepartmentSupervision :
    LegalModel (HealthDepartmentSupervisionFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "县级以上各级人民政府卫生行政部门 ∧ 监督管理献血工作的，第4条第1款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第4条第1款两要件：行政部门层级与监督管理行为的认定由外部事实或有权解释核定。"
     externalFacts := ["是否为县级以上各级人民政府卫生行政部门，是否监督管理献血工作。"] },
   fun f =>
     f.countyOrAboveHealthDepartment.and f.supervisesBloodDonationWork⟩

theorem art4_health_department_supervision_iff (f : HealthDepartmentSupervisionFacts) :
    art4HealthDepartmentSupervision.expected f = .established ↔
      (f.countyOrAboveHealthDepartment = .established ∧
        f.supervisesBloodDonationWork = .established) := by
  unfold art4HealthDepartmentSupervision
  simp only [FactStatus.and_eq_established_iff]

theorem art4_health_department_supervision_negated_iff (f : HealthDepartmentSupervisionFacts) :
    art4HealthDepartmentSupervision.expected f = .negated ↔
      (f.countyOrAboveHealthDepartment = .negated ∨
        f.supervisesBloodDonationWork = .negated) := by
  unfold art4HealthDepartmentSupervision
  simp only [FactStatus.and_eq_negated_iff]

theorem art4_health_department_supervision_edges :
    art4HealthDepartmentSupervision.expected ⟨.established, .established⟩ = .established ∧
    art4HealthDepartmentSupervision.expected ⟨.negated, .established⟩ = .negated ∧
    art4HealthDepartmentSupervision.expected ⟨.established, .negated⟩ = .negated ∧
    art4HealthDepartmentSupervision.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure RedCrossParticipationFacts where
  /-- 各级红十字会。 -/
  allLevelsRedCross : FactStatus
  /-- 依法参与、推动献血工作。 -/
  participatesAndPromotesPerLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art4RedCrossParticipation :
    LegalModel (RedCrossParticipationFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "各级红十字会 ∧ 依法参与、推动献血工作的，第4条第2款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第4条第2款两要件：红十字会主体资格与依法参与推动行为的认定由外部事实或有权解释核定。"
     externalFacts := ["是否为各级红十字会，是否依法参与、推动献血工作。"] },
   fun f =>
     f.allLevelsRedCross.and f.participatesAndPromotesPerLaw⟩

theorem art4_red_cross_participation_iff (f : RedCrossParticipationFacts) :
    art4RedCrossParticipation.expected f = .established ↔
      (f.allLevelsRedCross = .established ∧
        f.participatesAndPromotesPerLaw = .established) := by
  unfold art4RedCrossParticipation
  simp only [FactStatus.and_eq_established_iff]

theorem art4_red_cross_participation_negated_iff (f : RedCrossParticipationFacts) :
    art4RedCrossParticipation.expected f = .negated ↔
      (f.allLevelsRedCross = .negated ∨
        f.participatesAndPromotesPerLaw = .negated) := by
  unfold art4RedCrossParticipation
  simp only [FactStatus.and_eq_negated_iff]

theorem art4_red_cross_participation_edges :
    art4RedCrossParticipation.expected ⟨.established, .established⟩ = .established ∧
    art4RedCrossParticipation.expected ⟨.negated, .established⟩ = .negated ∧
    art4RedCrossParticipation.expected ⟨.established, .negated⟩ = .negated ∧
    art4RedCrossParticipation.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art4HealthDepartmentSupervision.reading.source.provision.article.base,
        art4HealthDepartmentSupervision.reading.source.provision.paragraph),
     (art4RedCrossParticipation.reading.source.provision.article.base,
        art4RedCrossParticipation.reading.source.provision.paragraph)] =
      [(4, "1"), (4, "2")] := rfl

end CnLaw.Semantics.Administrative.BloodDonation.SupervisionAndRedCross
