import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国英雄烈士保护法》第二十八条：侵占、破坏、污损纪念设施的五类法律后果

现行《中华人民共和国英雄烈士保护法》（`cn_02_045`，2018-04-27 通过，2018-05-01 施行）第二十八条：

侵占、破坏、污损英雄烈士纪念设施的，由县级以上人民政府负责英雄烈士保护工作的部门责令改正；造成损失的，依法承担民事责任；被侵占、破坏、污损的纪念设施属于文物保护单位的，依照《中华人民共和国文物保护法》的规定处罚；构成违反治安管理行为的，由公安机关依法给予治安管理处罚；构成犯罪的，依法追究刑事责任。

本模块分项核验第28条五类后果：
- 责令改正（由县级以上负责部门）
- 造成损失 → 依法承担民事责任
- 属于文物保护单位 → 依照《文物保护法》处罚
- 构成违反治安管理行为 → 公安机关依法治安管理处罚
- 构成犯罪 → 依法追究刑事责任

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.HeroesMartyrs.MemorialFacilityViolationConsequences

open CnLaw CnLaw.Organization

@[legal_source] def articleText : LawSource.SourceText where
  provision := ⟨.registered "cn_02_045", "2018-04-27", 28, "1"⟩
  quotation := "侵占、破坏、污损英雄烈士纪念设施的，由县级以上人民政府负责英雄烈士保护工作的部门责令改正；造成损失的，依法承担民事责任；被侵占、破坏、污损的纪念设施属于文物保护单位的，依照《中华人民共和国文物保护法》的规定处罚；构成违反治安管理行为的，由公安机关依法给予治安管理处罚；构成犯罪的，依法追究刑事责任。"

@[legal_model] structure CorrectionOrderFacts where
  /-- 侵占、破坏、污损英雄烈士纪念设施。 -/
  encroachesDestroysOrDefacesMemorialFacilities : FactStatus
  /-- 由县级以上人民政府负责英雄烈士保护工作的部门责令改正。 -/
  orderedToCorrectByCountyLevelOrAboveCompetentDepartment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art28CorrectionOrder :
    LegalModel (CorrectionOrderFacts → FactStatus) :=
  ⟨{ source := articleText, methods := [.literal]
     conclusion := "未侵占破坏污损纪念设施 ∨ 县级以上负责部门责令改正的，第28条责令改正要求成立；侵占破坏污损而未被责令改正的不成立。"
     scopeNote := "只核第28条责令改正条件式：侵占破坏污损及县级以上负责部门责令改正的认定由外部事实或有权解释核定。"
     externalFacts := ["是否侵占、破坏、污损英雄烈士纪念设施", "是否由县级以上人民政府负责英雄烈士保护工作的部门责令改正"] },
   fun f =>
     f.encroachesDestroysOrDefacesMemorialFacilities.not.or
       f.orderedToCorrectByCountyLevelOrAboveCompetentDepartment⟩

theorem art28_correction_order_iff (f : CorrectionOrderFacts) :
    art28CorrectionOrder.expected f = .established ↔
      (f.encroachesDestroysOrDefacesMemorialFacilities = .negated ∨
        f.orderedToCorrectByCountyLevelOrAboveCompetentDepartment = .established) := by
  unfold art28CorrectionOrder
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art28_correction_order_negated_iff (f : CorrectionOrderFacts) :
    art28CorrectionOrder.expected f = .negated ↔
      (f.encroachesDestroysOrDefacesMemorialFacilities = .established ∧
        f.orderedToCorrectByCountyLevelOrAboveCompetentDepartment = .negated) := by
  unfold art28CorrectionOrder
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art28_correction_order_edges :
    art28CorrectionOrder.expected ⟨.negated, .negated⟩ = .established ∧
    art28CorrectionOrder.expected ⟨.established, .established⟩ = .established ∧
    art28CorrectionOrder.expected ⟨.established, .negated⟩ = .negated ∧
    art28CorrectionOrder.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure CivilLiabilityFacts where
  /-- 侵占、破坏、污损纪念设施造成损失。 -/
  protectionViolationCausesLoss : FactStatus
  /-- 依法承担民事责任。 -/
  bearsCivilLiabilityAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art28CivilLiability :
    LegalModel (CivilLiabilityFacts → FactStatus) :=
  ⟨{ source := articleText, methods := [.literal]
     conclusion := "未造成损失 ∨ 依法承担民事责任的，第28条民事责任要求成立；造成损失而未依法承担民事责任的不成立。"
     scopeNote := "只核第28条民事责任条件式：造成损失及依法承担民事责任的认定由外部事实或有权解释核定。"
     externalFacts := ["侵占、破坏、污损纪念设施是否造成损失", "是否依法承担民事责任"] },
   fun f =>
     f.protectionViolationCausesLoss.not.or f.bearsCivilLiabilityAccordingToLaw⟩

theorem art28_civil_liability_iff (f : CivilLiabilityFacts) :
    art28CivilLiability.expected f = .established ↔
      (f.protectionViolationCausesLoss = .negated ∨
        f.bearsCivilLiabilityAccordingToLaw = .established) := by
  unfold art28CivilLiability
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art28_civil_liability_negated_iff (f : CivilLiabilityFacts) :
    art28CivilLiability.expected f = .negated ↔
      (f.protectionViolationCausesLoss = .established ∧
        f.bearsCivilLiabilityAccordingToLaw = .negated) := by
  unfold art28CivilLiability
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art28_civil_liability_edges :
    art28CivilLiability.expected ⟨.negated, .negated⟩ = .established ∧
    art28CivilLiability.expected ⟨.established, .established⟩ = .established ∧
    art28CivilLiability.expected ⟨.established, .negated⟩ = .negated ∧
    art28CivilLiability.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure CulturalRelicsPenaltyFacts where
  /-- 被侵占、破坏、污损的纪念设施属于文物保护单位。 -/
  affectedMemorialFacilityIsProtectedCulturalRelicUnit : FactStatus
  /-- 依照《中华人民共和国文物保护法》的规定处罚。 -/
  penalizedPerCulturalRelicsProtectionLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art28CulturalRelicsPenalty :
    LegalModel (CulturalRelicsPenaltyFacts → FactStatus) :=
  ⟨{ source := articleText, methods := [.literal]
     conclusion := "纪念设施不属于文物保护单位 ∨ 依照《文物保护法》处罚的，第28条文物法处罚要求成立；属于文物保护单位而未依文物法处罚的不成立。"
     scopeNote := "只核第28条文物法处罚条件式：纪念设施属于文物保护单位及依照《文物保护法》处罚的认定由外部事实或有权解释核定。"
     externalFacts := ["被侵占、破坏、污损的纪念设施是否属于文物保护单位", "是否依照《中华人民共和国文物保护法》的规定处罚"] },
   fun f =>
     f.affectedMemorialFacilityIsProtectedCulturalRelicUnit.not.or
       f.penalizedPerCulturalRelicsProtectionLaw⟩

theorem art28_cultural_relics_penalty_iff (f : CulturalRelicsPenaltyFacts) :
    art28CulturalRelicsPenalty.expected f = .established ↔
      (f.affectedMemorialFacilityIsProtectedCulturalRelicUnit = .negated ∨
        f.penalizedPerCulturalRelicsProtectionLaw = .established) := by
  unfold art28CulturalRelicsPenalty
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art28_cultural_relics_penalty_negated_iff (f : CulturalRelicsPenaltyFacts) :
    art28CulturalRelicsPenalty.expected f = .negated ↔
      (f.affectedMemorialFacilityIsProtectedCulturalRelicUnit = .established ∧
        f.penalizedPerCulturalRelicsProtectionLaw = .negated) := by
  unfold art28CulturalRelicsPenalty
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art28_cultural_relics_penalty_edges :
    art28CulturalRelicsPenalty.expected ⟨.negated, .negated⟩ = .established ∧
    art28CulturalRelicsPenalty.expected ⟨.established, .established⟩ = .established ∧
    art28CulturalRelicsPenalty.expected ⟨.established, .negated⟩ = .negated ∧
    art28CulturalRelicsPenalty.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure PublicSecurityPenaltyFacts where
  /-- 构成违反治安管理行为。 -/
  constitutesViolationOfPublicSecurityManagement : FactStatus
  /-- 由公安机关依法给予治安管理处罚。 -/
  givenPublicSecurityPenaltyByPublicSecurityOrganAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art28PublicSecurityPenalty :
    LegalModel (PublicSecurityPenaltyFacts → FactStatus) :=
  ⟨{ source := articleText, methods := [.literal]
     conclusion := "未构成违反治安管理行为 ∨ 公安机关依法给予治安管理处罚的，第28条治安管理处罚要求成立；构成违反治安管理行为而未处罚的不成立。"
     scopeNote := "只核第28条治安管理处罚条件式：构成违反治安管理行为及公安机关依法处罚的认定由外部事实或有权解释核定。"
     externalFacts := ["是否构成违反治安管理行为", "是否由公安机关依法给予治安管理处罚"] },
   fun f =>
     f.constitutesViolationOfPublicSecurityManagement.not.or
       f.givenPublicSecurityPenaltyByPublicSecurityOrganAccordingToLaw⟩

theorem art28_public_security_penalty_iff (f : PublicSecurityPenaltyFacts) :
    art28PublicSecurityPenalty.expected f = .established ↔
      (f.constitutesViolationOfPublicSecurityManagement = .negated ∨
        f.givenPublicSecurityPenaltyByPublicSecurityOrganAccordingToLaw = .established) := by
  unfold art28PublicSecurityPenalty
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art28_public_security_penalty_negated_iff (f : PublicSecurityPenaltyFacts) :
    art28PublicSecurityPenalty.expected f = .negated ↔
      (f.constitutesViolationOfPublicSecurityManagement = .established ∧
        f.givenPublicSecurityPenaltyByPublicSecurityOrganAccordingToLaw = .negated) := by
  unfold art28PublicSecurityPenalty
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art28_public_security_penalty_edges :
    art28PublicSecurityPenalty.expected ⟨.negated, .negated⟩ = .established ∧
    art28PublicSecurityPenalty.expected ⟨.established, .established⟩ = .established ∧
    art28PublicSecurityPenalty.expected ⟨.established, .negated⟩ = .negated ∧
    art28PublicSecurityPenalty.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure CriminalLiabilityFacts where
  /-- 构成犯罪。 -/
  constitutesCrime : FactStatus
  /-- 依法追究刑事责任。 -/
  criminalLiabilityPursuedAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art28CriminalLiability :
    LegalModel (CriminalLiabilityFacts → FactStatus) :=
  ⟨{ source := articleText, methods := [.literal]
     conclusion := "未构成犯罪 ∨ 构成犯罪时依法追究刑事责任的，第28条刑事责任要求成立；构成犯罪而未追究的不成立。"
     scopeNote := "只核第28条刑事责任条件式：是否构成犯罪及依法追究刑事责任的认定由外部事实或有权解释核定。"
     externalFacts := ["是否构成犯罪", "是否依法追究刑事责任"] },
   fun f =>
     f.constitutesCrime.not.or f.criminalLiabilityPursuedAccordingToLaw⟩

theorem art28_criminal_liability_iff (f : CriminalLiabilityFacts) :
    art28CriminalLiability.expected f = .established ↔
      (f.constitutesCrime = .negated ∨
        f.criminalLiabilityPursuedAccordingToLaw = .established) := by
  unfold art28CriminalLiability
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art28_criminal_liability_negated_iff (f : CriminalLiabilityFacts) :
    art28CriminalLiability.expected f = .negated ↔
      (f.constitutesCrime = .established ∧
        f.criminalLiabilityPursuedAccordingToLaw = .negated) := by
  unfold art28CriminalLiability
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art28_criminal_liability_edges :
    art28CriminalLiability.expected ⟨.negated, .negated⟩ = .established ∧
    art28CriminalLiability.expected ⟨.established, .established⟩ = .established ∧
    art28CriminalLiability.expected ⟨.established, .negated⟩ = .negated ∧
    art28CriminalLiability.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art28CorrectionOrder.reading.source.provision.article.base,
        art28CorrectionOrder.reading.source.provision.paragraph),
     (art28CivilLiability.reading.source.provision.article.base,
        art28CivilLiability.reading.source.provision.paragraph),
     (art28CulturalRelicsPenalty.reading.source.provision.article.base,
        art28CulturalRelicsPenalty.reading.source.provision.paragraph),
     (art28PublicSecurityPenalty.reading.source.provision.article.base,
        art28PublicSecurityPenalty.reading.source.provision.paragraph),
     (art28CriminalLiability.reading.source.provision.article.base,
        art28CriminalLiability.reading.source.provision.paragraph)] =
      [(28, "1"), (28, "1"), (28, "1"), (28, "1"), (28, "1")] := rfl

end CnLaw.Semantics.Constitutional.HeroesMartyrs.MemorialFacilityViolationConsequences
