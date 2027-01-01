import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国红十字会法》第二十八条：政府有关部门及其工作人员滥用职权等的责任

现行《中华人民共和国红十字会法》（`cn_06_009`，2017-02-24 修订，2017-05-08 施行）第二十八条：

各级人民政府有关部门及其工作人员在实施监督管理中滥用职权、玩忽职守、徇私舞弊的，对直接负责的主管人员和其他直接责任人员依法给予处分；构成犯罪的，依法追究刑事责任。

本模块分句核验第28条：
- 处分责任：各级人民政府有关部门及其工作人员 ∧ （滥用职权 ∨ 玩忽职守 ∨ 徇私舞弊）∧ 对直接负责的主管人员和其他直接责任人员依法给予处分 → 处分责任要求成立。
- 刑事责任：各级人民政府有关部门及其工作人员 ∧ （滥用职权 ∨ 玩忽职守 ∨ 徇私舞弊）∧ 构成犯罪 ∧ 依法追究刑事责任 → 刑事责任要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Social.RedCrossSociety.SupervisionAbuseLiability

open CnLaw CnLaw.Organization

@[legal_model] structure SupervisionAbuseFacts where
  /-- 各级人民政府有关部门及其工作人员。 -/
  governmentDepartmentOrStaff : FactStatus
  /-- 滥用职权。 -/
  abusesAuthority : FactStatus
  /-- 玩忽职守。 -/
  derelictsDuty : FactStatus
  /-- 徇私舞弊。 -/
  engagesInFavoritism : FactStatus
  /-- 对直接负责的主管人员和其他直接责任人员依法给予处分。 -/
  disciplinarySanctionOnResponsiblePersons : FactStatus
  /-- 构成犯罪。 -/
  constitutesCrime : FactStatus
  /-- 依法追究刑事责任。 -/
  criminalLiabilityPursued : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art28DisciplinarySanction :
    LegalModel (SupervisionAbuseFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_009", "2017-02-24"⟩ 28 "1"
       "各级人民政府有关部门及其工作人员在实施监督管理中滥用职权、玩忽职守、徇私舞弊的，对直接负责的主管人员和其他直接责任人员依法给予处分；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "政府有关部门及其工作人员 ∧ （滥用职权 ∨ 玩忽职守 ∨ 徇私舞弊）∧ 对直接负责的主管人员和其他直接责任人员依法给予处分的，第28条处分责任要求成立；否则不成立。"
     scopeNote := "只核第28条处分责任：主体、滥用职权玩忽职守徇私舞弊及处分的认定由外部事实或有权解释核定。"
     externalFacts := ["是否为各级人民政府有关部门及其工作人员，是否滥用职权、玩忽职守或者徇私舞弊，是否对直接负责的主管人员和其他直接责任人员依法给予处分。"] },
   fun f =>
     f.governmentDepartmentOrStaff.and
       ((((f.abusesAuthority.or f.derelictsDuty).or f.engagesInFavoritism).and
         f.disciplinarySanctionOnResponsiblePersons))⟩

theorem art28_disciplinary_sanction_iff (f : SupervisionAbuseFacts) :
    art28DisciplinarySanction.expected f = .established ↔
      (f.governmentDepartmentOrStaff = .established ∧
        (f.abusesAuthority = .established ∨
          f.derelictsDuty = .established ∨
          f.engagesInFavoritism = .established) ∧
        f.disciplinarySanctionOnResponsiblePersons = .established) := by
  unfold art28DisciplinarySanction
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art28_disciplinary_sanction_negated_iff (f : SupervisionAbuseFacts) :
    art28DisciplinarySanction.expected f = .negated ↔
      (f.governmentDepartmentOrStaff = .negated ∨
        (f.abusesAuthority = .negated ∧
          f.derelictsDuty = .negated ∧
          f.engagesInFavoritism = .negated) ∨
        f.disciplinarySanctionOnResponsiblePersons = .negated) := by
  unfold art28DisciplinarySanction
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art28_disciplinary_sanction_edges :
    art28DisciplinarySanction.expected ⟨.established, .established, .negated, .negated, .established, .negated, .negated⟩ = .established ∧
    art28DisciplinarySanction.expected ⟨.established, .negated, .established, .negated, .established, .negated, .negated⟩ = .established ∧
    art28DisciplinarySanction.expected ⟨.established, .negated, .negated, .established, .established, .negated, .negated⟩ = .established ∧
    art28DisciplinarySanction.expected ⟨.established, .negated, .negated, .negated, .established, .negated, .negated⟩ = .negated ∧
    art28DisciplinarySanction.expected ⟨.negated, .established, .negated, .negated, .established, .negated, .negated⟩ = .negated ∧
    art28DisciplinarySanction.expected ⟨.established, .established, .negated, .negated, .negated, .negated, .negated⟩ = .negated ∧
    art28DisciplinarySanction.expected ⟨.established, .undetermined, .negated, .negated, .established, .negated, .negated⟩ = .undetermined := by
  decide

@[legal_model] def art28CriminalLiability :
    LegalModel (SupervisionAbuseFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_009", "2017-02-24"⟩ 28 "1"
       "各级人民政府有关部门及其工作人员在实施监督管理中滥用职权、玩忽职守、徇私舞弊的，对直接负责的主管人员和其他直接责任人员依法给予处分；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "政府有关部门及其工作人员 ∧ （滥用职权 ∨ 玩忽职守 ∨ 徇私舞弊）∧ 构成犯罪 ∧ 依法追究刑事责任的，第28条刑事责任要求成立；否则不成立。"
     scopeNote := "只核第28条刑事责任：主体、滥用职权玩忽职守徇私舞弊、构成犯罪与追究刑事责任的认定由外部事实或有权解释核定。"
     externalFacts := ["是否为各级人民政府有关部门及其工作人员，是否滥用职权、玩忽职守或者徇私舞弊，是否构成犯罪，是否依法追究刑事责任。"] },
   fun f =>
     f.governmentDepartmentOrStaff.and
       ((((f.abusesAuthority.or f.derelictsDuty).or f.engagesInFavoritism).and
         f.constitutesCrime).and f.criminalLiabilityPursued)⟩

theorem art28_criminal_liability_iff (f : SupervisionAbuseFacts) :
    art28CriminalLiability.expected f = .established ↔
      (f.governmentDepartmentOrStaff = .established ∧
        (f.abusesAuthority = .established ∨
          f.derelictsDuty = .established ∨
          f.engagesInFavoritism = .established) ∧
        f.constitutesCrime = .established ∧
        f.criminalLiabilityPursued = .established) := by
  unfold art28CriminalLiability
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art28_criminal_liability_negated_iff (f : SupervisionAbuseFacts) :
    art28CriminalLiability.expected f = .negated ↔
      (f.governmentDepartmentOrStaff = .negated ∨
        (f.abusesAuthority = .negated ∧
          f.derelictsDuty = .negated ∧
          f.engagesInFavoritism = .negated) ∨
        f.constitutesCrime = .negated ∨
        f.criminalLiabilityPursued = .negated) := by
  unfold art28CriminalLiability
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art28_criminal_liability_edges :
    art28CriminalLiability.expected ⟨.established, .established, .negated, .negated, .negated, .established, .established⟩ = .established ∧
    art28CriminalLiability.expected ⟨.established, .negated, .negated, .established, .negated, .established, .established⟩ = .established ∧
    art28CriminalLiability.expected ⟨.established, .negated, .negated, .negated, .negated, .established, .established⟩ = .negated ∧
    art28CriminalLiability.expected ⟨.negated, .established, .negated, .negated, .negated, .established, .established⟩ = .negated ∧
    art28CriminalLiability.expected ⟨.established, .established, .negated, .negated, .negated, .negated, .established⟩ = .negated ∧
    art28CriminalLiability.expected ⟨.established, .established, .negated, .negated, .negated, .established, .negated⟩ = .negated ∧
    art28CriminalLiability.expected ⟨.established, .undetermined, .negated, .negated, .negated, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art28DisciplinarySanction.reading.source.provision.article.base,
        art28DisciplinarySanction.reading.source.provision.paragraph),
     (art28CriminalLiability.reading.source.provision.article.base,
        art28CriminalLiability.reading.source.provision.paragraph)] =
      [(28, "1"), (28, "1")] := rfl

end CnLaw.Semantics.Social.RedCrossSociety.SupervisionAbuseLiability
