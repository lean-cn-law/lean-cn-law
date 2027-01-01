import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国红十字会法》第二十八条：政府有关部门及其工作人员滥用职权等的责任

现行《中华人民共和国红十字会法》（`cn_06_009`，2017-02-24 修订，2017-05-08 施行）第二十八条：

各级人民政府有关部门及其工作人员在实施监督管理中滥用职权、玩忽职守、徇私舞弊的，对直接负责的主管人员和其他直接责任人员依法给予处分；构成犯罪的，依法追究刑事责任。

同一行为必须发生在本法所指的监督管理中。核对主体、场景和三项行为之一，
分别判断处分和刑事追责的适用与履行。犯罪成立另行核定，处分不作为刑事追责的前提。
-/

namespace CnLaw.Semantics.Social.RedCrossSociety.SupervisionAbuseLiability

open CnLaw CnLaw.Organization

@[legal_model] structure SupervisionAbuseFacts where
  /-- 各级人民政府有关部门及其工作人员。 -/
  governmentDepartmentOrStaff : FactStatus
  /-- 所查的这一行为发生在实施本法有关监督管理的过程中。 -/
  inRelevantSupervisionAndManagement : FactStatus
  /-- 滥用职权。 -/
  abusesAuthority : FactStatus
  /-- 玩忽职守。 -/
  derelictsDuty : FactStatus
  /-- 徇私舞弊。 -/
  engagesInFavoritism : FactStatus
  /-- 对直接负责的主管人员和其他直接责任人员依法给予处分。 -/
  disciplinarySanctionOnResponsiblePersons : FactStatus
  /-- 该监督管理行为经核定构成犯罪。 -/
  constitutesCrime : FactStatus
  /-- 依法追究刑事责任。 -/
  criminalLiabilityPursued : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art28DisciplinaryDuty :
    LegalModel (SupervisionAbuseFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_009", "2017-02-24"⟩ 28 "1"
       "各级人民政府有关部门及其工作人员在实施监督管理中滥用职权、玩忽职守、徇私舞弊的，对直接负责的主管人员和其他直接责任人员依法给予处分；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "各级人民政府有关部门及其工作人员在实施监督管理中有三项行为之一的，应对直接负责的主管人员和其他直接责任人员依法给予处分。"
     scopeNote := "仅核对红十字会法所指监督管理中的行为。范围、行为与责任人员的认定由外部核实。"
     externalFacts := ["有关部门或工作人员身份、同一行为是否发生在实施有关监督管理中、滥用职权、玩忽职守或徇私舞弊。"] },
   fun f => f.governmentDepartmentOrStaff.and (f.inRelevantSupervisionAndManagement.and (f.abusesAuthority.or (f.derelictsDuty.or f.engagesInFavoritism)))⟩

theorem art28_disciplinary_duty_iff (f : SupervisionAbuseFacts) :
    art28DisciplinaryDuty.expected f = .established ↔
      f.governmentDepartmentOrStaff = .established ∧
      (f.inRelevantSupervisionAndManagement = .established ∧ (f.abusesAuthority = .established ∨ (f.derelictsDuty = .established ∨ f.engagesInFavoritism = .established))) := by
  unfold art28DisciplinaryDuty
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art28_disciplinary_duty_negated_iff (f : SupervisionAbuseFacts) :
    art28DisciplinaryDuty.expected f = .negated ↔
      f.governmentDepartmentOrStaff = .negated ∨
      (f.inRelevantSupervisionAndManagement = .negated ∨ (f.abusesAuthority = .negated ∧ (f.derelictsDuty = .negated ∧ f.engagesInFavoritism = .negated))) := by
  unfold art28DisciplinaryDuty
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art28_disciplinary_duty_edges :
    art28DisciplinaryDuty.expected ⟨.established, .established, .established, .established, .established, .established, .established, .established⟩ = .established ∧
    art28DisciplinaryDuty.expected ⟨.established, .established, .established, .negated, .negated, .established, .established, .established⟩ = .established ∧
    art28DisciplinaryDuty.expected ⟨.established, .established, .negated, .established, .negated, .established, .established, .established⟩ = .established ∧
    art28DisciplinaryDuty.expected ⟨.established, .established, .negated, .negated, .established, .established, .established, .established⟩ = .established ∧
    art28DisciplinaryDuty.expected ⟨.established, .established, .negated, .negated, .negated, .established, .established, .established⟩ = .negated ∧
    art28DisciplinaryDuty.expected ⟨.established, .established, .negated, .undetermined, .negated, .established, .established, .established⟩ = .undetermined ∧
    art28DisciplinaryDuty.expected ⟨.established, .established, .undetermined, .established, .undetermined, .established, .established, .established⟩ = .established ∧
    art28DisciplinaryDuty.expected ⟨.negated, .established, .established, .established, .established, .established, .established, .established⟩ = .negated ∧
    art28DisciplinaryDuty.expected ⟨.undetermined, .established, .established, .established, .established, .established, .established, .established⟩ = .undetermined ∧
    art28DisciplinaryDuty.expected ⟨.established, .negated, .established, .established, .established, .established, .established, .established⟩ = .negated ∧
    art28DisciplinaryDuty.expected ⟨.established, .undetermined, .established, .established, .established, .established, .established, .established⟩ = .undetermined ∧
    art28DisciplinaryDuty.expected ⟨.established, .established, .established, .established, .established, .undetermined, .established, .established⟩ = .established ∧
    art28DisciplinaryDuty.expected ⟨.established, .established, .established, .established, .established, .negated, .established, .established⟩ = .established ∧
    art28DisciplinaryDuty.expected ⟨.established, .established, .established, .established, .established, .established, .negated, .established⟩ = .established ∧
    art28DisciplinaryDuty.expected ⟨.established, .established, .established, .established, .established, .established, .undetermined, .established⟩ = .established ∧
    art28DisciplinaryDuty.expected ⟨.established, .established, .established, .established, .established, .established, .established, .negated⟩ = .established ∧
    art28DisciplinaryDuty.expected ⟨.established, .established, .established, .established, .established, .established, .established, .undetermined⟩ = .established ∧
    art28DisciplinaryDuty.expected ⟨.established, .negated, .established, .negated, .negated, .established, .established, .established⟩ = .negated ∧
    art28DisciplinaryDuty.expected ⟨.established, .undetermined, .established, .negated, .negated, .established, .established, .established⟩ = .undetermined ∧
    art28DisciplinaryDuty.expected ⟨.established, .established, .established, .negated, .negated, .negated, .established, .negated⟩ = .established := by decide

@[legal_model] def art28DisciplinarySanction :
    LegalModel (SupervisionAbuseFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_009", "2017-02-24"⟩ 28 "1"
       "各级人民政府有关部门及其工作人员在实施监督管理中滥用职权、玩忽职守、徇私舞弊的，对直接负责的主管人员和其他直接责任人员依法给予处分；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "监督管理中的违法行为符合本条，且对直接负责的主管人员和其他直接责任人员已依法给予处分。"
     scopeNote := "处分条件与是否已经处分分别核验。刑事追责不是处分条件。"
     externalFacts := ["有关部门或工作人员身份、同一行为是否发生在实施有关监督管理中、滥用职权、玩忽职守或徇私舞弊、是否已依法处分相应责任人员。"] },
   fun f => (art28DisciplinaryDuty.expected f).and f.disciplinarySanctionOnResponsiblePersons⟩

theorem art28_disciplinary_sanction_iff (f : SupervisionAbuseFacts) :
    art28DisciplinarySanction.expected f = .established ↔
      art28DisciplinaryDuty.expected f = .established ∧
      f.disciplinarySanctionOnResponsiblePersons = .established := by
  unfold art28DisciplinarySanction
  simp only [FactStatus.and_eq_established_iff]

theorem art28_disciplinary_sanction_negated_iff (f : SupervisionAbuseFacts) :
    art28DisciplinarySanction.expected f = .negated ↔
      art28DisciplinaryDuty.expected f = .negated ∨
      f.disciplinarySanctionOnResponsiblePersons = .negated := by
  unfold art28DisciplinarySanction
  simp only [FactStatus.and_eq_negated_iff]

theorem art28_disciplinary_sanction_edges :
    art28DisciplinarySanction.expected ⟨.established, .established, .established, .established, .established, .established, .established, .established⟩ = .established ∧
    art28DisciplinarySanction.expected ⟨.established, .established, .established, .negated, .negated, .established, .established, .established⟩ = .established ∧
    art28DisciplinarySanction.expected ⟨.established, .established, .negated, .established, .negated, .established, .established, .established⟩ = .established ∧
    art28DisciplinarySanction.expected ⟨.established, .established, .negated, .negated, .established, .established, .established, .established⟩ = .established ∧
    art28DisciplinarySanction.expected ⟨.established, .established, .negated, .negated, .negated, .established, .established, .established⟩ = .negated ∧
    art28DisciplinarySanction.expected ⟨.established, .established, .negated, .undetermined, .negated, .established, .established, .established⟩ = .undetermined ∧
    art28DisciplinarySanction.expected ⟨.established, .established, .undetermined, .established, .undetermined, .established, .established, .established⟩ = .established ∧
    art28DisciplinarySanction.expected ⟨.negated, .established, .established, .established, .established, .established, .established, .established⟩ = .negated ∧
    art28DisciplinarySanction.expected ⟨.undetermined, .established, .established, .established, .established, .established, .established, .established⟩ = .undetermined ∧
    art28DisciplinarySanction.expected ⟨.established, .negated, .established, .established, .established, .established, .established, .established⟩ = .negated ∧
    art28DisciplinarySanction.expected ⟨.established, .undetermined, .established, .established, .established, .established, .established, .established⟩ = .undetermined ∧
    art28DisciplinarySanction.expected ⟨.established, .established, .established, .established, .established, .undetermined, .established, .established⟩ = .undetermined ∧
    art28DisciplinarySanction.expected ⟨.established, .established, .established, .established, .established, .negated, .established, .established⟩ = .negated ∧
    art28DisciplinarySanction.expected ⟨.established, .established, .established, .established, .established, .established, .negated, .established⟩ = .established ∧
    art28DisciplinarySanction.expected ⟨.established, .established, .established, .established, .established, .established, .undetermined, .established⟩ = .established ∧
    art28DisciplinarySanction.expected ⟨.established, .established, .established, .established, .established, .established, .established, .negated⟩ = .established ∧
    art28DisciplinarySanction.expected ⟨.established, .established, .established, .established, .established, .established, .established, .undetermined⟩ = .established ∧
    art28DisciplinarySanction.expected ⟨.established, .negated, .established, .negated, .negated, .established, .established, .established⟩ = .negated ∧
    art28DisciplinarySanction.expected ⟨.established, .undetermined, .established, .negated, .negated, .established, .established, .established⟩ = .undetermined ∧
    art28DisciplinarySanction.expected ⟨.established, .established, .established, .negated, .negated, .negated, .established, .negated⟩ = .negated := by decide

@[legal_model] def art28CriminalDuty :
    LegalModel (SupervisionAbuseFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_009", "2017-02-24"⟩ 28 "1"
       "各级人民政府有关部门及其工作人员在实施监督管理中滥用职权、玩忽职守、徇私舞弊的，对直接负责的主管人员和其他直接责任人员依法给予处分；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "有关部门或工作人员在实施监督管理中有三项行为之一，该行为构成犯罪的，应依法追究刑事责任。"
     scopeNote := "与处分共用主体、监督管理场景和行为事实。犯罪成立另行核定，不以已经处分为前提。"
     externalFacts := ["有关部门或工作人员身份、同一行为是否发生在实施有关监督管理中、滥用职权、玩忽职守或徇私舞弊、该行为是否构成犯罪。"] },
   fun f => (art28DisciplinaryDuty.expected f).and f.constitutesCrime⟩

theorem art28_criminal_duty_iff (f : SupervisionAbuseFacts) :
    art28CriminalDuty.expected f = .established ↔
      art28DisciplinaryDuty.expected f = .established ∧
      f.constitutesCrime = .established := by
  unfold art28CriminalDuty
  simp only [FactStatus.and_eq_established_iff]

theorem art28_criminal_duty_negated_iff (f : SupervisionAbuseFacts) :
    art28CriminalDuty.expected f = .negated ↔
      art28DisciplinaryDuty.expected f = .negated ∨
      f.constitutesCrime = .negated := by
  unfold art28CriminalDuty
  simp only [FactStatus.and_eq_negated_iff]

theorem art28_criminal_duty_edges :
    art28CriminalDuty.expected ⟨.established, .established, .established, .established, .established, .established, .established, .established⟩ = .established ∧
    art28CriminalDuty.expected ⟨.established, .established, .established, .negated, .negated, .established, .established, .established⟩ = .established ∧
    art28CriminalDuty.expected ⟨.established, .established, .negated, .established, .negated, .established, .established, .established⟩ = .established ∧
    art28CriminalDuty.expected ⟨.established, .established, .negated, .negated, .established, .established, .established, .established⟩ = .established ∧
    art28CriminalDuty.expected ⟨.established, .established, .negated, .negated, .negated, .established, .established, .established⟩ = .negated ∧
    art28CriminalDuty.expected ⟨.established, .established, .negated, .undetermined, .negated, .established, .established, .established⟩ = .undetermined ∧
    art28CriminalDuty.expected ⟨.established, .established, .undetermined, .established, .undetermined, .established, .established, .established⟩ = .established ∧
    art28CriminalDuty.expected ⟨.negated, .established, .established, .established, .established, .established, .established, .established⟩ = .negated ∧
    art28CriminalDuty.expected ⟨.undetermined, .established, .established, .established, .established, .established, .established, .established⟩ = .undetermined ∧
    art28CriminalDuty.expected ⟨.established, .negated, .established, .established, .established, .established, .established, .established⟩ = .negated ∧
    art28CriminalDuty.expected ⟨.established, .undetermined, .established, .established, .established, .established, .established, .established⟩ = .undetermined ∧
    art28CriminalDuty.expected ⟨.established, .established, .established, .established, .established, .undetermined, .established, .established⟩ = .established ∧
    art28CriminalDuty.expected ⟨.established, .established, .established, .established, .established, .negated, .established, .established⟩ = .established ∧
    art28CriminalDuty.expected ⟨.established, .established, .established, .established, .established, .established, .negated, .established⟩ = .negated ∧
    art28CriminalDuty.expected ⟨.established, .established, .established, .established, .established, .established, .undetermined, .established⟩ = .undetermined ∧
    art28CriminalDuty.expected ⟨.established, .established, .established, .established, .established, .established, .established, .negated⟩ = .established ∧
    art28CriminalDuty.expected ⟨.established, .established, .established, .established, .established, .established, .established, .undetermined⟩ = .established ∧
    art28CriminalDuty.expected ⟨.established, .negated, .established, .negated, .negated, .established, .established, .established⟩ = .negated ∧
    art28CriminalDuty.expected ⟨.established, .undetermined, .established, .negated, .negated, .established, .established, .established⟩ = .undetermined ∧
    art28CriminalDuty.expected ⟨.established, .established, .established, .negated, .negated, .negated, .established, .negated⟩ = .established := by decide

@[legal_model] def art28CriminalLiability :
    LegalModel (SupervisionAbuseFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_009", "2017-02-24"⟩ 28 "1"
       "各级人民政府有关部门及其工作人员在实施监督管理中滥用职权、玩忽职守、徇私舞弊的，对直接负责的主管人员和其他直接责任人员依法给予处分；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "监督管理中的违法行为构成犯罪，且已依法追究刑事责任。"
     scopeNote := "只核对本条追责是否落实，不据此认定具体罪名、量刑或其他法律下的责任。"
     externalFacts := ["有关部门或工作人员身份、同一行为是否发生在实施有关监督管理中、滥用职权、玩忽职守或徇私舞弊、该行为是否构成犯罪及是否依法追究。"] },
   fun f => (art28CriminalDuty.expected f).and f.criminalLiabilityPursued⟩

theorem art28_criminal_liability_iff (f : SupervisionAbuseFacts) :
    art28CriminalLiability.expected f = .established ↔
      art28CriminalDuty.expected f = .established ∧
      f.criminalLiabilityPursued = .established := by
  unfold art28CriminalLiability
  simp only [FactStatus.and_eq_established_iff]

theorem art28_criminal_liability_negated_iff (f : SupervisionAbuseFacts) :
    art28CriminalLiability.expected f = .negated ↔
      art28CriminalDuty.expected f = .negated ∨
      f.criminalLiabilityPursued = .negated := by
  unfold art28CriminalLiability
  simp only [FactStatus.and_eq_negated_iff]

theorem art28_criminal_liability_edges :
    art28CriminalLiability.expected ⟨.established, .established, .established, .established, .established, .established, .established, .established⟩ = .established ∧
    art28CriminalLiability.expected ⟨.established, .established, .established, .negated, .negated, .established, .established, .established⟩ = .established ∧
    art28CriminalLiability.expected ⟨.established, .established, .negated, .established, .negated, .established, .established, .established⟩ = .established ∧
    art28CriminalLiability.expected ⟨.established, .established, .negated, .negated, .established, .established, .established, .established⟩ = .established ∧
    art28CriminalLiability.expected ⟨.established, .established, .negated, .negated, .negated, .established, .established, .established⟩ = .negated ∧
    art28CriminalLiability.expected ⟨.established, .established, .negated, .undetermined, .negated, .established, .established, .established⟩ = .undetermined ∧
    art28CriminalLiability.expected ⟨.established, .established, .undetermined, .established, .undetermined, .established, .established, .established⟩ = .established ∧
    art28CriminalLiability.expected ⟨.negated, .established, .established, .established, .established, .established, .established, .established⟩ = .negated ∧
    art28CriminalLiability.expected ⟨.undetermined, .established, .established, .established, .established, .established, .established, .established⟩ = .undetermined ∧
    art28CriminalLiability.expected ⟨.established, .negated, .established, .established, .established, .established, .established, .established⟩ = .negated ∧
    art28CriminalLiability.expected ⟨.established, .undetermined, .established, .established, .established, .established, .established, .established⟩ = .undetermined ∧
    art28CriminalLiability.expected ⟨.established, .established, .established, .established, .established, .undetermined, .established, .established⟩ = .established ∧
    art28CriminalLiability.expected ⟨.established, .established, .established, .established, .established, .negated, .established, .established⟩ = .established ∧
    art28CriminalLiability.expected ⟨.established, .established, .established, .established, .established, .established, .negated, .established⟩ = .negated ∧
    art28CriminalLiability.expected ⟨.established, .established, .established, .established, .established, .established, .undetermined, .established⟩ = .undetermined ∧
    art28CriminalLiability.expected ⟨.established, .established, .established, .established, .established, .established, .established, .negated⟩ = .negated ∧
    art28CriminalLiability.expected ⟨.established, .established, .established, .established, .established, .established, .established, .undetermined⟩ = .undetermined ∧
    art28CriminalLiability.expected ⟨.established, .negated, .established, .negated, .negated, .established, .established, .established⟩ = .negated ∧
    art28CriminalLiability.expected ⟨.established, .undetermined, .established, .negated, .negated, .established, .established, .established⟩ = .undetermined ∧
    art28CriminalLiability.expected ⟨.established, .established, .established, .negated, .negated, .negated, .established, .negated⟩ = .negated := by decide

theorem art28_outside_supervision (f : SupervisionAbuseFacts)
    (h : f.inRelevantSupervisionAndManagement = .negated) :
    art28DisciplinaryDuty.expected f = .negated ∧
    art28DisciplinarySanction.expected f = .negated ∧
    art28CriminalDuty.expected f = .negated ∧
    art28CriminalLiability.expected f = .negated := by
  have d := (art28_disciplinary_duty_negated_iff f).mpr (Or.inr (Or.inl h))
  have c := (art28_criminal_duty_negated_iff f).mpr (Or.inl d)
  exact ⟨d, (art28_disciplinary_sanction_negated_iff f).mpr (Or.inl d), c,
    (art28_criminal_liability_negated_iff f).mpr (Or.inl c)⟩

example :
    [art28DisciplinaryDuty.reading.source,
     art28DisciplinarySanction.reading.source,
     art28CriminalDuty.reading.source,
     art28CriminalLiability.reading.source].map
      (fun r => (r.provision.article.base, r.provision.paragraph)) =
    [(28, "1"), (28, "1"), (28, "1"), (28, "1")] := rfl

end CnLaw.Semantics.Social.RedCrossSociety.SupervisionAbuseLiability
