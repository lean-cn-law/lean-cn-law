import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国献血法》第二十一条：血站提供不符合标准血液的法律责任

现行《中华人民共和国献血法》（`cn_04_032`，1997-12-29 通过，1998-10-01 施行）第二十一条：

血站违反本法的规定，向医疗机构提供不符合国家规定标准的血液的，由县级以上人民政府卫生行政部门责令改正；情节严重，造成经血液途径传播的疾病传播或者有传播严重危险的，限期整顿，对直接负责的主管人员和其他直接责任人员，依法给予行政处分；构成犯罪的，依法追究刑事责任。

责令改正、限期整顿和处分、刑事追责分别核对。情节严重且发生传播或者有传播严重危险，
只用于核验限期整顿和行政处分。刑事分句以同一违法提供行为构成犯罪为前提，另查实际追责。
-/

namespace CnLaw.Semantics.Administrative.BloodDonation.BloodStationLiability

open CnLaw CnLaw.Organization

@[legal_model] structure CorrectionOrderFacts where
  /-- 血站违反本法的规定。 -/
  bloodStationViolatesThisLaw : FactStatus
  /-- 向医疗机构提供不符合国家规定标准的血液。 -/
  providesNoncompliantBloodToMedicalInstitutions : FactStatus
  /-- 县级以上人民政府卫生行政部门责令改正。 -/
  countyOrAboveHealthDeptOrdersCorrection : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art21CorrectionOrder :
    LegalModel (CorrectionOrderFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_032", "1997-12-29"⟩ 21 "1"
       "血站违反本法的规定，向医疗机构提供不符合国家规定标准的血液的，由县级以上人民政府卫生行政部门责令改正；情节严重，造成经血液途径传播的疾病传播或者有传播严重危险的，限期整顿，对直接负责的主管人员和其他直接责任人员，依法给予行政处分；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "血站违反本法规定 ∧ 向医疗机构提供不符合国家规定标准的血液 ∧ 县级以上人民政府卫生行政部门责令改正的，责令改正已落实。"
     scopeNote := "只核第21条一般责任三要件：违法行为、不符合标准血液及责令改正的认定由外部事实或有权解释核定。"
     externalFacts := ["血站是否违反本法规定，是否向医疗机构提供不符合国家规定标准的血液，县级以上人民政府卫生行政部门是否责令改正。"] },
   fun f =>
     (f.bloodStationViolatesThisLaw.and
        f.providesNoncompliantBloodToMedicalInstitutions).and
        f.countyOrAboveHealthDeptOrdersCorrection⟩

theorem art21_correction_order_iff (f : CorrectionOrderFacts) :
    art21CorrectionOrder.expected f = .established ↔
      (f.bloodStationViolatesThisLaw = .established ∧
        f.providesNoncompliantBloodToMedicalInstitutions = .established ∧
        f.countyOrAboveHealthDeptOrdersCorrection = .established) := by
  unfold art21CorrectionOrder
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art21_correction_order_negated_iff (f : CorrectionOrderFacts) :
    art21CorrectionOrder.expected f = .negated ↔
      (f.bloodStationViolatesThisLaw = .negated ∨
        f.providesNoncompliantBloodToMedicalInstitutions = .negated ∨
        f.countyOrAboveHealthDeptOrdersCorrection = .negated) := by
  unfold art21CorrectionOrder
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art21_correction_order_edges :
    art21CorrectionOrder.expected ⟨.established, .established, .established⟩ = .established ∧
    art21CorrectionOrder.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art21CorrectionOrder.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art21CorrectionOrder.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art21CorrectionOrder.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure SeriousConsequencesFacts where
  /-- 血站违反本法的规定。 -/
  bloodStationViolatesThisLaw : FactStatus
  /-- 向医疗机构提供不符合国家规定标准的血液。 -/
  providesNoncompliantBloodToMedicalInstitutions : FactStatus
  /-- 情节严重，造成经血液途径传播的疾病传播或者有传播严重危险。 -/
  seriousTransmissionOrRisk : FactStatus
  /-- 限期整顿。 -/
  orderedRectificationWithinPeriod : FactStatus
  /-- 对直接负责的主管人员和其他直接责任人员依法给予行政处分。 -/
  disciplinarySanctionOnResponsiblePersons : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art21SeriousConsequences :
    LegalModel (SeriousConsequencesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_032", "1997-12-29"⟩ 21 "1"
       "血站违反本法的规定，向医疗机构提供不符合国家规定标准的血液的，由县级以上人民政府卫生行政部门责令改正；情节严重，造成经血液途径传播的疾病传播或者有传播严重危险的，限期整顿，对直接负责的主管人员和其他直接责任人员，依法给予行政处分；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "血站违法提供不符合标准血液 ∧ 情节严重且（造成经血液途径传播的疾病传播或者有传播严重危险） ∧ 限期整顿 ∧ 对直接负责的主管人员和其他直接责任人员依法给予行政处分的，限期整顿及行政处分均已落实。"
     scopeNote := "只核第21条情节严重责任五要件：违法提供、情节严重、传播或严重危险、限期整顿及行政处分的认定由外部事实或有权解释核定。"
     externalFacts := ["血站是否违法提供不符合标准血液，是否情节严重造成经血液途径传播疾病传播或者有传播严重危险，是否限期整顿，是否对直接负责的主管人员和其他直接责任人员依法给予行政处分。"] },
   fun f =>
     (((f.bloodStationViolatesThisLaw.and
        f.providesNoncompliantBloodToMedicalInstitutions).and
        f.seriousTransmissionOrRisk).and
        f.orderedRectificationWithinPeriod).and
        f.disciplinarySanctionOnResponsiblePersons⟩

theorem art21_serious_consequences_iff (f : SeriousConsequencesFacts) :
    art21SeriousConsequences.expected f = .established ↔
      (f.bloodStationViolatesThisLaw = .established ∧
        f.providesNoncompliantBloodToMedicalInstitutions = .established ∧
        f.seriousTransmissionOrRisk = .established ∧
        f.orderedRectificationWithinPeriod = .established ∧
        f.disciplinarySanctionOnResponsiblePersons = .established) := by
  unfold art21SeriousConsequences
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art21_serious_consequences_negated_iff (f : SeriousConsequencesFacts) :
    art21SeriousConsequences.expected f = .negated ↔
      (f.bloodStationViolatesThisLaw = .negated ∨
        f.providesNoncompliantBloodToMedicalInstitutions = .negated ∨
        f.seriousTransmissionOrRisk = .negated ∨
        f.orderedRectificationWithinPeriod = .negated ∨
        f.disciplinarySanctionOnResponsiblePersons = .negated) := by
  unfold art21SeriousConsequences
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art21_serious_consequences_edges :
    art21SeriousConsequences.expected ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art21SeriousConsequences.expected ⟨.negated, .established, .established, .established, .established⟩ = .negated ∧
    art21SeriousConsequences.expected ⟨.established, .established, .negated, .established, .established⟩ = .negated ∧
    art21SeriousConsequences.expected ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art21SeriousConsequences.expected ⟨.established, .established, .established, .established, .negated⟩ = .negated ∧
    art21SeriousConsequences.expected ⟨.undetermined, .established, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure CriminalLiabilityFacts where
  /-- 血站违反本法规定。 -/
  bloodStationViolatesThisLaw : FactStatus
  /-- 向医疗机构提供不符合国家规定标准的血液。 -/
  providesNoncompliantBloodToMedicalInstitutions : FactStatus
  /-- 该违法提供行为经核定构成犯罪。 -/
  constitutesCrime : FactStatus
  /-- 已依法追究该行为的刑事责任。 -/
  criminalLiabilityPursued : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art21CriminalDuty :
    LegalModel (CriminalLiabilityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_032", "1997-12-29"⟩ 21 "1"
       "血站违反本法的规定，向医疗机构提供不符合国家规定标准的血液的，由县级以上人民政府卫生行政部门责令改正；情节严重，造成经血液途径传播的疾病传播或者有传播严重危险的，限期整顿，对直接负责的主管人员和其他直接责任人员，依法给予行政处分；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "血站违反本法，向医疗机构提供不符合国家规定标准的血液，构成犯罪的，应依法追究刑事责任。"
     scopeNote := "构成犯罪须就该行为另行核定。本项不认定具体罪名，不附加整顿和行政处分的条件。"
     externalFacts := ["血站违法、向医疗机构提供不合格血液及该行为是否构成犯罪。"] },
   fun f => f.bloodStationViolatesThisLaw.and (f.providesNoncompliantBloodToMedicalInstitutions.and f.constitutesCrime)⟩

theorem art21_criminal_duty_iff (f : CriminalLiabilityFacts) :
    art21CriminalDuty.expected f = .established ↔
      f.bloodStationViolatesThisLaw = .established ∧
      (f.providesNoncompliantBloodToMedicalInstitutions = .established ∧ f.constitutesCrime = .established) := by
  unfold art21CriminalDuty
  simp only [FactStatus.and_eq_established_iff]

theorem art21_criminal_duty_negated_iff (f : CriminalLiabilityFacts) :
    art21CriminalDuty.expected f = .negated ↔
      f.bloodStationViolatesThisLaw = .negated ∨
      (f.providesNoncompliantBloodToMedicalInstitutions = .negated ∨ f.constitutesCrime = .negated) := by
  unfold art21CriminalDuty
  simp only [FactStatus.and_eq_negated_iff]

theorem art21_criminal_duty_edges :
    art21CriminalDuty.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art21CriminalDuty.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art21CriminalDuty.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art21CriminalDuty.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art21CriminalDuty.expected ⟨.established, .established, .established, .negated⟩ = .established ∧
    art21CriminalDuty.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined ∧
    art21CriminalDuty.expected ⟨.established, .undetermined, .established, .established⟩ = .undetermined ∧
    art21CriminalDuty.expected ⟨.established, .established, .undetermined, .established⟩ = .undetermined ∧
    art21CriminalDuty.expected ⟨.established, .established, .established, .undetermined⟩ = .established ∧
    art21CriminalDuty.expected ⟨.established, .established, .negated, .negated⟩ = .negated ∧
    art21CriminalDuty.expected ⟨.established, .established, .negated, .undetermined⟩ = .negated := by decide

@[legal_model] def art21CriminalLiability :
    LegalModel (CriminalLiabilityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_032", "1997-12-29"⟩ 21 "1"
       "血站违反本法的规定，向医疗机构提供不符合国家规定标准的血液的，由县级以上人民政府卫生行政部门责令改正；情节严重，造成经血液途径传播的疾病传播或者有传播严重危险的，限期整顿，对直接负责的主管人员和其他直接责任人员，依法给予行政处分；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "刑事追责条件成立，且已依法追究刑事责任。"
     scopeNote := "履行结果应与追责条件对照。没有追责不能据此否定犯罪成立。"
     externalFacts := ["违法提供行为、该行为是否构成犯罪及是否已依法追责。"] },
   fun f => (art21CriminalDuty.expected f).and f.criminalLiabilityPursued⟩

theorem art21_criminal_liability_iff (f : CriminalLiabilityFacts) :
    art21CriminalLiability.expected f = .established ↔
      art21CriminalDuty.expected f = .established ∧
      f.criminalLiabilityPursued = .established := by
  unfold art21CriminalLiability
  simp only [FactStatus.and_eq_established_iff]

theorem art21_criminal_liability_negated_iff (f : CriminalLiabilityFacts) :
    art21CriminalLiability.expected f = .negated ↔
      art21CriminalDuty.expected f = .negated ∨
      f.criminalLiabilityPursued = .negated := by
  unfold art21CriminalLiability
  simp only [FactStatus.and_eq_negated_iff]

theorem art21_criminal_liability_edges :
    art21CriminalLiability.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art21CriminalLiability.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art21CriminalLiability.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art21CriminalLiability.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art21CriminalLiability.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art21CriminalLiability.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined ∧
    art21CriminalLiability.expected ⟨.established, .undetermined, .established, .established⟩ = .undetermined ∧
    art21CriminalLiability.expected ⟨.established, .established, .undetermined, .established⟩ = .undetermined ∧
    art21CriminalLiability.expected ⟨.established, .established, .established, .undetermined⟩ = .undetermined ∧
    art21CriminalLiability.expected ⟨.established, .established, .negated, .negated⟩ = .negated ∧
    art21CriminalLiability.expected ⟨.established, .established, .negated, .undetermined⟩ = .negated := by decide

/-- 同一供血行为，假定犯罪和追责均已确认。对照整顿、处分的特别条件的三种状态。 -/
theorem art21_branch_separation (risk : FactStatus) :
    art21SeriousConsequences.expected
      ⟨.established, .established, risk, .established, .established⟩ = risk ∧
    art21CriminalDuty.expected
      ⟨.established, .established, .established, .established⟩ = .established ∧
    art21CriminalLiability.expected
      ⟨.established, .established, .established, .established⟩ = .established := by
  cases risk <;> decide

example :
    [art21CorrectionOrder.reading.source,
     art21SeriousConsequences.reading.source,
     art21CriminalDuty.reading.source,
     art21CriminalLiability.reading.source].map
      (fun r => (r.provision.article.base, r.provision.paragraph)) =
    [(21, "1"), (21, "1"), (21, "1"), (21, "1")] := rfl

end CnLaw.Semantics.Administrative.BloodDonation.BloodStationLiability
