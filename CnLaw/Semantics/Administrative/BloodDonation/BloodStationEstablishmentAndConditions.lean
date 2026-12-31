import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国献血法》第八条：血站性质、设立审批与条件

现行《中华人民共和国献血法》（`cn_04_032`，1997-12-29 通过，1998-10-01 施行）第八条：

血站是采集、提供临床用血的机构，是不以营利为目的的公益性组织。设立血站向公民采集血液，必须经国务院卫生行政部门或者省、自治区、直辖市人民政府卫生行政部门批准。血站应当为献血者提供各种安全、卫生、便利的条件。血站的设立条件和管理办法由国务院卫生行政部门制定。

本模块分句核验第8条：
- 第一句：血站为采集、提供临床用血的机构 ∧ 不以营利为目的的公益性组织 → 第1句要求成立。
- 第二句：设立血站向公民采集血液 ∧ 经国务院卫生行政部门或者省级卫生行政部门批准 → 第2句要求成立。
- 第三句：为献血者提供各种安全、卫生、便利的条件 → 第3句要求成立。
- 第四句：血站的设立条件和管理办法由国务院卫生行政部门制定 → 第4句要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.BloodDonation.BloodStationEstablishmentAndConditions

open CnLaw CnLaw.Organization

@[legal_source] def articleText : LawSource.SourceText where
  provision := ⟨.registered "cn_04_032", "1997-12-29", 8, "1"⟩
  quotation := "血站是采集、提供临床用血的机构，是不以营利为目的的公益性组织。设立血站向公民采集血液，必须经国务院卫生行政部门或者省、自治区、直辖市人民政府卫生行政部门批准。血站应当为献血者提供各种安全、卫生、便利的条件。血站的设立条件和管理办法由国务院卫生行政部门制定。"

@[legal_model] structure BloodStationNatureFacts where
  /-- 血站是采集、提供临床用血的机构。 -/
  collectsAndProvidesClinicalBloodUse : FactStatus
  /-- 不以营利为目的的公益性组织。 -/
  nonprofitPublicWelfareOrganization : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art8BloodStationNature :
    LegalModel (BloodStationNatureFacts → FactStatus) :=
  ⟨{ source := articleText, methods := [.literal]
     conclusion := "血站是采集、提供临床用血的机构 ∧ 不以营利为目的的公益性组织的，第8条第一句要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第8条第一句两要件：血站职能与公益性非营利性质的认定由外部事实或有权解释核定。"
     externalFacts := ["血站是否为采集、提供临床用血的机构，是否不以营利为目的的公益性组织。"] },
   fun f =>
     f.collectsAndProvidesClinicalBloodUse.and f.nonprofitPublicWelfareOrganization⟩

theorem art8_blood_station_nature_iff (f : BloodStationNatureFacts) :
    art8BloodStationNature.expected f = .established ↔
      (f.collectsAndProvidesClinicalBloodUse = .established ∧
        f.nonprofitPublicWelfareOrganization = .established) := by
  unfold art8BloodStationNature
  simp only [FactStatus.and_eq_established_iff]

theorem art8_blood_station_nature_negated_iff (f : BloodStationNatureFacts) :
    art8BloodStationNature.expected f = .negated ↔
      (f.collectsAndProvidesClinicalBloodUse = .negated ∨
        f.nonprofitPublicWelfareOrganization = .negated) := by
  unfold art8BloodStationNature
  simp only [FactStatus.and_eq_negated_iff]

theorem art8_blood_station_nature_edges :
    art8BloodStationNature.expected ⟨.established, .established⟩ = .established ∧
    art8BloodStationNature.expected ⟨.negated, .established⟩ = .negated ∧
    art8BloodStationNature.expected ⟨.established, .negated⟩ = .negated ∧
    art8BloodStationNature.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure BloodStationApprovalFacts where
  /-- 设立血站向公民采集血液。 -/
  establishesBloodStationToCollectBlood : FactStatus
  /-- 经国务院卫生行政部门或者省、自治区、直辖市人民政府卫生行政部门批准。 -/
  approvedByStateCouncilOrProvincialHealthDepartment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art8BloodStationApproval :
    LegalModel (BloodStationApprovalFacts → FactStatus) :=
  ⟨{ source := articleText, methods := [.literal]
     conclusion := "设立血站向公民采集血液 ∧ 经国务院卫生行政部门或者省、自治区、直辖市人民政府卫生行政部门批准的，第8条第二句要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第8条第二句两要件：设立采集行为与批准机关的认定由外部事实或有权解释核定。"
     externalFacts := ["是否设立血站向公民采集血液，是否经国务院卫生行政部门或者省、自治区、直辖市人民政府卫生行政部门批准。"] },
   fun f =>
     f.establishesBloodStationToCollectBlood.and
       f.approvedByStateCouncilOrProvincialHealthDepartment⟩

theorem art8_blood_station_approval_iff (f : BloodStationApprovalFacts) :
    art8BloodStationApproval.expected f = .established ↔
      (f.establishesBloodStationToCollectBlood = .established ∧
        f.approvedByStateCouncilOrProvincialHealthDepartment = .established) := by
  unfold art8BloodStationApproval
  simp only [FactStatus.and_eq_established_iff]

theorem art8_blood_station_approval_negated_iff (f : BloodStationApprovalFacts) :
    art8BloodStationApproval.expected f = .negated ↔
      (f.establishesBloodStationToCollectBlood = .negated ∨
        f.approvedByStateCouncilOrProvincialHealthDepartment = .negated) := by
  unfold art8BloodStationApproval
  simp only [FactStatus.and_eq_negated_iff]

theorem art8_blood_station_approval_edges :
    art8BloodStationApproval.expected ⟨.established, .established⟩ = .established ∧
    art8BloodStationApproval.expected ⟨.negated, .established⟩ = .negated ∧
    art8BloodStationApproval.expected ⟨.established, .negated⟩ = .negated ∧
    art8BloodStationApproval.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure DonorConditionsFacts where
  /-- 血站为献血者提供各种安全、卫生、便利的条件。 -/
  providesSafeHygienicConvenientConditions : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art8DonorConditions :
    LegalModel (DonorConditionsFacts → FactStatus) :=
  ⟨{ source := articleText, methods := [.literal]
     conclusion := "血站为献血者提供各种安全、卫生、便利的条件的，第8条第三句要求成立；否则不成立。"
     scopeNote := "只核第8条第三句：安全、卫生、便利条件的认定由外部事实或有权解释核定。"
     externalFacts := ["血站是否为献血者提供各种安全、卫生、便利的条件。"] },
   fun f => f.providesSafeHygienicConvenientConditions⟩

theorem art8_donor_conditions_iff (f : DonorConditionsFacts) :
    art8DonorConditions.expected f = .established ↔
      f.providesSafeHygienicConvenientConditions = .established := by
  unfold art8DonorConditions
  rfl

theorem art8_donor_conditions_negated_iff (f : DonorConditionsFacts) :
    art8DonorConditions.expected f = .negated ↔
      f.providesSafeHygienicConvenientConditions = .negated := by
  unfold art8DonorConditions
  rfl

theorem art8_donor_conditions_edges :
    art8DonorConditions.expected ⟨.established⟩ = .established ∧
    art8DonorConditions.expected ⟨.negated⟩ = .negated ∧
    art8DonorConditions.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure StationMeasuresFacts where
  /-- 血站的设立条件和管理办法由国务院卫生行政部门制定。 -/
  stateCouncilHealthDepartmentFormulatesStationRules : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art8StationMeasures :
    LegalModel (StationMeasuresFacts → FactStatus) :=
  ⟨{ source := articleText, methods := [.literal]
     conclusion := "血站的设立条件和管理办法由国务院卫生行政部门制定的，第8条第四句要求成立；否则不成立。"
     scopeNote := "只核第8条第四句：设立条件和管理办法制定主体的认定由外部事实或有权解释核定。"
     externalFacts := ["血站的设立条件和管理办法是否由国务院卫生行政部门制定。"] },
   fun f => f.stateCouncilHealthDepartmentFormulatesStationRules⟩

theorem art8_station_measures_iff (f : StationMeasuresFacts) :
    art8StationMeasures.expected f = .established ↔
      f.stateCouncilHealthDepartmentFormulatesStationRules = .established := by
  unfold art8StationMeasures
  rfl

theorem art8_station_measures_negated_iff (f : StationMeasuresFacts) :
    art8StationMeasures.expected f = .negated ↔
      f.stateCouncilHealthDepartmentFormulatesStationRules = .negated := by
  unfold art8StationMeasures
  rfl

theorem art8_station_measures_edges :
    art8StationMeasures.expected ⟨.established⟩ = .established ∧
    art8StationMeasures.expected ⟨.negated⟩ = .negated ∧
    art8StationMeasures.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art8BloodStationNature.reading.source.provision.article.base,
        art8BloodStationNature.reading.source.provision.paragraph),
     (art8BloodStationApproval.reading.source.provision.article.base,
        art8BloodStationApproval.reading.source.provision.paragraph),
     (art8DonorConditions.reading.source.provision.article.base,
        art8DonorConditions.reading.source.provision.paragraph),
     (art8StationMeasures.reading.source.provision.article.base,
        art8StationMeasures.reading.source.provision.paragraph)] =
      [(8, "1"), (8, "1"), (8, "1"), (8, "1")] := rfl

end CnLaw.Semantics.Administrative.BloodDonation.BloodStationEstablishmentAndConditions
