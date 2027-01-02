import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国乡村振兴促进法》第七十三条：不履行职责与违法行为的法律责任

现行《中华人民共和国乡村振兴促进法》（`cn_05_060`，2021-04-29 通过，2021-06-01 施行）第七十三条分两款：

第一款：各级人民政府及其有关部门在乡村振兴促进工作中不履行或者不正确履行职责的，依照法律法规和国家有关规定追究责任，对直接负责的主管人员和其他直接责任人员依法给予处分。

第二款：违反有关农产品质量安全、生态环境保护、土地管理等法律法规的，由有关主管部门依法予以处罚；构成犯罪的，依法追究刑事责任。

本模块按款分别建模条件性法律责任：
- 第1款：不履行或不正确履行职责（条件）成立时，须依规追究责任并对直接责任人员处分。
- 第2款：违反相关法律法规（条件）成立时，须由主管部门依法处罚；构成犯罪（叠加条件）成立时，须依法追究刑事责任。

本模块采用强克莱尼条件规范模型（`condition.not.or consequence`）。条件不成立视为未触发；条件成立而后果不成立为否定；未定仅在影响结果时传播。本模块不认定立法缺陷；违法行为、履职情况、责任追究、处罚与犯罪构成的认定由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.RuralRevitalization.Liability

open CnLaw CnLaw.Organization

@[legal_model] structure Paragraph1Facts where
  /-- 不履行或者不正确履行职责。 -/
  failsToPerformOrImproperlyPerformsDuties : FactStatus
  /-- 依照法律法规和国家有关规定追究责任。 -/
  accountabilityPursuedAccordingToLawsRegulationsAndRelevantStateProvisions : FactStatus
  /-- 对直接负责的主管人员和其他直接责任人员依法给予处分。 -/
  sanctionsImposedOnDirectResponsibleSupervisorsAndOtherDirectlyResponsiblePersonsAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art73Paragraph1 :
    LegalModel (Paragraph1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_060", "2021-04-29"⟩ 73 "1"
       "各级人民政府及其有关部门在乡村振兴促进工作中不履行或者不正确履行职责的，依照法律法规和国家有关规定追究责任，对直接负责的主管人员和其他直接责任人员依法给予处分。"
     methods := [.literal]
     conclusion := "不履行或者不正确履行职责的，应当依规追究责任 ∧ 依法给予处分；两项后果任一不满足的，第1款要求不成立。"
     scopeNote := "只核第73条第1款条件性责任：不履行或不正确履行职责、依法依规追究责任、处分直接责任人员的认定由外部事实或有权解释核定；责任条件不成立时视为未触发。"
     externalFacts := ["是否不履行或者不正确履行职责", "是否依照法律法规和国家有关规定追究责任", "是否对直接负责的主管人员和其他直接责任人员依法给予处分"] },
   fun f =>
     (f.failsToPerformOrImproperlyPerformsDuties.not.or
        f.accountabilityPursuedAccordingToLawsRegulationsAndRelevantStateProvisions).and
        (f.failsToPerformOrImproperlyPerformsDuties.not.or
          f.sanctionsImposedOnDirectResponsibleSupervisorsAndOtherDirectlyResponsiblePersonsAccordingToLaw)⟩

theorem art73_paragraph1_iff (f : Paragraph1Facts) :
    art73Paragraph1.expected f = .established ↔
      ((f.failsToPerformOrImproperlyPerformsDuties = .negated ∨
          f.accountabilityPursuedAccordingToLawsRegulationsAndRelevantStateProvisions = .established) ∧
        (f.failsToPerformOrImproperlyPerformsDuties = .negated ∨
          f.sanctionsImposedOnDirectResponsibleSupervisorsAndOtherDirectlyResponsiblePersonsAccordingToLaw = .established)) := by
  unfold art73Paragraph1
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff]

theorem art73_paragraph1_negated_iff (f : Paragraph1Facts) :
    art73Paragraph1.expected f = .negated ↔
      ((f.failsToPerformOrImproperlyPerformsDuties = .established ∧
          f.accountabilityPursuedAccordingToLawsRegulationsAndRelevantStateProvisions = .negated) ∨
        (f.failsToPerformOrImproperlyPerformsDuties = .established ∧
          f.sanctionsImposedOnDirectResponsibleSupervisorsAndOtherDirectlyResponsiblePersonsAccordingToLaw = .negated)) := by
  unfold art73Paragraph1
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff]

theorem art73_paragraph1_edges :
    art73Paragraph1.expected ⟨.negated, .negated, .negated⟩ = .established ∧
    art73Paragraph1.expected ⟨.established, .established, .established⟩ = .established ∧
    art73Paragraph1.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art73Paragraph1.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art73Paragraph1.expected ⟨.undetermined, .undetermined, .undetermined⟩ = .undetermined ∧
    art73Paragraph1.expected ⟨.undetermined, .established, .established⟩ = .established := by
  decide

@[legal_model] structure Paragraph2Facts where
  /-- 违反有关农产品质量安全、生态环境保护、土地管理等法律法规。 -/
  violatesRelevantLawsAndRegulationsOnAgriculturalProductQualitySafetyEcologicalEnvironmentLandManagementEtc : FactStatus
  /-- 由有关主管部门依法予以处罚。 -/
  punishedByCompetentDepartmentsAccordingToLaw : FactStatus
  /-- 构成犯罪。 -/
  constitutesCrime : FactStatus
  /-- 依法追究刑事责任。 -/
  criminalLiabilityPursuedAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art73Paragraph2 :
    LegalModel (Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_060", "2021-04-29"⟩ 73 "2"
       "违反有关农产品质量安全、生态环境保护、土地管理等法律法规的，由有关主管部门依法予以处罚；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "违反相关法律法规的，应当由主管部门依法处罚；违反相关法律法规且构成犯罪的，应当依法追究刑事责任。"
     scopeNote := "只核第73条第2款条件性责任：违反法律法规、构成犯罪、行政处罚与刑事责任的认定由外部事实或有权解释核定；“等法律法规”为不穷尽列举；违反法律法规不成立时视为未触发。"
     externalFacts := ["是否违反有关农产品质量安全、生态环境保护、土地管理等法律法规", "是否由有关主管部门依法予以处罚", "是否构成犯罪", "是否依法追究刑事责任"] },
   fun f =>
     (f.violatesRelevantLawsAndRegulationsOnAgriculturalProductQualitySafetyEcologicalEnvironmentLandManagementEtc.not.or
        f.punishedByCompetentDepartmentsAccordingToLaw).and
        ((f.violatesRelevantLawsAndRegulationsOnAgriculturalProductQualitySafetyEcologicalEnvironmentLandManagementEtc.and
          f.constitutesCrime).not.or
          f.criminalLiabilityPursuedAccordingToLaw)⟩

theorem art73_paragraph2_iff (f : Paragraph2Facts) :
    art73Paragraph2.expected f = .established ↔
      ((f.violatesRelevantLawsAndRegulationsOnAgriculturalProductQualitySafetyEcologicalEnvironmentLandManagementEtc = .negated ∨
          f.punishedByCompetentDepartmentsAccordingToLaw = .established) ∧
        ((f.violatesRelevantLawsAndRegulationsOnAgriculturalProductQualitySafetyEcologicalEnvironmentLandManagementEtc = .negated ∨
            f.constitutesCrime = .negated) ∨
          f.criminalLiabilityPursuedAccordingToLaw = .established)) := by
  unfold art73Paragraph2
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem art73_paragraph2_negated_iff (f : Paragraph2Facts) :
    art73Paragraph2.expected f = .negated ↔
      ((f.violatesRelevantLawsAndRegulationsOnAgriculturalProductQualitySafetyEcologicalEnvironmentLandManagementEtc = .established ∧
          f.punishedByCompetentDepartmentsAccordingToLaw = .negated) ∨
        (f.violatesRelevantLawsAndRegulationsOnAgriculturalProductQualitySafetyEcologicalEnvironmentLandManagementEtc = .established ∧
          f.constitutesCrime = .established ∧
          f.criminalLiabilityPursuedAccordingToLaw = .negated)) := by
  unfold art73Paragraph2
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.and_eq_established_iff]
  grind

theorem art73_paragraph2_edges :
    art73Paragraph2.expected ⟨.negated, .negated, .negated, .negated⟩ = .established ∧
    art73Paragraph2.expected ⟨.established, .established, .negated, .negated⟩ = .established ∧
    art73Paragraph2.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art73Paragraph2.expected ⟨.established, .negated, .negated, .negated⟩ = .negated ∧
    art73Paragraph2.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art73Paragraph2.expected ⟨.undetermined, .established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art73Paragraph1.reading.source.provision.article.base,
        art73Paragraph1.reading.source.provision.paragraph),
     (art73Paragraph2.reading.source.provision.article.base,
        art73Paragraph2.reading.source.provision.paragraph)] =
      [(73, "1"), (73, "2")] := rfl

end CnLaw.Semantics.Economic.RuralRevitalization.Liability
