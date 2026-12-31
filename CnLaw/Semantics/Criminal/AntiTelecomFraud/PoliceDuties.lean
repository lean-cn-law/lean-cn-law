import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反电信网络诈骗法》第二十七条：公安机关打击治理机制、队伍配合与立案侦查

现行《中华人民共和国反电信网络诈骗法》（`cn_08_004`，2022-09-02 通过，2022-12-01 施行）第二十七条：

公安机关应当建立完善打击治理电信网络诈骗工作机制，加强专门队伍和专业技术建设，各警种、各地公安机关应当密切配合，依法有效惩处电信网络诈骗活动。

公安机关接到电信网络诈骗活动的报案或者发现电信网络诈骗活动，应当依照《中华人民共和国刑事诉讼法》的规定立案侦查。

本模块核验第27条的两组要件：
机制与队伍：公安机关 ∧ 建立完善打击治理工作机制 ∧ 加强专门队伍和专业技术建设 ∧ 各警种、各地公安机关密切配合 ∧ 依法有效惩处电信网络诈骗活动 → 第27条第一款要求成立；
立案侦查：接到电信网络诈骗活动的报案或者发现电信网络诈骗活动 ∧ 依照《中华人民共和国刑事诉讼法》的规定立案侦查 → 第27条第二款要求成立。
“专门队伍和专业技术建设”“各警种、各地公安机关”“密切配合”“依法有效惩处”“刑事诉讼法规定的立案侦查”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.AntiTelecomFraud.PoliceDuties

open CnLaw CnLaw.Organization

/-! ## 一、第27条第一款：打击治理机制、队伍配合与依法惩处 -/

@[legal_model] structure PoliceMechanismFacts where
  /-- 公安机关。 -/
  isPublicSecurityOrgan : FactStatus
  /-- 建立完善打击治理电信网络诈骗工作机制。 -/
  establishesAndImprovesWorkingMechanism : FactStatus
  /-- 加强专门队伍和专业技术建设。 -/
  strengthensSpecializedTeamAndTechnicalConstruction : FactStatus
  /-- 各警种、各地公安机关密切配合。 -/
  policeTypesAndLocalOrgansCooperateClosely : FactStatus
  /-- 依法有效惩处电信网络诈骗活动。 -/
  punishesFraudEffectivelyAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art27MechanismAndTeam :
    LegalModel (PoliceMechanismFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 27 "1"
       "公安机关应当建立完善打击治理电信网络诈骗工作机制，加强专门队伍和专业技术建设，各警种、各地公安机关应当密切配合，依法有效惩处电信网络诈骗活动。"
     methods := [.literal]
     conclusion := "公安机关 ∧ 建立完善工作机制 ∧ 加强专门队伍和专业技术建设 ∧ 各警种各地公安机关密切配合 ∧ 依法有效惩处电信网络诈骗活动的，第27条第一款要求成立；五要件之一不成立的不成立。"
     scopeNote := "只核第27条第一款机制与队伍的五要件：“专门队伍和专业技术建设”“各警种、各地公安机关”“密切配合”“依法有效惩处”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否公安机关，是否建立完善打击治理工作机制，是否加强专门队伍和专业技术建设，是否各警种、各地公安机关密切配合，是否依法有效惩处电信网络诈骗活动。"] },
   fun f =>
     ((((f.isPublicSecurityOrgan.and f.establishesAndImprovesWorkingMechanism).and
        f.strengthensSpecializedTeamAndTechnicalConstruction).and
       f.policeTypesAndLocalOrgansCooperateClosely).and
      f.punishesFraudEffectivelyAccordingToLaw)⟩

theorem art27_mechanism_and_team_iff (f : PoliceMechanismFacts) :
    art27MechanismAndTeam.expected f = .established ↔
      (f.isPublicSecurityOrgan = .established ∧
        f.establishesAndImprovesWorkingMechanism = .established ∧
        f.strengthensSpecializedTeamAndTechnicalConstruction = .established ∧
        f.policeTypesAndLocalOrgansCooperateClosely = .established ∧
        f.punishesFraudEffectivelyAccordingToLaw = .established) := by
  unfold art27MechanismAndTeam
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art27_mechanism_and_team_negated_iff (f : PoliceMechanismFacts) :
    art27MechanismAndTeam.expected f = .negated ↔
      (f.isPublicSecurityOrgan = .negated ∨
        f.establishesAndImprovesWorkingMechanism = .negated ∨
        f.strengthensSpecializedTeamAndTechnicalConstruction = .negated ∨
        f.policeTypesAndLocalOrgansCooperateClosely = .negated ∨
        f.punishesFraudEffectivelyAccordingToLaw = .negated) := by
  unfold art27MechanismAndTeam
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art27_mechanism_and_team_edges :
    art27MechanismAndTeam.expected ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art27MechanismAndTeam.expected ⟨.negated, .established, .established, .established, .established⟩ = .negated ∧
    art27MechanismAndTeam.expected ⟨.established, .negated, .established, .established, .established⟩ = .negated ∧
    art27MechanismAndTeam.expected ⟨.established, .established, .negated, .established, .established⟩ = .negated ∧
    art27MechanismAndTeam.expected ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art27MechanismAndTeam.expected ⟨.established, .established, .established, .established, .negated⟩ = .negated ∧
    art27MechanismAndTeam.expected ⟨.undetermined, .established, .established, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第27条第二款：接到报案或者发现后立案侦查 -/

@[legal_model] structure FilingAndInvestigationFacts where
  /-- 接到电信网络诈骗活动的报案或者发现电信网络诈骗活动。 -/
  receivesReportOrDiscoversFraud : FactStatus
  /-- 依照《中华人民共和国刑事诉讼法》的规定立案侦查。 -/
  filesCaseAndInvestigatesAccordingToCriminalProcedureLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art27FilingAndInvestigation :
    LegalModel (FilingAndInvestigationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 27 "2"
       "公安机关接到电信网络诈骗活动的报案或者发现电信网络诈骗活动，应当依照《中华人民共和国刑事诉讼法》的规定立案侦查。"
     methods := [.literal]
     conclusion := "接到电信网络诈骗活动的报案或者发现电信网络诈骗活动 ∧ 依照《中华人民共和国刑事诉讼法》的规定立案侦查的，第27条第二款要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第27条第二款立案侦查的二要件：“刑事诉讼法规定的立案侦查”的认定由外部事实或有权解释核定。"
     externalFacts := ["公安机关是否接到电信网络诈骗活动的报案或者发现电信网络诈骗活动，是否依照《中华人民共和国刑事诉讼法》的规定立案侦查。"] },
   fun f =>
     f.receivesReportOrDiscoversFraud.and
       f.filesCaseAndInvestigatesAccordingToCriminalProcedureLaw⟩

theorem art27_filing_and_investigation_iff (f : FilingAndInvestigationFacts) :
    art27FilingAndInvestigation.expected f = .established ↔
      (f.receivesReportOrDiscoversFraud = .established ∧
        f.filesCaseAndInvestigatesAccordingToCriminalProcedureLaw = .established) := by
  unfold art27FilingAndInvestigation
  simp only [FactStatus.and_eq_established_iff]

theorem art27_filing_and_investigation_negated_iff (f : FilingAndInvestigationFacts) :
    art27FilingAndInvestigation.expected f = .negated ↔
      (f.receivesReportOrDiscoversFraud = .negated ∨
        f.filesCaseAndInvestigatesAccordingToCriminalProcedureLaw = .negated) := by
  unfold art27FilingAndInvestigation
  simp only [FactStatus.and_eq_negated_iff]

theorem art27_filing_and_investigation_edges :
    art27FilingAndInvestigation.expected ⟨.established, .established⟩ = .established ∧
    art27FilingAndInvestigation.expected ⟨.negated, .established⟩ = .negated ∧
    art27FilingAndInvestigation.expected ⟨.established, .negated⟩ = .negated ∧
    art27FilingAndInvestigation.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art27MechanismAndTeam.reading.source.provision.article.base,
        art27MechanismAndTeam.reading.source.provision.paragraph),
      (art27FilingAndInvestigation.reading.source.provision.article.base,
        art27FilingAndInvestigation.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(27, "1"), (27, "2")] := rfl

end CnLaw.Semantics.AntiTelecomFraud.PoliceDuties
