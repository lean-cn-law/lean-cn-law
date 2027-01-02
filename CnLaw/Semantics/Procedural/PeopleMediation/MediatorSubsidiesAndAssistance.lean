import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Procedural.PeopleMediation.Organization

/-!
# 《中华人民共和国人民调解法》第十六条：调解员误工补贴、医疗生活救助与牺牲抚恤优待

现行《中华人民共和国人民调解法》（`cn_09_009`，2010-08-28 通过，2011-01-01 施行）第十六条：

人民调解员从事调解工作，应当给予适当的误工补贴；因从事调解工作致伤致残，生活发生困难的，当地人民政府应当提供必要的医疗、生活救助；在人民调解工作岗位上牺牲的人民调解员，其配偶、子女按照国家规定享受抚恤和优待。

本模块分句核验第16条：
- 第一句：人民调解员从事调解工作给予适当误工补贴 → 要求成立。
- 第二句：因从事调解工作致伤致残且生活发生困难 → 当地人民政府提供必要医疗、生活救助（条件式）。
- 第三句：在人民调解工作岗位上牺牲的调解员之配偶、子女按国家规定享受抚恤和优待 → 要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Procedural.PeopleMediation.MediatorSubsidiesAndAssistance

open CnLaw CnLaw.Organization

@[legal_model] structure LostWorkAllowanceFacts where
  /-- 人民调解员从事调解工作，应当给予适当的误工补贴。 -/
  mediatorsGivenAppropriateLostWorkAllowance : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art16LostWorkAllowance :
    LegalModel (LostWorkAllowanceFacts → FactStatus) :=
  ⟨{ source := CnLaw.Semantics.PeopleMediation.mediationFamily.source .enacted2010 16 "1"
       "人民调解员从事调解工作，应当给予适当的误工补贴；因从事调解工作致伤致残，生活发生困难的，当地人民政府应当提供必要的医疗、生活救助；在人民调解工作岗位上牺牲的人民调解员，其配偶、子女按照国家规定享受抚恤和优待。"
     methods := [.literal]
     conclusion := "人民调解员从事调解工作给予适当误工补贴的，第16条第一句要求成立；否则不成立。"
     scopeNote := "只核第16条第一句：调解员身份、调解工作及适当误工补贴的认定由外部事实或有权解释核定。"
     externalFacts := ["人民调解员从事调解工作是否给予适当的误工补贴。"] },
   fun f => f.mediatorsGivenAppropriateLostWorkAllowance⟩

theorem art16_lost_work_allowance_iff (f : LostWorkAllowanceFacts) :
    art16LostWorkAllowance.expected f = .established ↔
      f.mediatorsGivenAppropriateLostWorkAllowance = .established := by
  unfold art16LostWorkAllowance
  rfl

theorem art16_lost_work_allowance_negated_iff (f : LostWorkAllowanceFacts) :
    art16LostWorkAllowance.expected f = .negated ↔
      f.mediatorsGivenAppropriateLostWorkAllowance = .negated := by
  unfold art16LostWorkAllowance
  rfl

theorem art16_lost_work_allowance_edges :
    art16LostWorkAllowance.expected ⟨.established⟩ = .established ∧
    art16LostWorkAllowance.expected ⟨.negated⟩ = .negated ∧
    art16LostWorkAllowance.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure MedicalLivingAssistanceFacts where
  /-- 因从事调解工作致伤致残，生活发生困难。 -/
  injuredDisabledDueToMediationWithLivingDifficulty : FactStatus
  /-- 当地人民政府提供必要的医疗、生活救助。 -/
  localGovernmentProvidesNecessaryMedicalAndLivingAssistance : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art16MedicalLivingAssistance :
    LegalModel (MedicalLivingAssistanceFacts → FactStatus) :=
  ⟨{ source := CnLaw.Semantics.PeopleMediation.mediationFamily.source .enacted2010 16 "1"
       "人民调解员从事调解工作，应当给予适当的误工补贴；因从事调解工作致伤致残，生活发生困难的，当地人民政府应当提供必要的医疗、生活救助；在人民调解工作岗位上牺牲的人民调解员，其配偶、子女按照国家规定享受抚恤和优待。"
     methods := [.literal]
     conclusion := "不属因从事调解工作致伤致残生活困难情形 ∨ 当地人民政府提供必要医疗、生活救助的，第16条第二句要求成立；属该情形而未提供救助的不成立。"
     scopeNote := "只核第16条第二句条件式：致伤致残生活困难及医疗生活救助的认定由外部事实或有权解释核定。"
     externalFacts := ["是否因从事调解工作致伤致残且生活发生困难，当地人民政府是否提供必要的医疗、生活救助。"] },
   fun f =>
     f.injuredDisabledDueToMediationWithLivingDifficulty.not.or
       f.localGovernmentProvidesNecessaryMedicalAndLivingAssistance⟩

theorem art16_medical_living_assistance_iff (f : MedicalLivingAssistanceFacts) :
    art16MedicalLivingAssistance.expected f = .established ↔
      (f.injuredDisabledDueToMediationWithLivingDifficulty = .negated ∨
        f.localGovernmentProvidesNecessaryMedicalAndLivingAssistance = .established) := by
  unfold art16MedicalLivingAssistance
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art16_medical_living_assistance_negated_iff (f : MedicalLivingAssistanceFacts) :
    art16MedicalLivingAssistance.expected f = .negated ↔
      (f.injuredDisabledDueToMediationWithLivingDifficulty = .established ∧
        f.localGovernmentProvidesNecessaryMedicalAndLivingAssistance = .negated) := by
  unfold art16MedicalLivingAssistance
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art16_medical_living_assistance_edges :
    art16MedicalLivingAssistance.expected ⟨.negated, .negated⟩ = .established ∧
    art16MedicalLivingAssistance.expected ⟨.established, .established⟩ = .established ∧
    art16MedicalLivingAssistance.expected ⟨.established, .negated⟩ = .negated ∧
    art16MedicalLivingAssistance.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure SurvivorPensionFacts where
  /-- 在人民调解工作岗位上牺牲的调解员，其配偶、子女按照国家规定享受抚恤和优待。 -/
  survivingSpouseAndChildrenEnjoyPensionAndPreferencePerStateRegulations : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art16SurvivorPension :
    LegalModel (SurvivorPensionFacts → FactStatus) :=
  ⟨{ source := CnLaw.Semantics.PeopleMediation.mediationFamily.source .enacted2010 16 "1"
       "人民调解员从事调解工作，应当给予适当的误工补贴；因从事调解工作致伤致残，生活发生困难的，当地人民政府应当提供必要的医疗、生活救助；在人民调解工作岗位上牺牲的人民调解员，其配偶、子女按照国家规定享受抚恤和优待。"
     methods := [.literal]
     conclusion := "在人民调解工作岗位上牺牲的调解员之配偶、子女按国家规定享受抚恤和优待的，第16条第三句要求成立；否则不成立。"
     scopeNote := "只核第16条第三句：牺牲、配偶子女及抚恤优待的认定由外部事实或有权解释核定。"
     externalFacts := ["在人民调解工作岗位上牺牲的人民调解员之配偶、子女是否按照国家规定享受抚恤和优待。"] },
   fun f => f.survivingSpouseAndChildrenEnjoyPensionAndPreferencePerStateRegulations⟩

theorem art16_survivor_pension_iff (f : SurvivorPensionFacts) :
    art16SurvivorPension.expected f = .established ↔
      f.survivingSpouseAndChildrenEnjoyPensionAndPreferencePerStateRegulations = .established := by
  unfold art16SurvivorPension
  rfl

theorem art16_survivor_pension_negated_iff (f : SurvivorPensionFacts) :
    art16SurvivorPension.expected f = .negated ↔
      f.survivingSpouseAndChildrenEnjoyPensionAndPreferencePerStateRegulations = .negated := by
  unfold art16SurvivorPension
  rfl

theorem art16_survivor_pension_edges :
    art16SurvivorPension.expected ⟨.established⟩ = .established ∧
    art16SurvivorPension.expected ⟨.negated⟩ = .negated ∧
    art16SurvivorPension.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art16LostWorkAllowance.reading.source.provision.article.base,
        art16LostWorkAllowance.reading.source.provision.paragraph),
     (art16MedicalLivingAssistance.reading.source.provision.article.base,
        art16MedicalLivingAssistance.reading.source.provision.paragraph),
     (art16SurvivorPension.reading.source.provision.article.base,
        art16SurvivorPension.reading.source.provision.paragraph)] =
      [(16, "1"), (16, "1"), (16, "1")] := rfl

end CnLaw.Semantics.Procedural.PeopleMediation.MediatorSubsidiesAndAssistance
