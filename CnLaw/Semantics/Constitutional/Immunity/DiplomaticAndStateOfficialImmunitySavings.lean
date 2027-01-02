import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国外国国家豁免法》第二十条：外交代表机构与外国官员特权豁免的保留

现行《中华人民共和国外国国家豁免法》（`cn_02_052`，2023-09-01 通过，2024-01-01 施行）第二十条：

本法规定不影响外国的外交代表机构、领事机构、特别使团、驻国际组织代表团、派往国际会议的代表团及上述机构的相关人员根据中华人民共和国的法律、中华人民共和国缔结或者参加的国际条约享有的特权与豁免。

本法规定不影响外国国家元首、政府首脑、外交部长及其他具有同等身份的官员根据中华人民共和国的法律、中华人民共和国缔结或者参加的国际条约以及国际习惯享有的特权与豁免。

本模块分两款核验第20条：
- 第1款：外国使领团及相关人员 ∧ 根据中国法律、中国缔结或参加国际条约享有的特权与豁免不受本法影响。
- 第2款：外国国家元首等官员 ∧ 根据中国法律、国际条约及国际习惯享有的特权与豁免不受本法影响。
-/

namespace CnLaw.Semantics.Constitutional.Immunity.DiplomaticAndStateOfficialImmunitySavings

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_052", "2023-09-01", 20, "1"⟩
  quotation := "本法规定不影响外国的外交代表机构、领事机构、特别使团、驻国际组织代表团、派往国际会议的代表团及上述机构的相关人员根据中华人民共和国的法律、中华人民共和国缔结或者参加的国际条约享有的特权与豁免。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_052", "2023-09-01", 20, "2"⟩
  quotation := "本法规定不影响外国国家元首、政府首脑、外交部长及其他具有同等身份的官员根据中华人民共和国的法律、中华人民共和国缔结或者参加的国际条约以及国际习惯享有的特权与豁免。"

@[legal_model] structure DiplomaticInstitutionsSavingsFacts where
  /-- 外国使领团及上述机构有关人员。 -/
  specifiedDiplomaticInstitutionsAndPersonnel : FactStatus
  /-- 根据中国法律、中国缔结或参加国际条约享有的特权与豁免不受本法影响。 -/
  privilegesAndImmunitiesUnderPRCLawAndTreatiesUnaffected : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art20DiplomaticInstitutionsSavings :
    LegalModel (DiplomaticInstitutionsSavingsFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "外国外交代表机构等及人员 ∧ 根据中国法律和国际条约享有的特权与豁免不受本法影响的，第20条第1款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第20条第1款两要件：机构与人员范围及特权豁免依据的认定由外部事实或有权解释核定。"
     externalFacts := ["是否外国的外交代表机构、领事机构、特别使团、驻国际组织代表团、派往国际会议的代表团及上述机构有关人员，是否根据中国法律和中国缔结或参加的国际条约享有的特权与豁免不受本法影响。"] },
   fun f =>
     f.specifiedDiplomaticInstitutionsAndPersonnel.and
       f.privilegesAndImmunitiesUnderPRCLawAndTreatiesUnaffected⟩

theorem art20_diplomatic_institutions_savings_iff (f : DiplomaticInstitutionsSavingsFacts) :
    art20DiplomaticInstitutionsSavings.expected f = .established ↔
      (f.specifiedDiplomaticInstitutionsAndPersonnel = .established ∧
        f.privilegesAndImmunitiesUnderPRCLawAndTreatiesUnaffected = .established) := by
  unfold art20DiplomaticInstitutionsSavings
  simp only [FactStatus.and_eq_established_iff]

theorem art20_diplomatic_institutions_savings_negated_iff (f : DiplomaticInstitutionsSavingsFacts) :
    art20DiplomaticInstitutionsSavings.expected f = .negated ↔
      (f.specifiedDiplomaticInstitutionsAndPersonnel = .negated ∨
        f.privilegesAndImmunitiesUnderPRCLawAndTreatiesUnaffected = .negated) := by
  unfold art20DiplomaticInstitutionsSavings
  simp only [FactStatus.and_eq_negated_iff]

theorem art20_diplomatic_institutions_savings_edges :
    art20DiplomaticInstitutionsSavings.expected ⟨.established, .established⟩ = .established ∧
    art20DiplomaticInstitutionsSavings.expected ⟨.negated, .established⟩ = .negated ∧
    art20DiplomaticInstitutionsSavings.expected ⟨.established, .negated⟩ = .negated ∧
    art20DiplomaticInstitutionsSavings.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure StateOfficialSavingsFacts where
  /-- 外国国家元首、政府首脑、外交部长及其他具有同等身份的官员。 -/
  foreignHeadsOfStateGovernmentAndEquivalentOfficials : FactStatus
  /-- 根据中国法律、国际条约以及国际习惯享有的特权与豁免不受本法影响。 -/
  privilegesAndImmunitiesUnderLawTreatiesAndCustomUnaffected : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art20StateOfficialSavings :
    LegalModel (StateOfficialSavingsFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "外国国家元首等官员 ∧ 根据中国法律、国际条约及国际习惯享有的特权与豁免不受本法影响的，第20条第2款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第20条第2款两要件：官员范围及特权豁免依据（含国际习惯）的认定由外部事实或有权解释核定。"
     externalFacts := ["是否外国国家元首、政府首脑、外交部长及其他具有同等身份的官员，是否根据中国法律、中国缔结或参加的国际条约以及国际习惯享有的特权与豁免不受本法影响。"] },
   fun f =>
     f.foreignHeadsOfStateGovernmentAndEquivalentOfficials.and
       f.privilegesAndImmunitiesUnderLawTreatiesAndCustomUnaffected⟩

theorem art20_state_official_savings_iff (f : StateOfficialSavingsFacts) :
    art20StateOfficialSavings.expected f = .established ↔
      (f.foreignHeadsOfStateGovernmentAndEquivalentOfficials = .established ∧
        f.privilegesAndImmunitiesUnderLawTreatiesAndCustomUnaffected = .established) := by
  unfold art20StateOfficialSavings
  simp only [FactStatus.and_eq_established_iff]

theorem art20_state_official_savings_negated_iff (f : StateOfficialSavingsFacts) :
    art20StateOfficialSavings.expected f = .negated ↔
      (f.foreignHeadsOfStateGovernmentAndEquivalentOfficials = .negated ∨
        f.privilegesAndImmunitiesUnderLawTreatiesAndCustomUnaffected = .negated) := by
  unfold art20StateOfficialSavings
  simp only [FactStatus.and_eq_negated_iff]

theorem art20_state_official_savings_edges :
    art20StateOfficialSavings.expected ⟨.established, .established⟩ = .established ∧
    art20StateOfficialSavings.expected ⟨.negated, .established⟩ = .negated ∧
    art20StateOfficialSavings.expected ⟨.established, .negated⟩ = .negated ∧
    art20StateOfficialSavings.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art20DiplomaticInstitutionsSavings.reading.source.provision.article.base,
        art20DiplomaticInstitutionsSavings.reading.source.provision.paragraph),
     (art20StateOfficialSavings.reading.source.provision.article.base,
        art20StateOfficialSavings.reading.source.provision.paragraph)] =
      [(20, "1"), (20, "2")] := rfl

end CnLaw.Semantics.Constitutional.Immunity.DiplomaticAndStateOfficialImmunitySavings
