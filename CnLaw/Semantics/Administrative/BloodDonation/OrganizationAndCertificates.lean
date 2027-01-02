import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国献血法》第六条：献血动员组织、军队办法与无偿献血证书

现行《中华人民共和国献血法》（`cn_04_032`，1997-12-29 通过，1998-10-01 施行）第六条：

国家机关、军队、社会团体、企业事业组织、居民委员会、村民委员会，应当动员和组织本单位或者本居住区的适龄公民参加献血。

现役军人献血的动员和组织办法，由中国人民解放军卫生主管部门制定。

对献血者，发给国务院卫生行政部门制作的无偿献血证书，有关单位可以给予适当补贴。

本模块分款核验第6条：
- 第1款：属于列举单位或组织 ∧ 动员和组织本单位或者本居住区适龄公民参加献血 → 第1款要求成立。
- 第2款：由中国人民解放军卫生主管部门制定现役军人献血的动员和组织办法 → 第2款要求成立。
- 第3款：发给国务院卫生行政部门制作的无偿献血证书 ∧ 有关单位可以给予适当补贴 → 第3款要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.BloodDonation.OrganizationAndCertificates

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_032", "1997-12-29", 6, "1"⟩
  quotation := "国家机关、军队、社会团体、企业事业组织、居民委员会、村民委员会，应当动员和组织本单位或者本居住区的适龄公民参加献血。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_032", "1997-12-29", 6, "2"⟩
  quotation := "现役军人献血的动员和组织办法，由中国人民解放军卫生主管部门制定。"

@[legal_source] def paragraph3Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_032", "1997-12-29", 6, "3"⟩
  quotation := "对献血者，发给国务院卫生行政部门制作的无偿献血证书，有关单位可以给予适当补贴。"

@[legal_model] structure OrganizationMobilizationFacts where
  /-- 属于国家机关、军队、社会团体、企业事业组织、居民委员会、村民委员会之一。 -/
  coveredOrganizationOrCommittee : FactStatus
  /-- 动员和组织本单位或者本居住区的适龄公民参加献血。 -/
  mobilizesAndOrganizesAgeEligibleCitizens : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art6OrganizationMobilization :
    LegalModel (OrganizationMobilizationFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "属于第6条第1款列举单位或组织 ∧ 动员和组织本单位或者本居住区适龄公民参加献血的，第1款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第6条第1款两要件：单位或组织类别、适龄公民及动员组织行为的认定由外部事实或有权解释核定。"
     externalFacts := ["是否属于国家机关、军队、社会团体、企业事业组织、居民委员会、村民委员会之一，是否动员和组织本单位或者本居住区的适龄公民参加献血。"] },
   fun f =>
     f.coveredOrganizationOrCommittee.and f.mobilizesAndOrganizesAgeEligibleCitizens⟩

theorem art6_organization_mobilization_iff (f : OrganizationMobilizationFacts) :
    art6OrganizationMobilization.expected f = .established ↔
      (f.coveredOrganizationOrCommittee = .established ∧
        f.mobilizesAndOrganizesAgeEligibleCitizens = .established) := by
  unfold art6OrganizationMobilization
  simp only [FactStatus.and_eq_established_iff]

theorem art6_organization_mobilization_negated_iff (f : OrganizationMobilizationFacts) :
    art6OrganizationMobilization.expected f = .negated ↔
      (f.coveredOrganizationOrCommittee = .negated ∨
        f.mobilizesAndOrganizesAgeEligibleCitizens = .negated) := by
  unfold art6OrganizationMobilization
  simp only [FactStatus.and_eq_negated_iff]

theorem art6_organization_mobilization_edges :
    art6OrganizationMobilization.expected ⟨.established, .established⟩ = .established ∧
    art6OrganizationMobilization.expected ⟨.negated, .established⟩ = .negated ∧
    art6OrganizationMobilization.expected ⟨.established, .negated⟩ = .negated ∧
    art6OrganizationMobilization.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure MilitaryDonationMeasuresFacts where
  /-- 现役军人献血的动员和组织办法由中国人民解放军卫生主管部门制定。 -/
  plaHealthDepartmentFormulatesActiveDutyMeasures : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art6MilitaryDonationMeasures :
    LegalModel (MilitaryDonationMeasuresFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "由中国人民解放军卫生主管部门制定现役军人献血的动员和组织办法的，第6条第2款要求成立；否则不成立。"
     scopeNote := "只核第6条第2款：制定主体与现役军人献血动员组织办法的认定由外部事实或有权解释核定。"
     externalFacts := ["是否由中国人民解放军卫生主管部门制定现役军人献血的动员和组织办法。"] },
   fun f => f.plaHealthDepartmentFormulatesActiveDutyMeasures⟩

theorem art6_military_donation_measures_iff (f : MilitaryDonationMeasuresFacts) :
    art6MilitaryDonationMeasures.expected f = .established ↔
      f.plaHealthDepartmentFormulatesActiveDutyMeasures = .established := by
  unfold art6MilitaryDonationMeasures
  rfl

theorem art6_military_donation_measures_negated_iff (f : MilitaryDonationMeasuresFacts) :
    art6MilitaryDonationMeasures.expected f = .negated ↔
      f.plaHealthDepartmentFormulatesActiveDutyMeasures = .negated := by
  unfold art6MilitaryDonationMeasures
  rfl

theorem art6_military_donation_measures_edges :
    art6MilitaryDonationMeasures.expected ⟨.established⟩ = .established ∧
    art6MilitaryDonationMeasures.expected ⟨.negated⟩ = .negated ∧
    art6MilitaryDonationMeasures.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure DonorCertificateFacts where
  /-- 发给国务院卫生行政部门制作的无偿献血证书。 -/
  issuesStateCouncilHealthDeptFreeDonationCertificate : FactStatus
  /-- 有关单位可以给予适当补贴。 -/
  relevantUnitMayGiveAppropriateSubsidy : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art6DonorCertificate :
    LegalModel (DonorCertificateFacts → FactStatus) :=
  ⟨{ source := paragraph3Text, methods := [.literal]
     conclusion := "发给国务院卫生行政部门制作的无偿献血证书 ∧ 有关单位可以给予适当补贴的，第6条第3款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第6条第3款两要件：无偿献血证书发放与适当补贴的认定由外部事实或有权解释核定；“可以给予适当补贴”为裁量性规范，由输入事实标明是否给予。"
     externalFacts := ["是否对献血者发给国务院卫生行政部门制作的无偿献血证书，有关单位是否给予适当补贴。"] },
   fun f =>
     f.issuesStateCouncilHealthDeptFreeDonationCertificate.and
       f.relevantUnitMayGiveAppropriateSubsidy⟩

theorem art6_donor_certificate_iff (f : DonorCertificateFacts) :
    art6DonorCertificate.expected f = .established ↔
      (f.issuesStateCouncilHealthDeptFreeDonationCertificate = .established ∧
        f.relevantUnitMayGiveAppropriateSubsidy = .established) := by
  unfold art6DonorCertificate
  simp only [FactStatus.and_eq_established_iff]

theorem art6_donor_certificate_negated_iff (f : DonorCertificateFacts) :
    art6DonorCertificate.expected f = .negated ↔
      (f.issuesStateCouncilHealthDeptFreeDonationCertificate = .negated ∨
        f.relevantUnitMayGiveAppropriateSubsidy = .negated) := by
  unfold art6DonorCertificate
  simp only [FactStatus.and_eq_negated_iff]

theorem art6_donor_certificate_edges :
    art6DonorCertificate.expected ⟨.established, .established⟩ = .established ∧
    art6DonorCertificate.expected ⟨.negated, .established⟩ = .negated ∧
    art6DonorCertificate.expected ⟨.established, .negated⟩ = .negated ∧
    art6DonorCertificate.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art6OrganizationMobilization.reading.source.provision.article.base,
        art6OrganizationMobilization.reading.source.provision.paragraph),
     (art6MilitaryDonationMeasures.reading.source.provision.article.base,
        art6MilitaryDonationMeasures.reading.source.provision.paragraph),
     (art6DonorCertificate.reading.source.provision.article.base,
        art6DonorCertificate.reading.source.provision.paragraph)] =
      [(6, "1"), (6, "2"), (6, "3")] := rfl

end CnLaw.Semantics.Administrative.BloodDonation.OrganizationAndCertificates
