import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国电子签名法》第三十一条：电子认证服务提供者违法行为的责令改正、吊销许可、十年禁业与公告通知

现行《中华人民共和国电子签名法》（`cn_03_019`，2004-08-28 通过，2019-04-23 修正）第三十一条：

电子认证服务提供者不遵守认证业务规则、未妥善保存与认证相关的信息，或者有其他违法行为的，由国务院信息产业主管部门责令限期改正；逾期未改正的，吊销电子认证许可证书，其直接负责的主管人员和其他直接责任人员十年内不得从事电子认证服务。吊销电子认证许可证书的，应当予以公告并通知工商行政管理部门。

本模块分项核验第31条：
- 三类违法行为之一：不遵守规则、未妥善保存信息、其他违法行为（任一成立）。
- 有违法行为 → 国务院信息产业主管部门责令限期改正（条件式）。
- 逾期未改正 → 吊销电子认证许可证书（条件式）。
- 核对本条逾期未改正并吊销证书的情形。直接负责的主管人员和其他直接责任人员的本条禁业期间恰为十年。
- 吊销证书 → 予以公告并通知工商行政管理部门（条件式）。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CivilCommercial.ElectronicSignature.ServiceProviderLiability

open CnLaw CnLaw.Organization

@[legal_model] structure ViolationFacts where
  /-- 不遵守认证业务规则。 -/
  failsToComplyWithCertificationBusinessRules : FactStatus
  /-- 未妥善保存与认证相关的信息。 -/
  failsToProperlyPreserveCertificationInformation : FactStatus
  /-- 有其他违法行为。 -/
  commitsOtherIllegalActs : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art31Violation :
    LegalModel (ViolationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_019", "2019-04-23"⟩ 31 "1"
       "电子认证服务提供者不遵守认证业务规则、未妥善保存与认证相关的信息，或者有其他违法行为的，由国务院信息产业主管部门责令限期改正；逾期未改正的，吊销电子认证许可证书，其直接负责的主管人员和其他直接责任人员十年内不得从事电子认证服务。吊销电子认证许可证书的，应当予以公告并通知工商行政管理部门。"
     methods := [.literal]
     conclusion := "不遵守业务规则、未妥善保存认证信息、其他违法行为三类之一的，第31条违法行为要求成立；三类均不属于的不成立。"
     scopeNote := "只核第31条三类违法行为任一：不遵守规则、未妥善保存信息及其他违法行为的认定由外部事实或有权解释核定。"
     externalFacts := ["是否不遵守电子认证业务规则", "是否未妥善保存与认证相关的信息", "是否有其他违法行为"] },
   fun f =>
     (f.failsToComplyWithCertificationBusinessRules.or
        f.failsToProperlyPreserveCertificationInformation).or
        f.commitsOtherIllegalActs⟩

theorem art31_violation_iff (f : ViolationFacts) :
    art31Violation.expected f = .established ↔
      (f.failsToComplyWithCertificationBusinessRules = .established ∨
        f.failsToProperlyPreserveCertificationInformation = .established ∨
        f.commitsOtherIllegalActs = .established) := by
  unfold art31Violation
  simp only [FactStatus.or_eq_established_iff]
  grind

theorem art31_violation_negated_iff (f : ViolationFacts) :
    art31Violation.expected f = .negated ↔
      (f.failsToComplyWithCertificationBusinessRules = .negated ∧
        f.failsToProperlyPreserveCertificationInformation = .negated ∧
        f.commitsOtherIllegalActs = .negated) := by
  unfold art31Violation
  simp only [FactStatus.or_eq_negated_iff]
  grind

theorem art31_violation_edges :
    art31Violation.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art31Violation.expected ⟨.negated, .established, .negated⟩ = .established ∧
    art31Violation.expected ⟨.negated, .negated, .established⟩ = .established ∧
    art31Violation.expected ⟨.negated, .negated, .negated⟩ = .negated ∧
    art31Violation.expected ⟨.undetermined, .negated, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure CorrectiveOrderFacts where
  /-- 有第31条违法行为。 -/
  committedViolation : FactStatus
  /-- 由国务院信息产业主管部门责令限期改正。 -/
  orderedToCorrectWithinTimeLimitByDepartment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art31CorrectiveOrder :
    LegalModel (CorrectiveOrderFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_019", "2019-04-23"⟩ 31 "1"
       "电子认证服务提供者不遵守认证业务规则、未妥善保存与认证相关的信息，或者有其他违法行为的，由国务院信息产业主管部门责令限期改正；逾期未改正的，吊销电子认证许可证书，其直接负责的主管人员和其他直接责任人员十年内不得从事电子认证服务。吊销电子认证许可证书的，应当予以公告并通知工商行政管理部门。"
     methods := [.literal]
     conclusion := "无第31条违法行为 ∨ 国务院信息产业主管部门责令限期改正的，责令改正要求成立；有违法行为而未被责令的不成立。"
     scopeNote := "只核第31条责令改正条件式：违法行为及国务院信息产业主管部门责令限期改正的认定由外部事实或有权解释核定。"
     externalFacts := ["是否有第31条违法行为", "是否由国务院信息产业主管部门责令限期改正"] },
   fun f =>
     f.committedViolation.not.or f.orderedToCorrectWithinTimeLimitByDepartment⟩

theorem art31_corrective_order_iff (f : CorrectiveOrderFacts) :
    art31CorrectiveOrder.expected f = .established ↔
      (f.committedViolation = .negated ∨
        f.orderedToCorrectWithinTimeLimitByDepartment = .established) := by
  unfold art31CorrectiveOrder
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art31_corrective_order_negated_iff (f : CorrectiveOrderFacts) :
    art31CorrectiveOrder.expected f = .negated ↔
      (f.committedViolation = .established ∧
        f.orderedToCorrectWithinTimeLimitByDepartment = .negated) := by
  unfold art31CorrectiveOrder
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art31_corrective_order_edges :
    art31CorrectiveOrder.expected ⟨.negated, .negated⟩ = .established ∧
    art31CorrectiveOrder.expected ⟨.established, .established⟩ = .established ∧
    art31CorrectiveOrder.expected ⟨.established, .negated⟩ = .negated ∧
    art31CorrectiveOrder.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure LicenseRevocationFacts where
  /-- 逾期未改正。 -/
  failsToCorrectWithinTimeLimit : FactStatus
  /-- 吊销电子认证许可证书。 -/
  electronicCertificationLicenseRevoked : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art31LicenseRevocation :
    LegalModel (LicenseRevocationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_019", "2019-04-23"⟩ 31 "1"
       "电子认证服务提供者不遵守认证业务规则、未妥善保存与认证相关的信息，或者有其他违法行为的，由国务院信息产业主管部门责令限期改正；逾期未改正的，吊销电子认证许可证书，其直接负责的主管人员和其他直接责任人员十年内不得从事电子认证服务。吊销电子认证许可证书的，应当予以公告并通知工商行政管理部门。"
     methods := [.literal]
     conclusion := "未逾期未改正 ∨ 吊销电子认证许可证书的，吊销许可要求成立；逾期未改正而未吊销的不成立。"
     scopeNote := "只核第31条吊销许可条件式：逾期未改正及吊销电子认证许可证书的认定由外部事实或有权解释核定。"
     externalFacts := ["是否逾期未改正", "是否吊销电子认证许可证书"] },
   fun f =>
     f.failsToCorrectWithinTimeLimit.not.or f.electronicCertificationLicenseRevoked⟩

theorem art31_license_revocation_iff (f : LicenseRevocationFacts) :
    art31LicenseRevocation.expected f = .established ↔
      (f.failsToCorrectWithinTimeLimit = .negated ∨
        f.electronicCertificationLicenseRevoked = .established) := by
  unfold art31LicenseRevocation
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art31_license_revocation_negated_iff (f : LicenseRevocationFacts) :
    art31LicenseRevocation.expected f = .negated ↔
      (f.failsToCorrectWithinTimeLimit = .established ∧
        f.electronicCertificationLicenseRevoked = .negated) := by
  unfold art31LicenseRevocation
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art31_license_revocation_edges :
    art31LicenseRevocation.expected ⟨.negated, .negated⟩ = .established ∧
    art31LicenseRevocation.expected ⟨.established, .established⟩ = .established ∧
    art31LicenseRevocation.expected ⟨.established, .negated⟩ = .negated ∧
    art31LicenseRevocation.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure TenYearBanFacts where
  /-- 第31条所涉逾期未改正，电子认证许可证书已依本条吊销。 -/
  electronicCertificationLicenseRevoked : FactStatus
  /-- 仅归于第31条的法定禁业期间，按整年填写。不计其他依据的限制和自愿停业。 -/
  prohibitionYearsForResponsiblePersonnel : Nat
  deriving DecidableEq, Repr

@[legal_model] def art31TenYearBan :
    LegalModel (TenYearBanFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_019", "2019-04-23"⟩ 31 "1"
       "电子认证服务提供者不遵守认证业务规则、未妥善保存与认证相关的信息，或者有其他违法行为的，由国务院信息产业主管部门责令限期改正；逾期未改正的，吊销电子认证许可证书，其直接负责的主管人员和其他直接责任人员十年内不得从事电子认证服务。吊销电子认证许可证书的，应当予以公告并通知工商行政管理部门。"
     methods := [.literal]
     conclusion := "对本条所涉吊证情形，直接负责的主管人员和其他直接责任人员不得从事电子认证服务的法定期间应恰为十年。"
     scopeNote := "只核所报年数与本条是否一致。未发生本条吊证事实时条件式成立，不确认禁业。未判断起止日期、实际从业或其他依据的限制。"
     externalFacts := ["是否因本条所述逾期未改正而吊销许可证书，以及对本条两类责任人员所报的本条禁业年数。"] },
   fun f => f.electronicCertificationLicenseRevoked.not.or
     (FactStatus.ofBool (decide (f.prohibitionYearsForResponsiblePersonnel = 10)))⟩

theorem art31_ten_year_ban_iff (f : TenYearBanFacts) :
    art31TenYearBan.expected f = .established ↔
      f.electronicCertificationLicenseRevoked = .negated ∨
        f.prohibitionYearsForResponsiblePersonnel = 10 := by
  unfold art31TenYearBan
  by_cases h : f.prohibitionYearsForResponsiblePersonnel = 10 <;>
    simp [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
      FactStatus.ofBool, h]

theorem art31_ten_year_ban_negated_iff (f : TenYearBanFacts) :
    art31TenYearBan.expected f = .negated ↔
      f.electronicCertificationLicenseRevoked = .established ∧
        f.prohibitionYearsForResponsiblePersonnel ≠ 10 := by
  unfold art31TenYearBan
  by_cases h : f.prohibitionYearsForResponsiblePersonnel = 10 <;>
    simp [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
      FactStatus.ofBool, h]

/-- 本条所涉吊证事实已查明时，短于或长于十年的期间均不符合本条。 -/
theorem art31_ten_year_ban_exact (years : Nat) :
    (art31TenYearBan.expected ⟨.established, years⟩ = .established ↔ years = 10) ∧
    (art31TenYearBan.expected ⟨.established, years⟩ = .negated ↔ years ≠ 10) := by
  simp [art31_ten_year_ban_iff, art31_ten_year_ban_negated_iff]

theorem art31_ten_year_ban_edges :
    art31TenYearBan.expected ⟨.established, 9⟩ = .negated ∧
    art31TenYearBan.expected ⟨.established, 10⟩ = .established ∧
    art31TenYearBan.expected ⟨.established, 11⟩ = .negated ∧
    art31TenYearBan.expected ⟨.established, 0⟩ = .negated ∧
    art31TenYearBan.expected ⟨.negated, 11⟩ = .established ∧
    art31TenYearBan.expected ⟨.undetermined, 9⟩ = .undetermined ∧
    art31TenYearBan.expected ⟨.undetermined, 10⟩ = .established ∧
    art31TenYearBan.expected ⟨.undetermined, 11⟩ = .undetermined := by
  decide

@[legal_model] structure AnnouncementFacts where
  /-- 吊销电子认证许可证书。 -/
  electronicCertificationLicenseRevoked : FactStatus
  /-- 予以公告并通知工商行政管理部门。 -/
  announcedAndIndustryCommerceDepartmentNotified : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art31Announcement :
    LegalModel (AnnouncementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_019", "2019-04-23"⟩ 31 "1"
       "电子认证服务提供者不遵守认证业务规则、未妥善保存与认证相关的信息，或者有其他违法行为的，由国务院信息产业主管部门责令限期改正；逾期未改正的，吊销电子认证许可证书，其直接负责的主管人员和其他直接责任人员十年内不得从事电子认证服务。吊销电子认证许可证书的，应当予以公告并通知工商行政管理部门。"
     methods := [.literal]
     conclusion := "未吊销电子认证许可证书 ∨ 吊销后予以公告并通知工商行政管理部门的，第31条公告通知要求成立；吊销而未公告通知的不成立。"
     scopeNote := "只核第31条公告通知条件式：吊销证书及予以公告并通知工商行政管理部门的认定由外部事实或有权解释核定。"
     externalFacts := ["电子认证许可证书是否被吊销", "是否予以公告并通知工商行政管理部门"] },
   fun f =>
     f.electronicCertificationLicenseRevoked.not.or
       f.announcedAndIndustryCommerceDepartmentNotified⟩

theorem art31_announcement_iff (f : AnnouncementFacts) :
    art31Announcement.expected f = .established ↔
      (f.electronicCertificationLicenseRevoked = .negated ∨
        f.announcedAndIndustryCommerceDepartmentNotified = .established) := by
  unfold art31Announcement
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art31_announcement_negated_iff (f : AnnouncementFacts) :
    art31Announcement.expected f = .negated ↔
      (f.electronicCertificationLicenseRevoked = .established ∧
        f.announcedAndIndustryCommerceDepartmentNotified = .negated) := by
  unfold art31Announcement
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art31_announcement_edges :
    art31Announcement.expected ⟨.negated, .negated⟩ = .established ∧
    art31Announcement.expected ⟨.established, .established⟩ = .established ∧
    art31Announcement.expected ⟨.established, .negated⟩ = .negated ∧
    art31Announcement.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art31Violation.reading.source.provision.article.base,
        art31Violation.reading.source.provision.paragraph),
     (art31CorrectiveOrder.reading.source.provision.article.base,
        art31CorrectiveOrder.reading.source.provision.paragraph),
     (art31LicenseRevocation.reading.source.provision.article.base,
        art31LicenseRevocation.reading.source.provision.paragraph),
     (art31TenYearBan.reading.source.provision.article.base,
        art31TenYearBan.reading.source.provision.paragraph),
     (art31Announcement.reading.source.provision.article.base,
        art31Announcement.reading.source.provision.paragraph)] =
      [(31, "1"), (31, "1"), (31, "1"), (31, "1"), (31, "1")] := rfl

end CnLaw.Semantics.CivilCommercial.ElectronicSignature.ServiceProviderLiability
