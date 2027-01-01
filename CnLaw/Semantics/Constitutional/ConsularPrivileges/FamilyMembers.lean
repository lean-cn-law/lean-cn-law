import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国领事特权与豁免条例》第二十一条：共同生活的配偶及未成年子女的特权与豁免

现行《中华人民共和国领事特权与豁免条例》（`cn_02_019`，1990-10-30 通过并施行）第二十一条：

与领事官员、领馆行政技术人员、领馆服务人员共同生活的配偶及未成年子女，分别享有领事官员、领馆行政技术人员、领馆服务人员根据本条例第七条、第十七条、第十八条、第十九条的规定所享有的特权与豁免，但身为中国公民或者在中国永久居留的外国人除外。

本模块核验第21条三类人员家属的分别享有：
- 与领事官员共同生活的配偶及未成年子女 ∧ 非中国公民或境内永久居留外国人 → 享有领事官员依第7、17、18、19条特权豁免。
- 与领馆行政技术人员共同生活者 ∧ 非除外身份 → 享有行政技术人员依该四条特权豁免。
- 与领馆服务人员共同生活者 ∧ 非除外身份 → 享有服务人员依该四条特权豁免。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.ConsularPrivileges.FamilyMembers

open CnLaw CnLaw.Organization

@[legal_model] structure OfficerFamilyFacts where
  /-- 与领事官员共同生活的配偶及未成年子女。 -/
  spouseOrMinorChildLivingWithConsularOfficer : FactStatus
  /-- 身为中国公民或者在中国永久居留的外国人。 -/
  chineseCitizenOrPermanentlyResidentForeigner : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art21OfficerFamily :
    LegalModel (OfficerFamilyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_019", "1990-10-30"⟩ 21 "1"
       "与领事官员、领馆行政技术人员、领馆服务人员共同生活的配偶及未成年子女，分别享有领事官员、领馆行政技术人员、领馆服务人员根据本条例第七条、第十七条、第十八条、第十九条的规定所享有的特权与豁免，但身为中国公民或者在中国永久居留的外国人除外。"
     methods := [.literal]
     conclusion := "与领事官员共同生活的配偶及未成年子女 ∧ 非中国公民或境内永久居留外国人的，享有领事官员依第7、17、18、19条特权豁免，第21条该项要求成立；否则不成立。"
     scopeNote := "只核第21条领事官员家属一项：共同生活、未成年及除外身份的认定由外部事实或有权解释核定。"
     externalFacts := ["是否与领事官员共同生活的配偶及未成年子女，是否身为中国公民或者在中国永久居留的外国人。"] },
   fun f =>
     f.spouseOrMinorChildLivingWithConsularOfficer.and
       f.chineseCitizenOrPermanentlyResidentForeigner.not⟩

theorem art21_officer_family_iff (f : OfficerFamilyFacts) :
    art21OfficerFamily.expected f = .established ↔
      (f.spouseOrMinorChildLivingWithConsularOfficer = .established ∧
        f.chineseCitizenOrPermanentlyResidentForeigner = .negated) := by
  unfold art21OfficerFamily
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art21_officer_family_negated_iff (f : OfficerFamilyFacts) :
    art21OfficerFamily.expected f = .negated ↔
      (f.spouseOrMinorChildLivingWithConsularOfficer = .negated ∨
        f.chineseCitizenOrPermanentlyResidentForeigner = .established) := by
  unfold art21OfficerFamily
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art21_officer_family_edges :
    art21OfficerFamily.expected ⟨.established, .negated⟩ = .established ∧
    art21OfficerFamily.expected ⟨.established, .established⟩ = .negated ∧
    art21OfficerFamily.expected ⟨.negated, .negated⟩ = .negated ∧
    art21OfficerFamily.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure AdminTechnicalFamilyFacts where
  /-- 与领馆行政技术人员共同生活的配偶及未成年子女。 -/
  spouseOrMinorChildLivingWithAdminTechnicalStaff : FactStatus
  /-- 身为中国公民或者在中国永久居留的外国人。 -/
  chineseCitizenOrPermanentlyResidentForeigner : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art21AdminTechnicalFamily :
    LegalModel (AdminTechnicalFamilyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_019", "1990-10-30"⟩ 21 "1"
       "与领事官员、领馆行政技术人员、领馆服务人员共同生活的配偶及未成年子女，分别享有领事官员、领馆行政技术人员、领馆服务人员根据本条例第七条、第十七条、第十八条、第十九条的规定所享有的特权与豁免，但身为中国公民或者在中国永久居留的外国人除外。"
     methods := [.literal]
     conclusion := "与领馆行政技术人员共同生活的配偶及未成年子女 ∧ 非中国公民或境内永久居留外国人的，享有行政技术人员依第7、17、18、19条特权豁免，第21条该项要求成立；否则不成立。"
     scopeNote := "只核第21条行政技术人员家属一项：共同生活、未成年及除外身份的认定由外部事实或有权解释核定。"
     externalFacts := ["是否与领馆行政技术人员共同生活的配偶及未成年子女，是否身为中国公民或者在中国永久居留的外国人。"] },
   fun f =>
     f.spouseOrMinorChildLivingWithAdminTechnicalStaff.and
       f.chineseCitizenOrPermanentlyResidentForeigner.not⟩

theorem art21_admin_technical_family_iff (f : AdminTechnicalFamilyFacts) :
    art21AdminTechnicalFamily.expected f = .established ↔
      (f.spouseOrMinorChildLivingWithAdminTechnicalStaff = .established ∧
        f.chineseCitizenOrPermanentlyResidentForeigner = .negated) := by
  unfold art21AdminTechnicalFamily
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art21_admin_technical_family_negated_iff (f : AdminTechnicalFamilyFacts) :
    art21AdminTechnicalFamily.expected f = .negated ↔
      (f.spouseOrMinorChildLivingWithAdminTechnicalStaff = .negated ∨
        f.chineseCitizenOrPermanentlyResidentForeigner = .established) := by
  unfold art21AdminTechnicalFamily
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art21_admin_technical_family_edges :
    art21AdminTechnicalFamily.expected ⟨.established, .negated⟩ = .established ∧
    art21AdminTechnicalFamily.expected ⟨.established, .established⟩ = .negated ∧
    art21AdminTechnicalFamily.expected ⟨.negated, .negated⟩ = .negated ∧
    art21AdminTechnicalFamily.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure ServiceStaffFamilyFacts where
  /-- 与领馆服务人员共同生活的配偶及未成年子女。 -/
  spouseOrMinorChildLivingWithServiceStaff : FactStatus
  /-- 身为中国公民或者在中国永久居留的外国人。 -/
  chineseCitizenOrPermanentlyResidentForeigner : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art21ServiceStaffFamily :
    LegalModel (ServiceStaffFamilyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_019", "1990-10-30"⟩ 21 "1"
       "与领事官员、领馆行政技术人员、领馆服务人员共同生活的配偶及未成年子女，分别享有领事官员、领馆行政技术人员、领馆服务人员根据本条例第七条、第十七条、第十八条、第十九条的规定所享有的特权与豁免，但身为中国公民或者在中国永久居留的外国人除外。"
     methods := [.literal]
     conclusion := "与领馆服务人员共同生活的配偶及未成年子女 ∧ 非中国公民或境内永久居留外国人的，享有服务人员依第7、17、18、19条特权豁免，第21条该项要求成立；否则不成立。"
     scopeNote := "只核第21条服务人员家属一项：共同生活、未成年及除外身份的认定由外部事实或有权解释核定。"
     externalFacts := ["是否与领馆服务人员共同生活的配偶及未成年子女，是否身为中国公民或者在中国永久居留的外国人。"] },
   fun f =>
     f.spouseOrMinorChildLivingWithServiceStaff.and
       f.chineseCitizenOrPermanentlyResidentForeigner.not⟩

theorem art21_service_staff_family_iff (f : ServiceStaffFamilyFacts) :
    art21ServiceStaffFamily.expected f = .established ↔
      (f.spouseOrMinorChildLivingWithServiceStaff = .established ∧
        f.chineseCitizenOrPermanentlyResidentForeigner = .negated) := by
  unfold art21ServiceStaffFamily
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art21_service_staff_family_negated_iff (f : ServiceStaffFamilyFacts) :
    art21ServiceStaffFamily.expected f = .negated ↔
      (f.spouseOrMinorChildLivingWithServiceStaff = .negated ∨
        f.chineseCitizenOrPermanentlyResidentForeigner = .established) := by
  unfold art21ServiceStaffFamily
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art21_service_staff_family_edges :
    art21ServiceStaffFamily.expected ⟨.established, .negated⟩ = .established ∧
    art21ServiceStaffFamily.expected ⟨.established, .established⟩ = .negated ∧
    art21ServiceStaffFamily.expected ⟨.negated, .negated⟩ = .negated ∧
    art21ServiceStaffFamily.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art21OfficerFamily.reading.source.provision.article.base,
        art21OfficerFamily.reading.source.provision.paragraph),
     (art21AdminTechnicalFamily.reading.source.provision.article.base,
        art21AdminTechnicalFamily.reading.source.provision.paragraph),
     (art21ServiceStaffFamily.reading.source.provision.article.base,
        art21ServiceStaffFamily.reading.source.provision.paragraph)] =
      [(21, "1"), (21, "1"), (21, "1")] := rfl

end CnLaw.Semantics.Constitutional.ConsularPrivileges.FamilyMembers
