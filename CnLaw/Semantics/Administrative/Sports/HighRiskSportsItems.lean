import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第一百零五条：高危险性体育项目经营

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第一百零五条：

经营高危险性体育项目，应当符合下列条件，并向县级以上地方人民政府体育行政部门提出申请：
（一）相关体育设施符合国家标准；
（二）具有达到规定数量的取得相应国家职业资格证书或者职业技能等级证书的社会体育指导人员和救助人员；
（三）具有相应的安全保障、应急救援制度和措施。

县级以上地方人民政府体育行政部门应当自收到申请之日起三十日内进行实地核查，并作出批准或者不予批准的决定。予以批准的，应当发给许可证；不予批准的，应当书面通知申请人并说明理由。

国务院体育行政部门会同有关部门制定、调整高危险性体育项目目录并予以公布。

本模块核验第105条：经营高危险性体育项目符合三项条件并向体育行政部门申请 ∧ 三十日内实地核查并决定 ∧ 批准发证或不批准书面通知说明理由 ∧ 制定调整并公布高危项目目录 → 第105条要求成立。
各项条件的认定，不在本模型。
-/

namespace CnLaw.Semantics.Administrative.Sports.HighRiskSportsItems

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 105, "1"⟩
  quotation := "经营高危险性体育项目，应当符合下列条件，并向县级以上地方人民政府体育行政部门提出申请：\n（一）相关体育设施符合国家标准；\n（二）具有达到规定数量的取得相应国家职业资格证书或者职业技能等级证书的社会体育指导人员和救助人员；\n（三）具有相应的安全保障、应急救援制度和措施。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 105, "2"⟩
  quotation := "县级以上地方人民政府体育行政部门应当自收到申请之日起三十日内进行实地核查，并作出批准或者不予批准的决定。予以批准的，应当发给许可证；不予批准的，应当书面通知申请人并说明理由。"

@[legal_source] def paragraph3Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 105, "3"⟩
  quotation := "国务院体育行政部门会同有关部门制定、调整高危险性体育项目目录并予以公布。"

@[legal_model] structure HighRiskSportsItemsFacts where
  /-- 相关体育设施符合国家标准。 -/
  facilitiesMeetNationalStandards : FactStatus
  /-- 具有达到规定数量的取得相应国家职业资格证书或者职业技能等级证书的社会体育指导人员和救助人员。 -/
  hasRequiredNumberCertifiedGuidesAndRescuers : FactStatus
  /-- 具有相应的安全保障、应急救援制度和措施。 -/
  hasSafetyGuaranteeAndEmergencyRescueSystemsAndMeasures : FactStatus
  /-- 向县级以上地方人民政府体育行政部门提出申请。 -/
  appliesToCountyLevelSportsDept : FactStatus
  /-- 自收到申请之日起三十日内进行实地核查并作出批准或者不予批准决定。 -/
  onSiteVerificationAndDecisionWithinThirtyDays : FactStatus
  /-- 予以批准发给许可证；不予批准书面通知申请人并说明理由。 -/
  approvalIssuesLicenseOrWrittenDenialWithReasons : FactStatus
  /-- 国务院体育行政部门会同有关部门制定、调整高危险性体育项目目录并予以公布。 -/
  stateCouncilSportsDeptFormulatesAdjustsAndPublishesCatalog : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art105HighRiskSportsItems :
    LegalModel (HighRiskSportsItemsFacts → FactStatus) :=
  ⟨{ source := paragraph1Text
     methods := [.literal]
     supporting := [⟨paragraph2Text, .relatedProvision, "第二款规定县级以上地方人民政府体育行政部门应当自收到申请之日起三十日内进行实地核查并作出决定，批准的发证、不批准的书面通知并说明理由。"⟩,
       ⟨paragraph3Text, .relatedProvision, "第三款规定国务院体育行政部门会同有关部门制定、调整高危险性体育项目目录并予以公布。"⟩]
     conclusion := "设施符合国家标准 ∧ 有规定数量持证社会体育指导人员和救助人员 ∧ 有安全保障、应急救援制度和措施 ∧ 向体育行政部门申请 ∧ 三十日内实地核查并决定 ∧ 批准发证或不予批准书面通知说明理由 ∧ 国务院体育行政部门会同有关部门制定调整并公布目录的，第105条要求成立；七要件之一不成立的不成立。"
     scopeNote := "只核第105条七要件：高危项目条件、申请、三十日时限、决定与目录的认定由外部事实或有权解释核定。"
     externalFacts := ["体育设施是否符合国家标准，是否有规定数量持证指导人员和救助人员，是否有安全保障应急救援制度和措施，是否向县级以上地方人民政府体育行政部门提出申请，是否自收到申请之日起三十日内实地核查并作出决定，是否批准发证或不予批准书面通知说明理由，是否国务院体育行政部门会同有关部门制定、调整并公布目录。"] },
   fun f =>
     ((((((f.facilitiesMeetNationalStandards.and
        f.hasRequiredNumberCertifiedGuidesAndRescuers).and
        f.hasSafetyGuaranteeAndEmergencyRescueSystemsAndMeasures).and
        f.appliesToCountyLevelSportsDept).and
        f.onSiteVerificationAndDecisionWithinThirtyDays).and
        f.approvalIssuesLicenseOrWrittenDenialWithReasons).and
        f.stateCouncilSportsDeptFormulatesAdjustsAndPublishesCatalog)⟩

theorem art105_high_risk_sports_items_iff (f : HighRiskSportsItemsFacts) :
    art105HighRiskSportsItems.expected f = .established ↔
      (f.facilitiesMeetNationalStandards = .established ∧
        f.hasRequiredNumberCertifiedGuidesAndRescuers = .established ∧
        f.hasSafetyGuaranteeAndEmergencyRescueSystemsAndMeasures = .established ∧
        f.appliesToCountyLevelSportsDept = .established ∧
        f.onSiteVerificationAndDecisionWithinThirtyDays = .established ∧
        f.approvalIssuesLicenseOrWrittenDenialWithReasons = .established ∧
        f.stateCouncilSportsDeptFormulatesAdjustsAndPublishesCatalog = .established) := by
  unfold art105HighRiskSportsItems
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art105_high_risk_sports_items_negated_iff (f : HighRiskSportsItemsFacts) :
    art105HighRiskSportsItems.expected f = .negated ↔
      (f.facilitiesMeetNationalStandards = .negated ∨
        f.hasRequiredNumberCertifiedGuidesAndRescuers = .negated ∨
        f.hasSafetyGuaranteeAndEmergencyRescueSystemsAndMeasures = .negated ∨
        f.appliesToCountyLevelSportsDept = .negated ∨
        f.onSiteVerificationAndDecisionWithinThirtyDays = .negated ∨
        f.approvalIssuesLicenseOrWrittenDenialWithReasons = .negated ∨
        f.stateCouncilSportsDeptFormulatesAdjustsAndPublishesCatalog = .negated) := by
  unfold art105HighRiskSportsItems
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art105_high_risk_sports_items_edges :
    art105HighRiskSportsItems.expected ⟨.established, .established, .established, .established, .established, .established, .established⟩ = .established ∧
    art105HighRiskSportsItems.expected ⟨.negated, .established, .established, .established, .established, .established, .established⟩ = .negated ∧
    art105HighRiskSportsItems.expected ⟨.established, .negated, .established, .established, .established, .established, .established⟩ = .negated ∧
    art105HighRiskSportsItems.expected ⟨.established, .established, .negated, .established, .established, .established, .established⟩ = .negated ∧
    art105HighRiskSportsItems.expected ⟨.established, .established, .established, .negated, .established, .established, .established⟩ = .negated ∧
    art105HighRiskSportsItems.expected ⟨.established, .established, .established, .established, .negated, .established, .established⟩ = .negated ∧
    art105HighRiskSportsItems.expected ⟨.established, .established, .established, .established, .established, .negated, .established⟩ = .negated ∧
    art105HighRiskSportsItems.expected ⟨.established, .established, .established, .established, .established, .established, .negated⟩ = .negated ∧
    art105HighRiskSportsItems.expected ⟨.undetermined, .established, .established, .established, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_auxiliary "pins supporting provision articles and paragraphs"]
theorem art105_supporting_provisions :
    (paragraph2Text.provision.article.base = 105 ∧ paragraph2Text.provision.paragraph = "2") ∧
    (paragraph3Text.provision.article.base = 105 ∧ paragraph3Text.provision.paragraph = "3") := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art105HighRiskSportsItems.reading.source.provision.article.base,
        art105HighRiskSportsItems.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(105, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.HighRiskSportsItems
