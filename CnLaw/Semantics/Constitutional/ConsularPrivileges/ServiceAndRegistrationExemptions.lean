import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国领事特权与豁免条例》第十八条：劳务军事义务免除与外国人登记居留许可义务免除

现行《中华人民共和国领事特权与豁免条例》（`cn_02_019`，1990-10-30 通过并施行）第十八条：

领馆成员免除一切个人和公共劳务以及军事义务。

领事官员和领馆行政技术人员免除中国法律、法规关于外国人登记和居留许可所规定的义务。

本模块分款核验第18条：
- 第1款：领馆成员免除一切个人和公共劳务以及军事义务 → 第1款要求成立。
- 第2款：领事官员和领馆行政技术人员免除中国法律法规关于外国人登记和居留许可所规定义务 → 第2款要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.ConsularPrivileges.ServiceAndRegistrationExemptions

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_019", "1990-10-30", 18, "1"⟩
  quotation := "领馆成员免除一切个人和公共劳务以及军事义务。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_019", "1990-10-30", 18, "2"⟩
  quotation := "领事官员和领馆行政技术人员免除中国法律、法规关于外国人登记和居留许可所规定的义务。"

@[legal_model] structure ServiceMilitaryFacts where
  /-- 领馆成员免除一切个人和公共劳务以及军事义务。 -/
  consularMembersExemptFromPersonalPublicServicesAndMilitaryObligations : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art18ServiceMilitaryExemption :
    LegalModel (ServiceMilitaryFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "领馆成员免除一切个人和公共劳务以及军事义务的，第18条第1款要求成立；否则不成立。"
     scopeNote := "只核第18条第1款：领馆成员范围及劳务军事义务免除的认定由外部事实或有权解释核定。"
     externalFacts := ["领馆成员是否免除一切个人和公共劳务以及军事义务。"] },
   fun f => f.consularMembersExemptFromPersonalPublicServicesAndMilitaryObligations⟩

theorem art18_service_military_exemption_iff (f : ServiceMilitaryFacts) :
    art18ServiceMilitaryExemption.expected f = .established ↔
      f.consularMembersExemptFromPersonalPublicServicesAndMilitaryObligations = .established := by
  unfold art18ServiceMilitaryExemption
  rfl

theorem art18_service_military_exemption_negated_iff (f : ServiceMilitaryFacts) :
    art18ServiceMilitaryExemption.expected f = .negated ↔
      f.consularMembersExemptFromPersonalPublicServicesAndMilitaryObligations = .negated := by
  unfold art18ServiceMilitaryExemption
  rfl

theorem art18_service_military_exemption_edges :
    art18ServiceMilitaryExemption.expected ⟨.established⟩ = .established ∧
    art18ServiceMilitaryExemption.expected ⟨.negated⟩ = .negated ∧
    art18ServiceMilitaryExemption.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure RegistrationExemptionFacts where
  /-- 领事官员和领馆行政技术人员免除中国法律法规关于外国人登记和居留许可所规定的义务。 -/
  officersAndAdminTechnicalStaffExemptFromRegistrationAndResidencePermitObligations : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art18RegistrationExemption :
    LegalModel (RegistrationExemptionFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "领事官员和领馆行政技术人员免除中国法律法规关于外国人登记和居留许可所规定义务的，第18条第2款要求成立；否则不成立。"
     scopeNote := "只核第18条第2款：领事官员与行政技术人员范围及外国人登记居留许可义务免除的认定由外部事实或有权解释核定。"
     externalFacts := ["领事官员和领馆行政技术人员是否免除中国法律、法规关于外国人登记和居留许可所规定的义务。"] },
   fun f => f.officersAndAdminTechnicalStaffExemptFromRegistrationAndResidencePermitObligations⟩

theorem art18_registration_exemption_iff (f : RegistrationExemptionFacts) :
    art18RegistrationExemption.expected f = .established ↔
      f.officersAndAdminTechnicalStaffExemptFromRegistrationAndResidencePermitObligations = .established := by
  unfold art18RegistrationExemption
  rfl

theorem art18_registration_exemption_negated_iff (f : RegistrationExemptionFacts) :
    art18RegistrationExemption.expected f = .negated ↔
      f.officersAndAdminTechnicalStaffExemptFromRegistrationAndResidencePermitObligations = .negated := by
  unfold art18RegistrationExemption
  rfl

theorem art18_registration_exemption_edges :
    art18RegistrationExemption.expected ⟨.established⟩ = .established ∧
    art18RegistrationExemption.expected ⟨.negated⟩ = .negated ∧
    art18RegistrationExemption.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art18ServiceMilitaryExemption.reading.source.provision.article.base,
        art18ServiceMilitaryExemption.reading.source.provision.paragraph),
     (art18RegistrationExemption.reading.source.provision.article.base,
        art18RegistrationExemption.reading.source.provision.paragraph)] =
      [(18, "1"), (18, "2")] := rfl

end CnLaw.Semantics.Constitutional.ConsularPrivileges.ServiceAndRegistrationExemptions
