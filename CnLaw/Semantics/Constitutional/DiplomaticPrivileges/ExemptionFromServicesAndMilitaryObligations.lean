import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国外交特权与豁免条例》第十七条：免除个人和公共劳务以及军事义务

现行《中华人民共和国外交特权与豁免条例》（`cn_02_011`，1986-09-05 通过并施行）第十七条：

外交代表免除一切个人和公共劳务以及军事义务。

本模块核验第17条：外交代表免除一切个人和公共劳务以及军事义务 → 第17条要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.DiplomaticPrivileges.ExemptionFromServicesAndMilitaryObligations

open CnLaw CnLaw.Organization

@[legal_model] structure ServiceMilitaryExemptionFacts where
  /-- 外交代表免除一切个人和公共劳务以及军事义务。 -/
  diplomaticAgentsExemptFromPersonalPublicServicesAndMilitaryObligations : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art17ServiceMilitaryExemption :
    LegalModel (ServiceMilitaryExemptionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_011", "1986-09-05"⟩ 17 "1"
       "外交代表免除一切个人和公共劳务以及军事义务。"
     methods := [.literal]
     conclusion := "外交代表免除一切个人和公共劳务以及军事义务的，第17条要求成立；否则不成立。"
     scopeNote := "只核第17条：外交代表身份及免除个人公共劳务和军事义务的认定由外部事实或有权解释核定。"
     externalFacts := ["外交代表是否免除一切个人和公共劳务以及军事义务。"] },
   fun f => f.diplomaticAgentsExemptFromPersonalPublicServicesAndMilitaryObligations⟩

theorem art17_service_military_exemption_iff (f : ServiceMilitaryExemptionFacts) :
    art17ServiceMilitaryExemption.expected f = .established ↔
      f.diplomaticAgentsExemptFromPersonalPublicServicesAndMilitaryObligations = .established := by
  unfold art17ServiceMilitaryExemption
  rfl

theorem art17_service_military_exemption_negated_iff (f : ServiceMilitaryExemptionFacts) :
    art17ServiceMilitaryExemption.expected f = .negated ↔
      f.diplomaticAgentsExemptFromPersonalPublicServicesAndMilitaryObligations = .negated := by
  unfold art17ServiceMilitaryExemption
  rfl

theorem art17_service_military_exemption_edges :
    art17ServiceMilitaryExemption.expected ⟨.established⟩ = .established ∧
    art17ServiceMilitaryExemption.expected ⟨.negated⟩ = .negated ∧
    art17ServiceMilitaryExemption.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art17ServiceMilitaryExemption.reading.source.provision.article.base,
        art17ServiceMilitaryExemption.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(17, "1")] := rfl

end CnLaw.Semantics.Constitutional.DiplomaticPrivileges.ExemptionFromServicesAndMilitaryObligations
