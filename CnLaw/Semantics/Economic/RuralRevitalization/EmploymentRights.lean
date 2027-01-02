import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国乡村振兴促进法》第五十七条：鼓励进城务工与平等就业保障

现行《中华人民共和国乡村振兴促进法》（`cn_05_060`，2021-04-29 通过，2021-06-01 施行）第五十七条：

各级人民政府及其有关部门应当采取措施鼓励农民进城务工，全面落实城乡劳动者平等就业、同工同酬，依法保障农民工工资支付和社会保障权益。

本模块核验第57条四项并列要求：鼓励农民进城务工、全面落实城乡劳动者平等就业和同工同酬、依法保障农民工工资支付、依法保障农民工社会保障权益。
本模块不认定立法缺陷；各项要求是否履行，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.RuralRevitalization.EmploymentRights

open CnLaw CnLaw.Organization

@[legal_model] structure Art57Facts where
  /-- 采取措施鼓励农民进城务工。 -/
  takesMeasuresToEncourageFarmersToWorkInCities : FactStatus
  /-- 全面落实城乡劳动者平等就业、同工同酬。 -/
  fullyImplementsEqualEmploymentAndEqualPayForEqualWorkBetweenUrbanAndRuralWorkers : FactStatus
  /-- 依法保障农民工工资支付。 -/
  safeguardsMigrantWorkersWagePaymentAccordingToLaw : FactStatus
  /-- 依法保障农民工社会保障权益。 -/
  safeguardsMigrantWorkersSocialSecurityRightsAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art57 :
    LegalModel (Art57Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_060", "2021-04-29"⟩ 57 "1"
       "各级人民政府及其有关部门应当采取措施鼓励农民进城务工，全面落实城乡劳动者平等就业、同工同酬，依法保障农民工工资支付和社会保障权益。"
     methods := [.literal]
     conclusion := "第57条四项要求全部成立的，第57条要求成立；任一项不成立的不成立。"
     scopeNote := "只核第57条四项要求：进城务工鼓励、平等就业同工同酬、工资支付保障及社会保障权益保障的认定由外部事实或有权解释核定；“各级人民政府及其有关部门”为责任主体，不另作主体类型门控。"
     externalFacts := ["是否采取措施鼓励农民进城务工", "是否全面落实城乡劳动者平等就业、同工同酬", "是否依法保障农民工工资支付", "是否依法保障农民工社会保障权益"] },
   fun f =>
     (f.takesMeasuresToEncourageFarmersToWorkInCities.and
        f.fullyImplementsEqualEmploymentAndEqualPayForEqualWorkBetweenUrbanAndRuralWorkers).and
        (f.safeguardsMigrantWorkersWagePaymentAccordingToLaw.and
          f.safeguardsMigrantWorkersSocialSecurityRightsAccordingToLaw)⟩

theorem art57_iff (f : Art57Facts) :
    art57.expected f = .established ↔
      (f.takesMeasuresToEncourageFarmersToWorkInCities = .established ∧
        f.fullyImplementsEqualEmploymentAndEqualPayForEqualWorkBetweenUrbanAndRuralWorkers = .established ∧
        f.safeguardsMigrantWorkersWagePaymentAccordingToLaw = .established ∧
        f.safeguardsMigrantWorkersSocialSecurityRightsAccordingToLaw = .established) := by
  unfold art57
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art57_negated_iff (f : Art57Facts) :
    art57.expected f = .negated ↔
      (f.takesMeasuresToEncourageFarmersToWorkInCities = .negated ∨
        f.fullyImplementsEqualEmploymentAndEqualPayForEqualWorkBetweenUrbanAndRuralWorkers = .negated ∨
        f.safeguardsMigrantWorkersWagePaymentAccordingToLaw = .negated ∨
        f.safeguardsMigrantWorkersSocialSecurityRightsAccordingToLaw = .negated) := by
  unfold art57
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art57_edges :
    art57.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art57.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art57.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art57.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art57.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art57.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    (art57.reading.source.provision.article.base,
      art57.reading.source.provision.paragraph) = (57, "1") := rfl

end CnLaw.Semantics.Economic.RuralRevitalization.EmploymentRights
