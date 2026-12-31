import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第一百条：体育仲裁特别程序

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第一百条：

需要即时处理的体育赛事活动纠纷，适用体育仲裁特别程序。

特别程序由体育仲裁规则规定。

本模块核验第100条：需要即时处理的体育赛事活动纠纷适用体育仲裁特别程序 ∧ 特别程序由体育仲裁规则规定 → 第100条要求成立。
特别程序适用与内容认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.SpecialArbitrationProcedure

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 100, "1"⟩
  quotation := "需要即时处理的体育赛事活动纠纷，适用体育仲裁特别程序。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 100, "2"⟩
  quotation := "特别程序由体育仲裁规则规定。"

@[legal_model] structure SpecialArbitrationProcedureFacts where
  /-- 需要即时处理的体育赛事活动纠纷适用体育仲裁特别程序。 -/
  urgentSportsEventDisputesApplySpecialProcedure : FactStatus
  /-- 特别程序由体育仲裁规则规定。 -/
  specialProcedurePrescribedByRules : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art100SpecialArbitrationProcedure :
    LegalModel (SpecialArbitrationProcedureFacts → FactStatus) :=
  ⟨{ source := paragraph1Text
     methods := [.literal]
     supporting := [⟨paragraph2Text, .relatedProvision, "第二款规定特别程序由体育仲裁规则规定。"⟩]
     conclusion := "需要即时处理的体育赛事活动纠纷适用体育仲裁特别程序 ∧ 特别程序由体育仲裁规则规定的，第100条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第100条两要件：即时处理纠纷与特别程序的认定由外部事实或有权解释核定。"
     externalFacts := ["是否属于需要即时处理的体育赛事活动纠纷并适用体育仲裁特别程序，是否特别程序由体育仲裁规则规定。"] },
   fun f =>
     f.urgentSportsEventDisputesApplySpecialProcedure.and
       f.specialProcedurePrescribedByRules⟩

theorem art100_special_arbitration_procedure_iff (f : SpecialArbitrationProcedureFacts) :
    art100SpecialArbitrationProcedure.expected f = .established ↔
      (f.urgentSportsEventDisputesApplySpecialProcedure = .established ∧
        f.specialProcedurePrescribedByRules = .established) := by
  unfold art100SpecialArbitrationProcedure
  simp only [FactStatus.and_eq_established_iff]

theorem art100_special_arbitration_procedure_negated_iff (f : SpecialArbitrationProcedureFacts) :
    art100SpecialArbitrationProcedure.expected f = .negated ↔
      (f.urgentSportsEventDisputesApplySpecialProcedure = .negated ∨
        f.specialProcedurePrescribedByRules = .negated) := by
  unfold art100SpecialArbitrationProcedure
  simp only [FactStatus.and_eq_negated_iff]

theorem art100_special_arbitration_procedure_edges :
    art100SpecialArbitrationProcedure.expected ⟨.established, .established⟩ = .established ∧
    art100SpecialArbitrationProcedure.expected ⟨.negated, .established⟩ = .negated ∧
    art100SpecialArbitrationProcedure.expected ⟨.established, .negated⟩ = .negated ∧
    art100SpecialArbitrationProcedure.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_auxiliary "pins supporting provision article and paragraph"]
theorem art100_supporting_provision :
    paragraph2Text.provision.article.base = 100 ∧
      paragraph2Text.provision.paragraph = "2" := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art100SpecialArbitrationProcedure.reading.source.provision.article.base,
        art100SpecialArbitrationProcedure.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(100, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.SpecialArbitrationProcedure
