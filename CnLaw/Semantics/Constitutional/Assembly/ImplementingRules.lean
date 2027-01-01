import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国集会游行示威法》第三十五条：实施条例与实施办法的制定

现行《中华人民共和国集会游行示威法》（`cn_02_015`，2009-08-27 修正并施行）第三十五条：

国务院公安部门可以根据本法制定实施条例，报国务院批准施行。

省、自治区、直辖市的人民代表大会常务委员会可以根据本法制定实施办法。

本模块分款核验第35条：
- 第1款：国务院公安部门制定实施条例 ∧ 报国务院批准施行 → 第1款要求成立。
- 第2款：省、自治区、直辖市人民代表大会常务委员会制定实施办法 → 第2款要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.Assembly.ImplementingRules

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_015", "2009-08-27", 35, "1"⟩
  quotation := "国务院公安部门可以根据本法制定实施条例，报国务院批准施行。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_015", "2009-08-27", 35, "2"⟩
  quotation := "省、自治区、直辖市的人民代表大会常务委员会可以根据本法制定实施办法。"

@[legal_model] structure StateCouncilPublicSecurityRulesFacts where
  /-- 国务院公安部门根据本法制定实施条例。 -/
  publicSecurityDepartmentFormulatesRules : FactStatus
  /-- 报国务院批准施行。 -/
  submittedToStateCouncilForApproval : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art35StateCouncilPublicSecurityRules :
    LegalModel (StateCouncilPublicSecurityRulesFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "国务院公安部门制定实施条例 ∧ 报国务院批准施行的，第35条第1款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第35条第1款两要件：国务院公安部门制定实施条例与报国务院批准施行的认定由外部事实或有权解释核定；“可以制定”为裁量性规范，由输入事实标明是否制定。"
     externalFacts := ["国务院公安部门是否根据本法制定实施条例，是否报国务院批准施行。"] },
   fun f =>
     f.publicSecurityDepartmentFormulatesRules.and
       f.submittedToStateCouncilForApproval⟩

theorem art35_state_council_public_security_rules_iff (f : StateCouncilPublicSecurityRulesFacts) :
    art35StateCouncilPublicSecurityRules.expected f = .established ↔
      (f.publicSecurityDepartmentFormulatesRules = .established ∧
        f.submittedToStateCouncilForApproval = .established) := by
  unfold art35StateCouncilPublicSecurityRules
  simp only [FactStatus.and_eq_established_iff]

theorem art35_state_council_public_security_rules_negated_iff (f : StateCouncilPublicSecurityRulesFacts) :
    art35StateCouncilPublicSecurityRules.expected f = .negated ↔
      (f.publicSecurityDepartmentFormulatesRules = .negated ∨
        f.submittedToStateCouncilForApproval = .negated) := by
  unfold art35StateCouncilPublicSecurityRules
  simp only [FactStatus.and_eq_negated_iff]

theorem art35_state_council_public_security_rules_edges :
    art35StateCouncilPublicSecurityRules.expected ⟨.established, .established⟩ = .established ∧
    art35StateCouncilPublicSecurityRules.expected ⟨.negated, .established⟩ = .negated ∧
    art35StateCouncilPublicSecurityRules.expected ⟨.established, .negated⟩ = .negated ∧
    art35StateCouncilPublicSecurityRules.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure ProvincialMeasuresFacts where
  /-- 省、自治区、直辖市的人民代表大会常务委员会根据本法制定实施办法。 -/
  provincialStandingCommitteeFormulatesMeasures : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art35ProvincialMeasures :
    LegalModel (ProvincialMeasuresFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "省、自治区、直辖市人民代表大会常务委员会制定实施办法的，第35条第2款要求成立；否则不成立。"
     scopeNote := "只核第35条第2款：省级人大常委会制定实施办法的认定由外部事实或有权解释核定；“可以制定”为裁量性规范，由输入事实标明是否制定。"
     externalFacts := ["省、自治区、直辖市的人民代表大会常务委员会是否根据本法制定实施办法。"] },
   fun f => f.provincialStandingCommitteeFormulatesMeasures⟩

theorem art35_provincial_measures_iff (f : ProvincialMeasuresFacts) :
    art35ProvincialMeasures.expected f = .established ↔
      f.provincialStandingCommitteeFormulatesMeasures = .established := by
  unfold art35ProvincialMeasures
  rfl

theorem art35_provincial_measures_negated_iff (f : ProvincialMeasuresFacts) :
    art35ProvincialMeasures.expected f = .negated ↔
      f.provincialStandingCommitteeFormulatesMeasures = .negated := by
  unfold art35ProvincialMeasures
  rfl

theorem art35_provincial_measures_edges :
    art35ProvincialMeasures.expected ⟨.established⟩ = .established ∧
    art35ProvincialMeasures.expected ⟨.negated⟩ = .negated ∧
    art35ProvincialMeasures.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art35StateCouncilPublicSecurityRules.reading.source.provision.article.base,
        art35StateCouncilPublicSecurityRules.reading.source.provision.paragraph),
     (art35ProvincialMeasures.reading.source.provision.article.base,
        art35ProvincialMeasures.reading.source.provision.paragraph)] =
      [(35, "1"), (35, "2")] := rfl

end CnLaw.Semantics.Constitutional.Assembly.ImplementingRules
