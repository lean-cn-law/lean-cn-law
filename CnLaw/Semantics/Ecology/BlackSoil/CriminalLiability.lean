import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国黑土地保护法》第三十六条：构成犯罪追究刑事责任

现行《中华人民共和国黑土地保护法》（`cn_07_021`，2022-06-24 通过，2022-08-01 施行）第三十六条：

违反本法规定，构成犯罪的，依法追究刑事责任。

本模块采用强克莱尼条件规范模型（`condition.not.or consequence`）核验第36条：违反本法规定且构成犯罪的，依法追究刑事责任。
本模块不认定立法缺陷；违反本法、犯罪构成及刑事责任，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.BlackSoil.CriminalLiability

open CnLaw CnLaw.Organization

@[legal_model] structure Art36Facts where
  /-- 违反本法规定。 -/
  violatesThisLaw : FactStatus
  /-- 构成犯罪。 -/
  constitutesCrime : FactStatus
  /-- 依法追究刑事责任。 -/
  criminalLiabilityPursuedAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art36 :
    LegalModel (Art36Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_021", "2022-06-24"⟩ 36 "1"
       "违反本法规定，构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "违反本法规定 ∧ 构成犯罪的，依法追究刑事责任；任一前提不成立视为未触发。"
     scopeNote := "只核第36条条件性刑事责任：违反本法、犯罪构成及刑事责任的认定由外部事实或有权解释核定；任一前提不成立时不触发本款刑事责任。"
     externalFacts := ["是否违反本法规定", "是否构成犯罪", "是否依法追究刑事责任"] },
   fun f =>
     (f.violatesThisLaw.and
        f.constitutesCrime).not.or
        f.criminalLiabilityPursuedAccordingToLaw⟩

theorem art36_iff (f : Art36Facts) :
    art36.expected f = .established ↔
      ((f.violatesThisLaw = .negated ∨ f.constitutesCrime = .negated) ∨
        f.criminalLiabilityPursuedAccordingToLaw = .established) := by
  unfold art36
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem art36_negated_iff (f : Art36Facts) :
    art36.expected f = .negated ↔
      (f.violatesThisLaw = .established ∧
        f.constitutesCrime = .established ∧
        f.criminalLiabilityPursuedAccordingToLaw = .negated) := by
  unfold art36
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]
  grind

theorem art36_edges :
    art36.expected ⟨.negated, .negated, .negated⟩ = .established ∧
    art36.expected ⟨.established, .established, .established⟩ = .established ∧
    art36.expected ⟨.negated, .established, .negated⟩ = .established ∧
    art36.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art36.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art36.expected ⟨.undetermined, .established, .negated⟩ = .undetermined ∧
    art36.expected ⟨.established, .undetermined, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    (art36.reading.source.provision.article.base,
      art36.reading.source.provision.paragraph) = (36, "1") := rfl

end CnLaw.Semantics.BlackSoil.CriminalLiability
