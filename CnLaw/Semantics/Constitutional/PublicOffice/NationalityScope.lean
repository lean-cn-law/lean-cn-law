import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国国籍法》第一条：适用范围

现行《中华人民共和国国籍法》（`cn_02_005`，1980-09-10 公布施行）第一条：

中华人民共和国国籍的取得、丧失和恢复，都适用本法。

本模块核验第1条：国籍的取得适用本法 ∧ 丧失适用本法 ∧ 恢复适用本法 → 第1条要求成立。
取得、丧失与恢复的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.PublicOffice.NationalityScope

open CnLaw CnLaw.Organization

@[legal_model] structure NationalityScopeFacts where
  /-- 国籍的取得适用本法。 -/
  acquisitionGovernedByThisLaw : FactStatus
  /-- 国籍的丧失适用本法。 -/
  lossGovernedByThisLaw : FactStatus
  /-- 国籍的恢复适用本法。 -/
  restorationGovernedByThisLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art1NationalityScope :
    LegalModel (NationalityScopeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_005", "1980-09-10"⟩ 1 "1"
       "中华人民共和国国籍的取得、丧失和恢复，都适用本法。"
     methods := [.literal]
     conclusion := "国籍取得、丧失与恢复均适用本法的，第1条要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第1条三要件：国籍取得、丧失与恢复适用范围的认定由外部事实或有权解释核定。"
     externalFacts := ["国籍的取得是否适用本法，国籍的丧失是否适用本法，国籍的恢复是否适用本法。"] },
   fun f =>
     (f.acquisitionGovernedByThisLaw.and
        f.lossGovernedByThisLaw).and
        f.restorationGovernedByThisLaw⟩

theorem art1_nationality_scope_iff (f : NationalityScopeFacts) :
    art1NationalityScope.expected f = .established ↔
      (f.acquisitionGovernedByThisLaw = .established ∧
        f.lossGovernedByThisLaw = .established ∧
        f.restorationGovernedByThisLaw = .established) := by
  unfold art1NationalityScope
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art1_nationality_scope_negated_iff (f : NationalityScopeFacts) :
    art1NationalityScope.expected f = .negated ↔
      (f.acquisitionGovernedByThisLaw = .negated ∨
        f.lossGovernedByThisLaw = .negated ∨
        f.restorationGovernedByThisLaw = .negated) := by
  unfold art1NationalityScope
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art1_nationality_scope_edges :
    art1NationalityScope.expected ⟨.established, .established, .established⟩ = .established ∧
    art1NationalityScope.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art1NationalityScope.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art1NationalityScope.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art1NationalityScope.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art1NationalityScope.reading.source.provision.article.base,
        art1NationalityScope.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(1, "1")] := rfl

end CnLaw.Semantics.Constitutional.PublicOffice.NationalityScope
