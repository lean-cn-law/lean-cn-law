import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国国籍法》第十七条：公布前取得或丧失国籍继续有效

现行《中华人民共和国国籍法》（`cn_02_005`，1980-09-10 公布施行）第十七条：

本法公布前，已经取得中国国籍的或已经丧失中国国籍的，继续有效。

本模块核验第17条：本法公布前已经取得中国国籍或已经丧失中国国籍 ∧ 继续有效 → 第17条要求成立。
公布前取得或丧失的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.PublicOffice.NationalityTransitionalValidity

open CnLaw CnLaw.Organization

@[legal_model] structure NationalityTransitionalValidityFacts where
  /-- 本法公布前已经取得中国国籍的或已经丧失中国国籍的。 -/
  acquiredOrLostChineseNationalityBeforePromulgation : FactStatus
  /-- 继续有效。 -/
  continuesToBeValid : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art17TransitionalValidity :
    LegalModel (NationalityTransitionalValidityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_005", "1980-09-10"⟩ 17 "1"
       "本法公布前，已经取得中国国籍的或已经丧失中国国籍的，继续有效。"
     methods := [.literal]
     conclusion := "本法公布前已取得或已丧失中国国籍 ∧ 继续有效的，第17条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第17条两要件：公布前取得或丧失国籍与继续有效的认定由外部事实或有权解释核定。"
     externalFacts := ["是否本法公布前已经取得中国国籍或已经丧失中国国籍，是否继续有效。"] },
   fun f =>
     f.acquiredOrLostChineseNationalityBeforePromulgation.and
       f.continuesToBeValid⟩

theorem art17_transitional_validity_iff (f : NationalityTransitionalValidityFacts) :
    art17TransitionalValidity.expected f = .established ↔
      (f.acquiredOrLostChineseNationalityBeforePromulgation = .established ∧
        f.continuesToBeValid = .established) := by
  unfold art17TransitionalValidity
  simp only [FactStatus.and_eq_established_iff]

theorem art17_transitional_validity_negated_iff (f : NationalityTransitionalValidityFacts) :
    art17TransitionalValidity.expected f = .negated ↔
      (f.acquiredOrLostChineseNationalityBeforePromulgation = .negated ∨
        f.continuesToBeValid = .negated) := by
  unfold art17TransitionalValidity
  simp only [FactStatus.and_eq_negated_iff]

theorem art17_transitional_validity_edges :
    art17TransitionalValidity.expected ⟨.established, .established⟩ = .established ∧
    art17TransitionalValidity.expected ⟨.negated, .established⟩ = .negated ∧
    art17TransitionalValidity.expected ⟨.established, .negated⟩ = .negated ∧
    art17TransitionalValidity.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art17TransitionalValidity.reading.source.provision.article.base,
        art17TransitionalValidity.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(17, "1")] := rfl

end CnLaw.Semantics.Constitutional.PublicOffice.NationalityTransitionalValidity
