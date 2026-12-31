import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国国籍法》第八条：加入中国国籍的效力

现行《中华人民共和国国籍法》（`cn_02_005`，1980-09-10 公布施行）第八条：

申请加入中国国籍获得批准的，即取得中国国籍；被批准加入中国国籍的，不得再保留外国国籍。

本模块核验第8条：申请加入中国国籍获得批准即取得中国国籍 ∧ 被批准加入中国国籍不得再保留外国国籍 → 第8条要求成立。
取得国籍与不得保留外国国籍的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.PublicOffice.NationalityNaturalizationEffects

open CnLaw CnLaw.Organization

@[legal_model] structure NationalityNaturalizationEffectsFacts where
  /-- 申请加入中国国籍获得批准即取得中国国籍。 -/
  approvedApplicationAcquiresChineseNationality : FactStatus
  /-- 被批准加入中国国籍的，不得再保留外国国籍。 -/
  approvedNaturalizedPersonMayNotRetainForeignNationality : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art8NaturalizationEffects :
    LegalModel (NationalityNaturalizationEffectsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_005", "1980-09-10"⟩ 8 "1"
       "申请加入中国国籍获得批准的，即取得中国国籍；被批准加入中国国籍的，不得再保留外国国籍。"
     methods := [.literal]
     conclusion := "申请加入中国国籍获批即取得中国国籍 ∧ 被批准加入不得再保留外国国籍的，第8条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第8条两要件：批准取得国籍与不得保留外国国籍的认定由外部事实或有权解释核定。"
     externalFacts := ["是否申请加入中国国籍获得批准即取得中国国籍，是否被批准加入中国国籍不得再保留外国国籍。"] },
   fun f =>
     f.approvedApplicationAcquiresChineseNationality.and
       f.approvedNaturalizedPersonMayNotRetainForeignNationality⟩

theorem art8_naturalization_effects_iff (f : NationalityNaturalizationEffectsFacts) :
    art8NaturalizationEffects.expected f = .established ↔
      (f.approvedApplicationAcquiresChineseNationality = .established ∧
        f.approvedNaturalizedPersonMayNotRetainForeignNationality = .established) := by
  unfold art8NaturalizationEffects
  simp only [FactStatus.and_eq_established_iff]

theorem art8_naturalization_effects_negated_iff (f : NationalityNaturalizationEffectsFacts) :
    art8NaturalizationEffects.expected f = .negated ↔
      (f.approvedApplicationAcquiresChineseNationality = .negated ∨
        f.approvedNaturalizedPersonMayNotRetainForeignNationality = .negated) := by
  unfold art8NaturalizationEffects
  simp only [FactStatus.and_eq_negated_iff]

theorem art8_naturalization_effects_edges :
    art8NaturalizationEffects.expected ⟨.established, .established⟩ = .established ∧
    art8NaturalizationEffects.expected ⟨.negated, .established⟩ = .negated ∧
    art8NaturalizationEffects.expected ⟨.established, .negated⟩ = .negated ∧
    art8NaturalizationEffects.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art8NaturalizationEffects.reading.source.provision.article.base,
        art8NaturalizationEffects.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(8, "1")] := rfl

end CnLaw.Semantics.Constitutional.PublicOffice.NationalityNaturalizationEffects
