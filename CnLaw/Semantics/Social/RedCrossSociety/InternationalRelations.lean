import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国红十字会法》第六条：对外友好合作关系

现行《中华人民共和国红十字会法》（`cn_06_009`，2017-02-24 修订，2017-05-08 施行）第六条：

中国红十字会根据独立、平等、互相尊重的原则，发展同各国红十字会和红新月会的友好合作关系。

本模块核验第6条：奉行独立、平等、互相尊重原则 ∧ 发展同各国红十字会和红新月会的友好合作关系 → 第6条要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Social.RedCrossSociety.InternationalRelations

open CnLaw CnLaw.Organization

@[legal_model] structure InternationalRelationsFacts where
  /-- 根据独立、平等、互相尊重的原则。 -/
  followsIndependenceEqualityMutualRespect : FactStatus
  /-- 发展同各国红十字会和红新月会的友好合作关系。 -/
  developsFriendlyCooperationWithNationalSocieties : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art6InternationalRelations :
    LegalModel (InternationalRelationsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_009", "2017-02-24"⟩ 6 "1"
       "中国红十字会根据独立、平等、互相尊重的原则，发展同各国红十字会和红新月会的友好合作关系。"
     methods := [.literal]
     conclusion := "根据独立、平等、互相尊重的原则发展同各国红十字会和红新月会的友好合作关系的，第6条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第6条两要件：原则与友好合作关系发展的认定由外部事实或有权解释核定。"
     externalFacts := ["是否根据独立、平等、互相尊重的原则，是否发展同各国红十字会和红新月会的友好合作关系。"] },
   fun f =>
     f.followsIndependenceEqualityMutualRespect.and
       f.developsFriendlyCooperationWithNationalSocieties⟩

theorem art6_international_relations_iff (f : InternationalRelationsFacts) :
    art6InternationalRelations.expected f = .established ↔
      (f.followsIndependenceEqualityMutualRespect = .established ∧
        f.developsFriendlyCooperationWithNationalSocieties = .established) := by
  unfold art6InternationalRelations
  simp only [FactStatus.and_eq_established_iff]

theorem art6_international_relations_negated_iff (f : InternationalRelationsFacts) :
    art6InternationalRelations.expected f = .negated ↔
      (f.followsIndependenceEqualityMutualRespect = .negated ∨
        f.developsFriendlyCooperationWithNationalSocieties = .negated) := by
  unfold art6InternationalRelations
  simp only [FactStatus.and_eq_negated_iff]

theorem art6_international_relations_edges :
    art6InternationalRelations.expected ⟨.established, .established⟩ = .established ∧
    art6InternationalRelations.expected ⟨.negated, .established⟩ = .negated ∧
    art6InternationalRelations.expected ⟨.established, .negated⟩ = .negated ∧
    art6InternationalRelations.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art6InternationalRelations.reading.source.provision.article.base,
        art6InternationalRelations.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(6, "1")] := rfl

end CnLaw.Semantics.Social.RedCrossSociety.InternationalRelations
