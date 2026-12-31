import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国领海及毗连区法》第一条：立法目的

现行《中华人民共和国领海及毗连区法》（`cn_02_022`，1992-02-25 通过并施行）第一条：

为行使中华人民共和国对领海的主权和对毗连区的管制权，维护国家安全和海洋权益，制定本法。

本模块核验第1条：行使中国对领海的主权 ∧ 行使对毗连区的管制权 ∧ 维护国家安全和海洋权益 → 第1条目的成立。
各项目的的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.TerritorialSea.TerritorialSeaPurpose

open CnLaw CnLaw.Organization

@[legal_model] structure TerritorialSeaPurposeFacts where
  /-- 行使中华人民共和国对领海的主权。 -/
  exercisesSovereigntyOverTerritorialSea : FactStatus
  /-- 行使对毗连区的管制权。 -/
  exercisesControlRightsOverContiguousZone : FactStatus
  /-- 维护国家安全和海洋权益。 -/
  safeguardsNationalSecurityAndMaritimeRightsAndInterests : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art1TerritorialSeaPurpose :
    LegalModel (TerritorialSeaPurposeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_022", "1992-02-25"⟩ 1 "1"
       "为行使中华人民共和国对领海的主权和对毗连区的管制权，维护国家安全和海洋权益，制定本法。"
     methods := [.literal]
     conclusion := "行使对领海主权 ∧ 行使对毗连区管制权 ∧ 维护国家安全和海洋权益的，第1条立法目的成立；三要件之一不成立的不成立。"
     scopeNote := "只核第1条三项目的；主权、管制权、国家安全与海洋权益的认定由外部事实或有权解释核定。"
     externalFacts := ["是否行使中华人民共和国对领海的主权，是否行使对毗连区的管制权，是否维护国家安全和海洋权益。"] },
   fun f =>
     (f.exercisesSovereigntyOverTerritorialSea.and
        f.exercisesControlRightsOverContiguousZone).and
        f.safeguardsNationalSecurityAndMaritimeRightsAndInterests⟩

theorem art1_territorial_sea_purpose_iff (f : TerritorialSeaPurposeFacts) :
    art1TerritorialSeaPurpose.expected f = .established ↔
      (f.exercisesSovereigntyOverTerritorialSea = .established ∧
        f.exercisesControlRightsOverContiguousZone = .established ∧
        f.safeguardsNationalSecurityAndMaritimeRightsAndInterests = .established) := by
  unfold art1TerritorialSeaPurpose
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art1_territorial_sea_purpose_negated_iff (f : TerritorialSeaPurposeFacts) :
    art1TerritorialSeaPurpose.expected f = .negated ↔
      (f.exercisesSovereigntyOverTerritorialSea = .negated ∨
        f.exercisesControlRightsOverContiguousZone = .negated ∨
        f.safeguardsNationalSecurityAndMaritimeRightsAndInterests = .negated) := by
  unfold art1TerritorialSeaPurpose
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art1_territorial_sea_purpose_edges :
    art1TerritorialSeaPurpose.expected ⟨.established, .established, .established⟩ = .established ∧
    art1TerritorialSeaPurpose.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art1TerritorialSeaPurpose.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art1TerritorialSeaPurpose.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art1TerritorialSeaPurpose.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art1TerritorialSeaPurpose.reading.source.provision.article.base,
        art1TerritorialSeaPurpose.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(1, "1")] := rfl

end CnLaw.Semantics.Constitutional.TerritorialSea.TerritorialSeaPurpose
