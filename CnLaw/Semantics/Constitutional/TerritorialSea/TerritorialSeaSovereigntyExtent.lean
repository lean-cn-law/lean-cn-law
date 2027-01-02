import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国领海及毗连区法》第五条：领海主权的空间范围

现行《中华人民共和国领海及毗连区法》（`cn_02_022`，1992-02-25 通过并施行）第五条：

中华人民共和国对领海的主权及于领海上空、领海的海床及底土。

本模块核验第5条：中国对领海的主权及于领海上空 ∧ 及于领海的海床 ∧ 及于领海的底土 → 第5条要求成立。
主权及于范围的具体认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.TerritorialSea.TerritorialSeaSovereigntyExtent

open CnLaw CnLaw.Organization

@[legal_model] structure TerritorialSeaSovereigntyExtentFacts where
  /-- 主权及于领海上空。 -/
  sovereigntyExtendsToAirspaceAboveTerritorialSea : FactStatus
  /-- 主权及于领海的海床。 -/
  sovereigntyExtendsToSeabedOfTerritorialSea : FactStatus
  /-- 主权及于领海的底土。 -/
  sovereigntyExtendsToSubsoilOfTerritorialSea : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art5TerritorialSeaSovereigntyExtent :
    LegalModel (TerritorialSeaSovereigntyExtentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_022", "1992-02-25"⟩ 5 "1"
       "中华人民共和国对领海的主权及于领海上空、领海的海床及底土。"
     methods := [.literal]
     conclusion := "中国对领海主权及于领海上空、海床及底土的，第5条要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第5条三要件：主权及于上空、海床与底土的认定由外部事实或有权解释核定。"
     externalFacts := ["中国对领海的主权是否及于领海上空，是否及于领海的海床，是否及于领海的底土。"] },
   fun f =>
     (f.sovereigntyExtendsToAirspaceAboveTerritorialSea.and
        f.sovereigntyExtendsToSeabedOfTerritorialSea).and
        f.sovereigntyExtendsToSubsoilOfTerritorialSea⟩

theorem art5_territorial_sea_sovereignty_extent_iff (f : TerritorialSeaSovereigntyExtentFacts) :
    art5TerritorialSeaSovereigntyExtent.expected f = .established ↔
      (f.sovereigntyExtendsToAirspaceAboveTerritorialSea = .established ∧
        f.sovereigntyExtendsToSeabedOfTerritorialSea = .established ∧
        f.sovereigntyExtendsToSubsoilOfTerritorialSea = .established) := by
  unfold art5TerritorialSeaSovereigntyExtent
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art5_territorial_sea_sovereignty_extent_negated_iff (f : TerritorialSeaSovereigntyExtentFacts) :
    art5TerritorialSeaSovereigntyExtent.expected f = .negated ↔
      (f.sovereigntyExtendsToAirspaceAboveTerritorialSea = .negated ∨
        f.sovereigntyExtendsToSeabedOfTerritorialSea = .negated ∨
        f.sovereigntyExtendsToSubsoilOfTerritorialSea = .negated) := by
  unfold art5TerritorialSeaSovereigntyExtent
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art5_territorial_sea_sovereignty_extent_edges :
    art5TerritorialSeaSovereigntyExtent.expected ⟨.established, .established, .established⟩ = .established ∧
    art5TerritorialSeaSovereigntyExtent.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art5TerritorialSeaSovereigntyExtent.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art5TerritorialSeaSovereigntyExtent.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art5TerritorialSeaSovereigntyExtent.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art5TerritorialSeaSovereigntyExtent.reading.source.provision.article.base,
        art5TerritorialSeaSovereigntyExtent.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(5, "1")] := rfl

end CnLaw.Semantics.Constitutional.TerritorialSea.TerritorialSeaSovereigntyExtent
