import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国领海及毗连区法》第七条：外国潜水艇通过领海的义务

现行《中华人民共和国领海及毗连区法》（`cn_02_022`，1992-02-25 通过并施行）第七条：

外国潜水艇和其他潜水器通过中华人民共和国领海，必须在海面航行，并展示其旗帜。

本模块核验第7条：外国潜水艇和其他潜水器通过中国领海 ∧ 必须在海面航行 ∧ 展示其旗帜 → 第7条要求成立。
通过行为与义务履行的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.TerritorialSea.SubmarinePassage

open CnLaw CnLaw.Organization

@[legal_model] structure SubmarinePassageFacts where
  /-- 外国潜水艇和其他潜水器通过中国领海。 -/
  foreignSubmarineOrSubmersibleTransitsPRCTerritorialSea : FactStatus
  /-- 必须在海面航行。 -/
  mustNavigateOnSurface : FactStatus
  /-- 并展示其旗帜。 -/
  mustDisplayFlag : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art7SubmarinePassage :
    LegalModel (SubmarinePassageFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_022", "1992-02-25"⟩ 7 "1"
       "外国潜水艇和其他潜水器通过中华人民共和国领海，必须在海面航行，并展示其旗帜。"
     methods := [.literal]
     conclusion := "外国潜水艇和其他潜水器通过中国领海 ∧ 在海面航行 ∧ 展示旗帜的，第7条要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第7条三要件：通过行为、海面航行与展示旗帜的认定由外部事实或有权解释核定。"
     externalFacts := ["是否外国潜水艇和其他潜水器通过中国领海，是否在海面航行，是否展示其旗帜。"] },
   fun f =>
     (f.foreignSubmarineOrSubmersibleTransitsPRCTerritorialSea.and
        f.mustNavigateOnSurface).and
        f.mustDisplayFlag⟩

theorem art7_submarine_passage_iff (f : SubmarinePassageFacts) :
    art7SubmarinePassage.expected f = .established ↔
      (f.foreignSubmarineOrSubmersibleTransitsPRCTerritorialSea = .established ∧
        f.mustNavigateOnSurface = .established ∧
        f.mustDisplayFlag = .established) := by
  unfold art7SubmarinePassage
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art7_submarine_passage_negated_iff (f : SubmarinePassageFacts) :
    art7SubmarinePassage.expected f = .negated ↔
      (f.foreignSubmarineOrSubmersibleTransitsPRCTerritorialSea = .negated ∨
        f.mustNavigateOnSurface = .negated ∨
        f.mustDisplayFlag = .negated) := by
  unfold art7SubmarinePassage
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art7_submarine_passage_edges :
    art7SubmarinePassage.expected ⟨.established, .established, .established⟩ = .established ∧
    art7SubmarinePassage.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art7SubmarinePassage.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art7SubmarinePassage.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art7SubmarinePassage.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art7SubmarinePassage.reading.source.provision.article.base,
        art7SubmarinePassage.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(7, "1")] := rfl

end CnLaw.Semantics.Constitutional.TerritorialSea.SubmarinePassage
