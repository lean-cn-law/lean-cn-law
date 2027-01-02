import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国领海及毗连区法》第二条：领海与陆地领土、内水

现行《中华人民共和国领海及毗连区法》（`cn_02_022`，1992-02-25 通过并施行）第二条：

中华人民共和国领海为邻接中华人民共和国陆地领土和内水的一带海域。

中华人民共和国的陆地领土包括中华人民共和国大陆及其沿海岛屿、台湾及其包括钓鱼岛在内的附属各岛、澎湖列岛、东沙群岛、西沙群岛、中沙群岛、南沙群岛以及其他一切属于中华人民共和国的岛屿。

中华人民共和国领海基线向陆地一侧的水域为中华人民共和国的内水。

本模块分三款核验第2条：
- 第2条第1款：中国领海为邻接陆地领土和内水的一带海域。
- 第2条第2款：中国陆地领土列举范围（大陆及沿海岛屿、台湾及附属各岛、澎湖列岛、东沙/西沙/中沙/南沙群岛及其他属于中国的岛屿）。
- 第2条第3款：领海基线向陆地一侧水域为内水。
-/

namespace CnLaw.Semantics.Constitutional.TerritorialSea.TerritorialSeaDefinition

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_022", "1992-02-25", 2, "1"⟩
  quotation := "中华人民共和国领海为邻接中华人民共和国陆地领土和内水的一带海域。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_022", "1992-02-25", 2, "2"⟩
  quotation := "中华人民共和国的陆地领土包括中华人民共和国大陆及其沿海岛屿、台湾及其包括钓鱼岛在内的附属各岛、澎湖列岛、东沙群岛、西沙群岛、中沙群岛、南沙群岛以及其他一切属于中华人民共和国的岛屿。"

@[legal_source] def paragraph3Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_022", "1992-02-25", 2, "3"⟩
  quotation := "中华人民共和国领海基线向陆地一侧的水域为中华人民共和国的内水。"

@[legal_model] structure TerritorialSeaBeltFacts where
  /-- 中国领海为邻接中国陆地领土和内水的一带海域。 -/
  territorialSeaIsBeltAdjacentToLandTerritoryAndInternalWaters : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2TerritorialSeaBelt :
    LegalModel (TerritorialSeaBeltFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "中国领海为邻接中国陆地领土和内水的一带海域的，第2条第1款要求成立；否则不成立。"
     scopeNote := "只核第2条第1款领海界定；邻接关系的认定由外部事实或有权解释核定。"
     externalFacts := ["是否中国领海为邻接中国陆地领土和内水的一带海域。"] },
   fun f => f.territorialSeaIsBeltAdjacentToLandTerritoryAndInternalWaters⟩

theorem art2_territorial_sea_belt_iff (f : TerritorialSeaBeltFacts) :
    art2TerritorialSeaBelt.expected f = .established ↔
      f.territorialSeaIsBeltAdjacentToLandTerritoryAndInternalWaters = .established := by
  unfold art2TerritorialSeaBelt
  rfl

theorem art2_territorial_sea_belt_negated_iff (f : TerritorialSeaBeltFacts) :
    art2TerritorialSeaBelt.expected f = .negated ↔
      f.territorialSeaIsBeltAdjacentToLandTerritoryAndInternalWaters = .negated := by
  unfold art2TerritorialSeaBelt
  rfl

theorem art2_territorial_sea_belt_edges :
    art2TerritorialSeaBelt.expected ⟨.established⟩ = .established ∧
    art2TerritorialSeaBelt.expected ⟨.negated⟩ = .negated ∧
    art2TerritorialSeaBelt.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure LandTerritoryEnumerationFacts where
  /-- 中国陆地领土包括所列大陆、岛屿与群岛及其他属于中国的岛屿。 -/
  landTerritoryIncludesListedMainlandIslandsAndOtherPRCIslands : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2LandTerritoryEnumeration :
    LegalModel (LandTerritoryEnumerationFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "中国陆地领土包括中华人民共和国大陆及其沿海岛屿、台湾及包括钓鱼岛在内的附属各岛、澎湖列岛、东沙群岛、西沙群岛、中沙群岛、南沙群岛以及其他一切属于中国的岛屿的，第2条第2款要求成立；否则不成立。"
     scopeNote := "只核第2条第2款陆地领土列举范围；各项岛屿范围的认定由外部事实或有权解释核定。"
     externalFacts := ["是否中国陆地领土包括中华人民共和国大陆及其沿海岛屿、台湾及其包括钓鱼岛在内的附属各岛、澎湖列岛、东沙群岛、西沙群岛、中沙群岛、南沙群岛以及其他一切属于中华人民共和国的岛屿。"] },
   fun f => f.landTerritoryIncludesListedMainlandIslandsAndOtherPRCIslands⟩

theorem art2_land_territory_enumeration_iff (f : LandTerritoryEnumerationFacts) :
    art2LandTerritoryEnumeration.expected f = .established ↔
      f.landTerritoryIncludesListedMainlandIslandsAndOtherPRCIslands = .established := by
  unfold art2LandTerritoryEnumeration
  rfl

theorem art2_land_territory_enumeration_negated_iff (f : LandTerritoryEnumerationFacts) :
    art2LandTerritoryEnumeration.expected f = .negated ↔
      f.landTerritoryIncludesListedMainlandIslandsAndOtherPRCIslands = .negated := by
  unfold art2LandTerritoryEnumeration
  rfl

theorem art2_land_territory_enumeration_edges :
    art2LandTerritoryEnumeration.expected ⟨.established⟩ = .established ∧
    art2LandTerritoryEnumeration.expected ⟨.negated⟩ = .negated ∧
    art2LandTerritoryEnumeration.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure InternalWatersDefinitionFacts where
  /-- 领海基线向陆地一侧水域为中国内水。 -/
  watersLandwardOfBaselineAreInternalWaters : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2InternalWatersDefinition :
    LegalModel (InternalWatersDefinitionFacts → FactStatus) :=
  ⟨{ source := paragraph3Text, methods := [.literal]
     conclusion := "中国领海基线向陆地一侧水域为中国内水的，第2条第3款要求成立；否则不成立。"
     scopeNote := "只核第2条第3款内水界定；基线与向陆地一侧水域的认定由外部事实或有权解释核定。"
     externalFacts := ["是否中国领海基线向陆地一侧的水域为中华人民共和国的内水。"] },
   fun f => f.watersLandwardOfBaselineAreInternalWaters⟩

theorem art2_internal_waters_definition_iff (f : InternalWatersDefinitionFacts) :
    art2InternalWatersDefinition.expected f = .established ↔
      f.watersLandwardOfBaselineAreInternalWaters = .established := by
  unfold art2InternalWatersDefinition
  rfl

theorem art2_internal_waters_definition_negated_iff (f : InternalWatersDefinitionFacts) :
    art2InternalWatersDefinition.expected f = .negated ↔
      f.watersLandwardOfBaselineAreInternalWaters = .negated := by
  unfold art2InternalWatersDefinition
  rfl

theorem art2_internal_waters_definition_edges :
    art2InternalWatersDefinition.expected ⟨.established⟩ = .established ∧
    art2InternalWatersDefinition.expected ⟨.negated⟩ = .negated ∧
    art2InternalWatersDefinition.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art2TerritorialSeaBelt.reading.source.provision.article.base,
        art2TerritorialSeaBelt.reading.source.provision.paragraph),
     (art2LandTerritoryEnumeration.reading.source.provision.article.base,
        art2LandTerritoryEnumeration.reading.source.provision.paragraph),
     (art2InternalWatersDefinition.reading.source.provision.article.base,
        art2InternalWatersDefinition.reading.source.provision.paragraph)] =
      [(2, "1"), (2, "2"), (2, "3")] := rfl

end CnLaw.Semantics.Constitutional.TerritorialSea.TerritorialSeaDefinition
