import CnLaw.Semantics.Constitution.EditionRegistry
import CnLaw.Kernel.Interpretation.Model

namespace CnLaw.Semantics.Constitution.LocalOrgans

/-- 2018 年版第112条的体系解释。组成条文相同不自动延伸本解释的时间范围。 -/
@[legal_model] def autonomousOrganTypesReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText :=
  { source := editionFamily.source .amended2018 112 "1" "民族自治地方的自治机关是自治区、自治州、自治县的人民代表大会和人民政府。"
    methods := [.literal,.systematic]
    conclusion := "自治区、自治州、自治县的自治机关就是其中人民代表大会和人民政府。"
    scopeNote := "组成类别相同不等于具体自治权相同；各地的具体法律及权限依第115条等另核。"
    supporting := [⟨editionFamily.source .amended2018 30 "3" "自治区、自治州、自治县都是民族自治地方。",.relatedProvision,"第30条确认民族自治地方范围。 "⟩,
     ⟨editionFamily.source .amended2018 96 "1" "地方各级人民代表大会是地方国家权力机关。",.relatedProvision,"统一人大类别。 "⟩,
     ⟨editionFamily.source .amended2018 105 "1" "地方各级人民政府是地方各级国家权力机关的执行机关，是地方各级国家行政机关。",.relatedProvision,"统一政府类别。 "⟩] }

end CnLaw.Semantics.Constitution.LocalOrgans
