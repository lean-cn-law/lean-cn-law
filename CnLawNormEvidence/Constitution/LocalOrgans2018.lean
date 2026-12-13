import CnLawNormEvidence.Constitution.Amended2018
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Establishment

/-! 第95条明列地域的字段释义。“民族乡”与“自治县”分别保留。 -/
namespace NormSemanticsPilot.LocalOrgans2018
open CnLaw.Semantics.Constitution.LocalOrgans
def unit : String → Option CnLaw.Semantics.Constitution.LocalOrgans.Unit
  | "省" => some .province
  | "直辖市" => some .municipality
  | "县" => some .county
  | "市" => some .city
  | "市辖区" => some .municipalDistrict
  | "乡" => some .township
  | "民族乡" => some .ethnicTownship
  | "镇" => some .town
  | "自治区" => some .autonomousRegion
  | "自治州" => some .autonomousPrefecture
  | "自治县" => some .autonomousCounty
  | _ => none
end NormSemanticsPilot.LocalOrgans2018
