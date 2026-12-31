import CnLaw.Kernel.Metadata.Declarations

namespace CnLaw.Semantics.Constitution.LocalOrgans

/-- 宪法第30、31、95条所用行政区划类别的统一类型。
保留原地方机关专题的名称以便调用方复用同一类型；地区、人民公社是历史制度的分类，不能放进2018年各款的现行名单。 -/
@[legal_model, legal_non_action] inductive Unit where
  | province | municipality | county | city | municipalDistrict | township | ethnicTownship | town
  | autonomousRegion | autonomousPrefecture | autonomousCounty | specialAdministrativeRegion
  | region | peopleCommune
  deriving DecidableEq, Repr

/-- Compatibility vocabulary paired with its actual lexical occurrence. It is
not a legal classification decision, and does not encode source numbering. -/
structure DivisionMember where
  spelling : String
  unit : Unit
  deriving DecidableEq, Repr

-- Legacy proofs opening LocalOrgans use the predecessor form of natural-number bounds.
attribute [scoped simp high] Nat.succ_le_succ_iff

attribute [deprecated "Use the formal category references of Articles 30 and 31." (since := "2026-12-21")] Unit

end CnLaw.Semantics.Constitution.LocalOrgans
