import CnLaw.Kernel.Organization
import CnLaw.Kernel.LawSource.Attributes

/-! 宪法第95、96条。分别核对地方人大和政府、自治机关、地方人大常委会的设置依据。 -/
namespace CnLaw.Semantics.Constitution.LocalOrgans
open CnLaw.Organization

/-! ## 法源声明 -/

/-- 2018年宪法第96条第二款原文。声明不依赖抽取层。 -/
@[legal_source] def standingCommitteeSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001", "2018-03-11", ⟨96,0⟩, "2"⟩
  quotation := "县级以上的地方各级人民代表大会设立常务委员会。"

/-! ## 形式化模型 -/

inductive Unit where
  | province | municipality | county | city | municipalDistrict | township | ethnicTownship | town
  | autonomousRegion | autonomousPrefecture | autonomousCounty
  deriving DecidableEq, Repr

def unitsInFirstParagraph : List Unit :=
  [.province,.municipality,.county,.city,.municipalDistrict,.township,.ethnicTownship,.town]

def autonomousUnits : List Unit := [.autonomousRegion,.autonomousPrefecture,.autonomousCounty]

inductive Organ where | congress | government | autonomousOrgan | standingCommittee deriving DecidableEq

/-- 第95条逐款明列的设置要求。自治机关的具体组成另见第六节。 -/
def requiredByArt95 (unit : Unit) (organ : Organ) :=
  match organ with
  | .congress | .government => unitsInFirstParagraph.contains unit
  | .autonomousOrgan => autonomousUnits.contains unit
  | .standingCommittee => false

def organOfLocalStatePower : Organ := .congress

/-- 第96条第二款以县级为包含端点。输入须对应同一地方人大及其实际层级。 -/
inductive Level where | belowCounty | county | aboveCounty deriving DecidableEq
@[legal_model] def requiresStandingCommittee (organ : Organ) (level : Option Level) : FactStatus :=
  (FactStatus.ofBool (organ == .congress)).and
    ((level.map (fun l => FactStatus.ofBool (l != .belowCounty))).getD .undetermined)

inductive Matter where | organization | work deriving DecidableEq
/-- 第95条第二、三款转引法律的范围。自治机关还须遵循第三章第五、六节的基本原则。 -/
def statutoryMatters : Organ → List Matter
  | .congress | .government => [.organization]
  | .autonomousOrgan => [.organization,.work]
  | .standingCommittee => []
/-- 第三章中自治机关组织和工作立法须遵循基本原则的两节。 -/
def autonomousPrincipleSections : List Nat := [5,6]
/-! ## 原文术语映射 -/

def unitFromText : String → Option Unit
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

/-! ## 原文及适用范围声明 -/

/-- 第96条第二款：由模型计算所覆盖的行政层级。 -/
@[law_binding] def standingCommitteeScope : CnLaw.LawSource.ScopeBinding Level :=
  .ofSource standingCommitteeSource <|
    [Level.belowCounty,.county,.aboveCounty].filter fun level =>
      requiresStandingCommittee .congress (some level) == .established

/-! ## 模型回归 -/
example : requiresStandingCommittee .congress (some .county) = .established := by decide
example : requiresStandingCommittee .congress (some .belowCounty) = .negated := by decide
example : requiresStandingCommittee .congress none = .undetermined := by decide
example : unitFromText "民族乡" = some .ethnicTownship := by decide

end CnLaw.Semantics.Constitution.LocalOrgans
