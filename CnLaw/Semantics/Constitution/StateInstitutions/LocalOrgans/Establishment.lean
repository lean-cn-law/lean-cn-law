import CnLaw.Kernel.Organization
import CnLawNormVerify.Adapter

/-! 宪法第95、96条。分别核对地方人大和政府、自治机关、地方人大常委会的设置依据。 -/
namespace CnLaw.Semantics.Constitution.LocalOrgans
open CnLaw.Organization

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
def requiresStandingCommittee (organ : Organ) (level : Option Level) : FactStatus :=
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

/-! ## Norm–Semantics 对照接口
输入为调用方按版本、条款定位的记录；这里仅核验其字段及语义。 -/

def compareUnits (autonomous : Bool) (base r : CnLaw.Norm) : Option Bool := do
  guard (r == {base with who := r.who} && r.kind == .other &&
    r.what == (if autonomous then "设立自治机关；自治机关的组织和工作根据宪法第三章第五节、第六节规定的基本原则由法律规定"
      else "设立人民代表大会和人民政府"))
  CnLawNormVerify.compareEnumeration (r.who.splitOn "、") unitFromText
    (if autonomous then autonomousUnits else unitsInFirstParagraph)

def compareReferencedPrinciples (base r : CnLaw.Norm) : Option Bool := do
  guard (r == {base with what := r.what} && r.kind == .other)
  let sections ← match r.what with
    | "设立自治机关；自治机关的组织和工作根据宪法第三章第五节、第六节规定的基本原则由法律规定" => some [5,6]
    | "设立自治机关；自治机关的组织和工作根据宪法第三章第五节规定的基本原则由法律规定" => some [5]
    | _ => none
  return decide (sections.Perm autonomousPrincipleSections)

def compareStanding (base r : CnLaw.Norm) : Option Bool := do
  guard (r == {base with who := r.who} && r.kind == .other && r.what == "设立常务委员会")
  let levels ← match r.who with
    | "县级以上的地方各级人民代表大会" => some [Level.county,.aboveCounty]
    | "高于县级的地方各级人民代表大会" => some [.aboveCounty]
    | "地方各级人民代表大会" => some [.belowCounty,.county,.aboveCounty]
    | _ => none
  return [Level.belowCounty,.county,.aboveCounty].all fun l =>
    requiresStandingCommittee .congress (some l) == .ofBool (levels.contains l)

def compareRoles (r p : CnLaw.Norm) : Option Bool := do
  guard (r.what == "组织由法律规定" && r.who == "地方各级人民代表大会和地方各级人民政府" &&
    p.kind == .definition && p.who == "地方各级人民代表大会" && p.what == "是地方国家权力机关")
  return organOfLocalStatePower == .congress && statutoryMatters .congress == [.organization] &&
    statutoryMatters .government == [.organization] && statutoryMatters .autonomousOrgan == [.organization,.work]

/-! ## 模型回归 -/
example : requiresStandingCommittee .congress (some .county) = .established := by decide
example : requiresStandingCommittee .congress (some .belowCounty) = .negated := by decide
example : requiresStandingCommittee .congress none = .undetermined := by decide
example : unitFromText "民族乡" = some .ethnicTownship := by decide

/-! ## 真实抽取回归（参数化） -/
open NormSemanticsPilot (lookup)

def establishmentRegressions (constitution : CnLawNormVerify.Snapshot)
    (edition_1982 edition_2004 edition_2018 : String) : List Bool :=
  let row (a : Nat) (p : String) : Option Norm := do
    let [r] ← (lookup ⟨constitution.law,constitution.edition,⟨a,0⟩,p⟩ constitution).decode some | none
    return r
  let anchored (text sep : String) := Id.run do
    let mut expected := []
    for (a,p,h) in [(95,"1","第九十五条"),(95,"2",""),(95,"3",""),(96,"1","第九十六条"),(96,"2","")] do
      let some r := row a p | return false
      expected := expected ++ [(if h.isEmpty then "" else h ++ sep) ++ r.quote]
    return ((text.splitOn "\n").dropWhile (!·.startsWith "第九十五条")).take 5 == expected
  let units (autonomous : Bool) (edit : Norm → Norm) : Option Bool := do
    let base ← row 95 (if autonomous then "3" else "1")
    compareUnits autonomous base (edit base)
  let referencedPrinciples (edit : Norm → Norm) : Option Bool := do
    let base ← row 95 "3"
    compareReferencedPrinciples base (edit base)
  let standing (edit : Norm → Norm) : Option Bool := do
    let base ← row 96 "2"
    compareStanding base (edit base)
  let roles : Option Bool := do
    let r ← row 95 "2"
    let p ← row 96 "1"
    compareRoles r p
  [anchored edition_1982 "　",
   anchored edition_2004 " ",
   anchored edition_2018 "　",
   units false id == some true && units true id == some true,
   units true (fun r => {r with who := "自治县、自治区、自治州"}) == some true,
   units true (fun r => {r with who := "自治区、自治州、民族乡"}) == some false,
   units false (fun r => {r with who := r.who.replace "民族乡、" ""}) == some false,
   units false (fun r => {r with who := "待核地域"}) == none,
   requiredByArt95 .ethnicTownship .government && !requiredByArt95 .ethnicTownship .autonomousOrgan,
   referencedPrinciples id == some true,
   referencedPrinciples (fun r => {r with what := r.what.replace "、第六节" ""}) == some false,
   referencedPrinciples (fun r => {r with what := ""}) == none,
   standing id == some true,
   standing (fun r => {r with who := "高于县级的地方各级人民代表大会"}) == some false,
   standing (fun r => {r with who := "地方各级人民代表大会"}) == some false,
   requiresStandingCommittee .congress none == .undetermined,
   requiresStandingCommittee .government (some .county) == .negated,
   roles == some true,
   lookup ⟨constitution.law,"2004-03-14",⟨96,0⟩,"2"⟩ constitution == .unavailableEdition]

end CnLaw.Semantics.Constitution.LocalOrgans
