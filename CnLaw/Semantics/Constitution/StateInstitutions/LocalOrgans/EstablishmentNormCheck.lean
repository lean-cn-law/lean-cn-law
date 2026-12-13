-- @norm-verify-advisory
import CnLaw.Semantics.Constitution.NormSource2018
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Establishment

namespace NormSemanticsPilot.LocalEstablishmentFixtures
open CnLaw CnLaw.Semantics.Constitution.LocalOrgans

private def row (a : Nat) (p : String) : Option Norm := do
  let [r] ← (lookup ⟨constitution.law,constitution.edition,⟨a,0⟩,p⟩ constitution).decode some | none
  return r

private def anchored (text sep : String) := Id.run do
  let mut expected := []
  for (a,p,h) in [(95,"1","第九十五条"),(95,"2",""),(95,"3",""),(96,"1","第九十六条"),(96,"2","")] do
    let some r := row a p | return false
    expected := expected ++ [(if h.isEmpty then "" else h ++ sep) ++ r.quote]
  return ((text.splitOn "\n").dropWhile (!·.startsWith "第九十五条")).take 5 == expected
#guard anchored (include_str "../../../../../corpus/constitution-history/edition-1982.txt") "　"
#guard anchored (include_str "../../../../../corpus/constitution-history/edition-2004.txt") " "
#guard anchored (include_str "../../../../../corpus/constitution-history/edition-2018.txt") "　"

private def units (autonomous : Bool) (edit : Norm → Norm) : Option Bool := do
  let base ← row 95 (if autonomous then "3" else "1")
  let r := edit base
  guard (r == {base with who := r.who} && r.kind == .other &&
    r.what == (if autonomous then "设立自治机关；自治机关的组织和工作根据宪法第三章第五节、第六节规定的基本原则由法律规定"
      else "设立人民代表大会和人民政府"))
  CnLawNormVerify.compareEnumeration (r.who.splitOn "、") unitFromText
    (if autonomous then autonomousUnits else unitsInFirstParagraph)
#guard units false id == some true && units true id == some true
#guard units true (fun r => {r with who := "自治县、自治区、自治州"}) == some true
#guard units true (fun r => {r with who := "自治区、自治州、民族乡"}) == some false
#guard units false (fun r => {r with who := r.who.replace "民族乡、" ""}) == some false
#guard units false (fun r => {r with who := "待核地域"}) == none
#guard requiredByArt95 .ethnicTownship .government && !requiredByArt95 .ethnicTownship .autonomousOrgan

private def referencedPrinciples (edit : Norm → Norm) : Option Bool := do
  let base ← row 95 "3"
  let r := edit base
  guard (r == {base with what := r.what} && r.kind == .other)
  let sections ← match r.what with
    | "设立自治机关；自治机关的组织和工作根据宪法第三章第五节、第六节规定的基本原则由法律规定" => some [5,6]
    | "设立自治机关；自治机关的组织和工作根据宪法第三章第五节规定的基本原则由法律规定" => some [5]
    | _ => none
  return decide (sections.Perm autonomousPrincipleSections)
#guard referencedPrinciples id == some true
#guard referencedPrinciples (fun r => {r with what := r.what.replace "、第六节" ""}) == some false
#guard referencedPrinciples (fun r => {r with what := ""}) == none

private def standing (edit : Norm → Norm) : Option Bool := do
  let base ← row 96 "2"
  let r := edit base
  guard (r == {base with who := r.who} && r.kind == .other && r.what == "设立常务委员会")
  let levels ← match r.who with
    | "县级以上的地方各级人民代表大会" => some [Level.county,.aboveCounty]
    | "高于县级的地方各级人民代表大会" => some [.aboveCounty]
    | "地方各级人民代表大会" => some [.belowCounty,.county,.aboveCounty]
    | _ => none
  return [Level.belowCounty,.county,.aboveCounty].all fun l =>
    requiresStandingCommittee .congress (some l) == .ofBool (levels.contains l)
#guard standing id == some true
#guard standing (fun r => {r with who := "高于县级的地方各级人民代表大会"}) == some false
#guard standing (fun r => {r with who := "地方各级人民代表大会"}) == some false
#guard requiresStandingCommittee .congress none == .undetermined
#guard requiresStandingCommittee .government (some .county) == .negated

private def roles : Option Bool := do
  let r ← row 95 "2"
  let p ← row 96 "1"
  guard (r.what == "组织由法律规定" && r.who == "地方各级人民代表大会和地方各级人民政府" &&
    p.kind == .definition && p.who == "地方各级人民代表大会" && p.what == "是地方国家权力机关")
  return organOfLocalStatePower == .congress && statutoryMatters .congress == [.organization] &&
    statutoryMatters .government == [.organization] && statutoryMatters .autonomousOrgan == [.organization,.work]
#guard roles == some true
#guard lookup ⟨constitution.law,"2004-03-14",⟨96,0⟩,"2"⟩ constitution == .unavailableEdition
end NormSemanticsPilot.LocalEstablishmentFixtures
