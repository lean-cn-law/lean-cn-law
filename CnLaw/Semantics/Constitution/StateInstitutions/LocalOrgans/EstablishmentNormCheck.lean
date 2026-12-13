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
  compareUnits autonomous base (edit base)
#guard units false id == some true && units true id == some true
#guard units true (fun r => {r with who := "自治县、自治区、自治州"}) == some true
#guard units true (fun r => {r with who := "自治区、自治州、民族乡"}) == some false
#guard units false (fun r => {r with who := r.who.replace "民族乡、" ""}) == some false
#guard units false (fun r => {r with who := "待核地域"}) == none
#guard requiredByArt95 .ethnicTownship .government && !requiredByArt95 .ethnicTownship .autonomousOrgan

private def referencedPrinciples (edit : Norm → Norm) : Option Bool := do
  let base ← row 95 "3"
  compareReferencedPrinciples base (edit base)
#guard referencedPrinciples id == some true
#guard referencedPrinciples (fun r => {r with what := r.what.replace "、第六节" ""}) == some false
#guard referencedPrinciples (fun r => {r with what := ""}) == none

private def standing (edit : Norm → Norm) : Option Bool := do
  let base ← row 96 "2"
  compareStanding base (edit base)
#guard standing id == some true
#guard standing (fun r => {r with who := "高于县级的地方各级人民代表大会"}) == some false
#guard standing (fun r => {r with who := "地方各级人民代表大会"}) == some false
#guard requiresStandingCommittee .congress none == .undetermined
#guard requiresStandingCommittee .government (some .county) == .negated

private def roles : Option Bool := do
  let r ← row 95 "2"
  let p ← row 96 "1"
  compareRoles r p
#guard roles == some true
#guard lookup ⟨constitution.law,"2004-03-14",⟨96,0⟩,"2"⟩ constitution == .unavailableEdition
end NormSemanticsPilot.LocalEstablishmentFixtures
