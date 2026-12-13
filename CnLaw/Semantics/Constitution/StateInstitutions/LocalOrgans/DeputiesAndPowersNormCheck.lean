-- @norm-verify-advisory
import CnLaw.Semantics.Constitution.NormSource2018
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.DeputiesAndPowers

namespace NormSemanticsPilot.LocalDeputiesFixtures
open CnLaw CnLaw.Semantics.Constitution.LocalOrgans.DeputiesAndPowers
private def rows (a : Nat) (p : String) :=
  (lookup ⟨constitution.law,constitution.edition,⟨a,0⟩,p⟩ constitution).decode some

private def check (a : Nat) (p : String) (i : Nat) (f : Norm → Option Bool) (edit : Norm → Norm) : Option Bool := do
  let rs ← rows a p
  let r ← rs[i]?
  f (edit r)

#guard (rows 97 "1").map List.length == some 2
#guard check 97 "1" 0 compareElection id == some true
#guard check 97 "1" 1 compareElection id == some true
#guard check 97 "1" 0 compareElection (fun r => {r with who := "设区的市、省、直辖市的人民代表大会代表"}) == some true
#guard check 97 "1" 0 compareElection (fun r => {r with who := r.who.replace "设区的市" "不设区的市"}) == some false
#guard check 97 "1" 1 compareElection (fun r => {r with who := r.who.replace "民族乡、" ""}) == some false
#guard check 97 "1" 1 compareElection (fun r => {r with who := "待核层级的人民代表大会代表"}) == none
#guard check 97 "2" 0 compareElectionMatters id == some true
#guard check 97 "2" 0 compareElectionMatters (fun r => {r with what := "代表名额由法律规定"}) == some false
#guard check 98 "1" 0 compareTerm id == some true
#guard check 98 "1" 0 compareTerm (fun r => {r with what := "每届任期三年", when := "每届任期三年", amt := "三年"}) == some false
#guard check 98 "1" 0 compareTerm (fun r => {r with amt := ""}) == none

#guard (rows 99 "1").map List.length == some 2 && (rows 99 "2").map List.length == some 2
#guard check 99 "1" 0 compareConditionalPower id == some true
#guard check 99 "1" 1 compareConditionalPower id == some true
#guard check 99 "1" 1 compareConditionalPower (fun r => {r with cond := []}) == some false
#guard check 99 "2" 0 compareBudgetScope id == some true
#guard check 99 "2" 0 compareBudgetScope (fun r => {r with who := "地方各级人民代表大会"}) == some false
#guard check 99 "2" 0 compareBudgetScope (fun r => {r with who := "高于县级的地方各级人民代表大会"}) == some false
#guard check 99 "2" 0 compareBudgetScope (fun r => {r with scope := ""}) == some false
#guard check 99 "2" 1 compareCommitteeReview id == some true
#guard check 99 "2" 1 compareCommitteeReview (fun r => {r with what := r.what.replace "本级" ""}) == some false
#guard check 99 "3" 0 compareConditionalPower id == some true
#guard check 99 "3" 0 compareConditionalPower (fun r => {r with cond := []}) == some false

private def anchored (text sep term : String) := Id.run do
  let mut expected := []
  for (a,p,h) in [(97,"1","第九十七条"),(97,"2",""),(98,"1","第九十八条"),(99,"1","第九十九条"),(99,"2",""),(99,"3","")] do
    let some rs := rows a p | return false
    expected := expected ++ [(if h.isEmpty then "" else h ++ sep) ++ (if a == 98 then term else String.join (rs.map Norm.quote))]
  return ((text.splitOn "\n").dropWhile (!·.startsWith "第九十七条")).take 6 == expected
private def original := "省、直辖市、设区的市的人民代表大会每届任期五年。县、不设区的市、市辖区、乡、民族乡、镇的人民代表大会每届任期三年。"
private def middle := "省、直辖市、县、市、市辖区的人民代表大会每届任期五年。乡、民族乡、镇的人民代表大会每届任期三年。"
private def current := "地方各级人民代表大会每届任期五年。"
#guard anchored (include_str "../../../../../corpus/constitution-history/edition-1982.txt") "　" original
#guard anchored (include_str "../../../../../corpus/constitution-history/edition-2004.txt") " " current
#guard anchored (include_str "../../../../../corpus/constitution-history/edition-2018.txt") "　" current
#guard (include_str "../../../../../corpus/constitution-history/amendment-1993.txt").contains (original ++ "\"修改为：\"" ++ middle)
#guard (include_str "../../../../../corpus/constitution-history/amendment-2004.txt").contains (middle ++ "\"修改为：\"" ++ current)
#guard lookup ⟨constitution.law,"2004-03-14",⟨98,0⟩,"1"⟩ constitution == .unavailableEdition
end NormSemanticsPilot.LocalDeputiesFixtures
