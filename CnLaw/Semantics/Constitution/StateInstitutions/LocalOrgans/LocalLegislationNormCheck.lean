-- @norm-verify-advisory
import CnLaw.Semantics.Constitution.NormSource2018
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.LocalLegislation

namespace NormSemanticsPilot.LocalLegislationFixtures
open CnLaw CnLaw.Semantics.Constitution.LocalOrgans.LocalLegislation

private def lookupRow (p : String) :=
  (lookup ⟨constitution.law,constitution.edition,⟨100,0⟩,p⟩ constitution).decode some

private def trial (p : String) (expected : Procedure) (edit : Norm → Norm) : Option Bool := do
  let [r] ← lookupRow p | none
  let changed := edit r
  guard (changed.quote == r.quote)
  compare expected changed

#guard trial "1" .fileWithNationalSC id == some true
#guard trial "2" .provincialApprovalBeforeEffect id == some true
#guard trial "2" .provincialApprovalBeforeEffect (fun r => {r with cond := ["在不同法律、宪法、行政法规和本省、自治区的地方性法规相抵触的前提下"]}) == some true
#guard trial "2" .provincialApprovalBeforeEffect (fun r => {r with who := "设区的市的人民代表大会"}) == some false
#guard trial "2" .provincialApprovalBeforeEffect (fun r => {r with cond := ["在不同宪法、法律、行政法规相抵触的前提下"]}) == some false
#guard trial "2" .provincialApprovalBeforeEffect (fun r => {r with what := "制定地方性法规，报全国人民代表大会常务委员会备案"}) == some false
#guard trial "2" .provincialApprovalBeforeEffect (fun r => {r with cond := []}) == none
#guard competence .amended2018 .dividedCity .congress (fun s => if s == .provincialRegulation then .negated else .established) .established == .negated

private def firstQuote := (lookupRow "1").bind fun rs => (rs.head?).map Norm.quote
private def secondQuote := (lookupRow "2").bind fun rs => (rs.head?).map Norm.quote
private def lines (text : String) :=
  (text.splitOn "\n").dropWhile (!·.startsWith "第一百条")
#guard ((lines (include_str "../../../../../corpus/constitution-history/edition-1982.txt")).head?).map (fun s => (s.drop "第一百条　".length).toString) == firstQuote
#guard ((lines (include_str "../../../../../corpus/constitution-history/edition-2004.txt")).head?).map (fun s => (s.drop "第一百条 ".length).toString) == firstQuote
#guard ((lines (include_str "../../../../../corpus/constitution-history/edition-2018.txt"))[1]?) == secondQuote
#guard secondQuote.any (fun q => (include_str "../../../../../corpus/constitution-history/amendment-2018.txt").contains q)
#guard ((lines (include_str "../../../../../corpus/constitution-history/edition-2004.txt"))[1]?).any (·.startsWith "第一百零一条")
end NormSemanticsPilot.LocalLegislationFixtures
