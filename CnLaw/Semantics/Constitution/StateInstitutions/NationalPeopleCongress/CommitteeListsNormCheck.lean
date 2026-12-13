-- @norm-verify-advisory
import CnLaw.Semantics.Constitution.NormSource2018
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeLists

namespace NormSemanticsPilot.CommitteeListFixtures
open CnLaw CnLaw.Organization CnLaw.Semantics.Constitution.CommitteeLists
open CnLaw.Semantics.OrganizationAuthority

private def readOffice : String → Option OfficeClass
  | "国家行政机关" => some .administration
  | "监察机关" => some .supervision
  | "审判机关" => some .adjudication
  | "检察机关" => some .prosecution
  | _ => none

private def readTarget : String → Option OversightTarget
  | "国务院" => some .stateCouncil
  | "中央军事委员会" => some .militaryCommission
  | "国家监察委员会" => some .supervisionCommission
  | "最高人民法院" => some .supremeCourt
  | "最高人民检察院" => some .supremeProcuratorate
  | _ => none

private def items (pre post s : String) (read : String → Option α) : Option (List α) := do
  guard (s.startsWith pre && s.endsWith post)
  let body := ((s.dropPrefix pre).dropSuffix post).toString
  ((body.replace "和" "、").splitOn "、").mapM read

private def offices (s : String) := items "不得担任" "的职务" s readOffice
private def targets (s : String) := items "监督" "的工作" s readTarget

private def same [DecidableEq α] (a b : List α) := decide (a.Perm b)

private def clean (r : Norm) := r.cond.isEmpty && r.exc.isEmpty && r.scope.isEmpty &&
  r.when.isEmpty && r.amt.isEmpty && r.refs.isEmpty

private def compare65 (edit : Norm → Norm) : Option Bool :=
  (lookup ⟨constitution.law, constitution.edition, ⟨65,0⟩, "8"⟩ constitution).decode fun rs => do
    let [original] := rs | none
    let r := edit original
    guard (clean r && r.kind == .prohibition)
    let xs ← offices r.what
    guard (r.who == "全国人民代表大会常务委员会的组成人员" || r.who == "全国人民代表大会代表")
    return r.who == "全国人民代表大会常务委员会的组成人员" && same xs (incompatibleOffices .amended2018)

#guard compare65 id == some true
#guard compare65 (fun r => {r with who := "全国人民代表大会代表"}) == some false
#guard compare65 (fun r => {r with what := r.what.replace "监察机关、" ""}) == some false
#guard compare65 (fun r => {r with what := r.what.replace "监察机关、审判机关" "审判机关、监察机关"}) == some true
#guard compare65 (fun r => {r with what := r.what.replace "监察机关" "某机关"}) == none
#guard expressIncompatibility .amended2018 (some .supervision) .established .undetermined == .undetermined
#guard expressIncompatibility .amended2004 (some .supervision) .established .established == .negated

private def compare67 (edit : Norm → Norm) : Option Bool :=
  (lookup ⟨constitution.law, constitution.edition, ⟨67,0⟩, "1"⟩ constitution).decode fun rs => do
    let [original] := rs.filter (fun r => r.quote.startsWith "（六）") | none
    let r := edit original
    guard (r.kind == .power && r.who == "全国人民代表大会常务委员会" && clean r)
    return same (← targets r.what) (oversightTargets .amended2018)

#guard compare67 id == some true
#guard compare67 (fun r => {r with what := r.what.replace "国家监察委员会、" ""}) == some false
#guard hasListedOversight .amended2018 npcOrgId .supervisionCommission == false

-- Read only between neighboring article headings; both paragraphs are compared
-- against the model lists without substituting the 2018 Norm for a historical one.
private def historical (edition : Edition) (text : String) : Option Bool := do
  let lines := text.splitOn "\n"
  let articleBody := fun (start stop : String) =>
    ((lines.dropWhile (!·.startsWith start)).drop 1).takeWhile (!·.startsWith stop)
  let [a] := (articleBody "第六十五条" "第六十六条").filter (·.startsWith "全国人民代表大会常务委员会的组成人员不得") | none
  let [b] := (articleBody "第六十七条" "第六十八条").filter (·.startsWith "（六）") | none
  let xs ← offices ((a.dropPrefix "全国人民代表大会常务委员会的组成人员").dropSuffix "。").toString
  let ys ← targets ((b.dropPrefix "（六）").dropSuffix "；").toString
  return same xs (incompatibleOffices edition) && same ys (oversightTargets edition)

private def oldText := include_str "../../../../../corpus/constitution-history/edition-2004.txt"
private def newText := include_str "../../../../../corpus/constitution-history/edition-2018.txt"
-- Control for the neighboring provision retained between the two editions.
-- Normalize only the separator following the article number.
private def termParagraphs (text : String) : List String :=
  let lines := (text.splitOn "\n").dropWhile (!·.startsWith "第六十六条")
  (lines.takeWhile (!·.startsWith "第六十七条")).map fun s =>
    ((s.dropPrefix "第六十六条").dropPrefix "　").toString.trimAscii.toString

private def termText := ["全国人民代表大会常务委员会每届任期同全国人民代表大会每届任期相同，它行使职权到下届全国人民代表大会选出新的常务委员会为止。",
  "委员长、副委员长连续任职不得超过两届。"]
#guard termParagraphs oldText == termText
#guard termParagraphs newText == termText
#guard termParagraphs (oldText.replace "委员长、副委员长连续任职" "委员长连续任职") != termText

#guard historical .amended2004 oldText == some true
#guard historical .amended2018 newText == some true
#guard historical .amended2018 oldText == some false
#guard historical .amended2004 newText == some false
#guard lookup ⟨constitution.law, "2004-03-14", ⟨65,0⟩, "8"⟩ constitution == .unavailableEdition
end NormSemanticsPilot.CommitteeListFixtures
