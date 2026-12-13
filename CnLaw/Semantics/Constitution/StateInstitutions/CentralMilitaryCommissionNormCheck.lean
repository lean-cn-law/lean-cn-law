-- @norm-verify-advisory
import CnLaw.Semantics.Constitution.NormSource2018
import CnLaw.Semantics.Constitution.StateInstitutions.CentralMilitaryCommission

/-! 第93、94条。历史正文与2018年抽取证据分别核验。 -/
namespace NormSemanticsPilot.CommissionFixtures
open CnLaw CnLaw.Semantics.OrganizationAuthority CnLaw.Semantics.Constitution
open CentralMilitaryCommission

private def row (a : Nat) (p : String) : Option Norm := do
  let [r] ← (lookup ⟨constitution.law,constitution.edition,⟨a,0⟩,p⟩ constitution).decode some | none
  return r

private def anchored (text sep : String) := Id.run do
  let mut expected := []
  for i in List.range 8 do
    let some r := row (if i == 7 then 94 else 93) (if i == 7 then "1" else toString (i+1)) | return false
    let header := if i == 0 then "第九十三条" ++ sep else if i == 7 then "第九十四条" ++ sep else ""
    expected := expected ++ [header ++ r.quote]
  return ((text.splitOn "\n").dropWhile (!·.startsWith "第九十三条")).take 8 == expected
#guard anchored (include_str "../../../../corpus/constitution-history/edition-1982.txt") "　"
#guard anchored (include_str "../../../../corpus/constitution-history/edition-2004.txt") " "
#guard anchored (include_str "../../../../corpus/constitution-history/edition-2018.txt") "　"
#guard lookup ⟨constitution.law,"2004-03-14",⟨94,0⟩,"1"⟩ constitution == .unavailableEdition

private def seat : String → Option (Seat × NumberSpecified)
  | "主席" => some (.chair,.one)
  | "副主席若干人" => some (.viceChair,.several)
  | "委员若干人" => some (.member,.several)
  | "副主席一人" => some (.viceChair,.one)
  | _ => none

private def members (edit : Norm → Norm) : Option Bool := do
  let base ← row 93 "2"
  let r := edit base
  guard (r == {base with what := r.what} && r.kind == .definition && r.who == "中央军事委员会" &&
    r.what.startsWith "由" && r.what.endsWith "组成")
  let tokens := ((r.what.drop 1 |>.dropEnd 2).toString).splitOn "、"
  CnLawNormVerify.compareEnumeration tokens seat composition
#guard members id == some true
#guard members (fun r => {r with what := "由委员若干人、副主席若干人、主席组成"}) == some true
#guard members (fun r => {r with what := r.what.replace "副主席若干人" "副主席一人"}) == some false
#guard members (fun r => {r with what := r.what.replace "副主席若干人" "委员若干人"}) == some false
#guard members (fun r => {r with what := ""}) == none

private def institutions (editChair : Norm → Norm) : Option Bool := do
  let leader ← row 93 "1"
  let base ← row 93 "6"
  let chair := editChair base
  let term ← row 93 "7"
  guard (leader.kind == .power && leader.what == "领导全国武装力量" && leader.who == "中华人民共和国中央军事委员会" &&
    chair == {base with what := chair.what} && chair.kind == .other && chair.who == "中央军事委员会" &&
    term.who == "中央军事委员会" && term.what == "每届任期同全国人民代表大会每届任期相同")
  let office ← match chair.what with
    | "实行主席负责制" => some Personnel.Office.militaryChair
    | "实行总理负责制" => some .premier
    | _ => none
  return leadershipHolder == .militaryCommission && responsibleOffice == office && sameTerm 5 5 && !sameTerm 4 5
#guard institutions id == some true
#guard institutions (fun r => {r with what := "实行总理负责制"}) == some false

private def accountable (edit : Norm → Norm) : Option Bool := do
  let base ← row 94 "1"
  let r := edit base
  guard (r == {base with what := r.what} && r.kind == .duty && r.who == "中央军事委员会主席" && r.what.startsWith "对")
  let (reports,suffixLength) ← if r.what.endsWith "负责并报告工作" then some (true,"负责并报告工作".length)
    else if r.what.endsWith "负责" then some (false,"负责".length) else none
  let names := ((r.what.drop 1 |>.dropEnd suffixLength).toString).splitOn "和"
  let recipients ← CnLawNormVerify.compareEnumeration names (fun s =>
    if s == "全国人民代表大会" then some npcOrgId else if s == "全国人民代表大会常务委员会" then some npcscOrgId else none)
    (answerableTo .militaryChair)
  let duties := if reports then [Duty.responsibility,.reporting] else [.responsibility]
  return recipients && (answerableTo .militaryChair).all fun recipient =>
    decide (duties.Perm (expressDuties .militaryChair recipient))
#guard accountable id == some true
#guard accountable (fun r => {r with what := "对全国人民代表大会常务委员会和全国人民代表大会负责"}) == some true
#guard accountable (fun r => {r with what := "对全国人民代表大会负责"}) == some false
#guard accountable (fun r => {r with what := r.what ++ "并报告工作"}) == some false
#guard accountable (fun r => {r with what := "对某机关负责"}) == none
end NormSemanticsPilot.CommissionFixtures
