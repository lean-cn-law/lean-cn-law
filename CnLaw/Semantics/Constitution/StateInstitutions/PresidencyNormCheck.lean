-- @norm-verify-advisory
import CnLaw.Semantics.Constitution.NormSource2018
import CnLaw.Semantics.Constitution.StateInstitutions.Presidency

namespace NormSemanticsPilot.PresidencyFixtures
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.Presidency

private def src (edition : String) (a : Nat) (p : String) :=
  lookup ⟨constitution.law,edition,⟨a,0⟩,p⟩ constitution

private def row (a : Nat) (p : String) (edit : Norm → Norm) : Option Norm := do
  let [n] ← (src constitution.edition a p).decode some | none
  let r := edit n
  guard (r.quote == n.quote && r.scope.isEmpty && r.exc.isEmpty && (a == 83 || r.when.isEmpty) && r.refs.isEmpty)
  return r

private def term := "中华人民共和国主席、副主席每届任期同全国人民代表大会每届任期相同"
private def previous := term ++ "，连续任职不得超过两届。"
private def termLine (text : String) :=
  (((text.splitOn "\n").dropWhile (!·.startsWith "第七十九条"))[2]?)
#guard termLine (include_str "../../../../corpus/constitution-history/edition-1982.txt") == some previous
#guard termLine (include_str "../../../../corpus/constitution-history/edition-2004.txt") == some previous
#guard termLine (include_str "../../../../corpus/constitution-history/edition-2018.txt") == some (term ++ "。")
#guard (include_str "../../../../corpus/constitution-history/amendment-2018.txt").contains
  ("宪法第七十九条第三款“" ++ previous ++ "”修改为：“" ++ term ++ "。”")
#guard satisfiesExpressCeiling .enacted1982 2 == some true
#guard satisfiesExpressCeiling .amended2004 3 == some false
#guard satisfiesExpressCeiling .amended2018 3 == none
#guard src "2004-03-14" 79 "3" == .unavailableEdition

/-- 同一届数下，由正文独立给出预期；注入沿用旧限额的模型应在新版失配。 -/
private def termAmendment (evaluate : Edition → Nat → Option Bool) (edition : Edition)
    (text : String) (terms : Nat) : Option Bool := do
  let clause ← termLine text
  let expected : Option Bool ← if clause == previous then some (some (decide (terms ≤ 2)))
    else if clause == term ++ "。" then some none else none
  return evaluate edition terms == expected
#guard termAmendment satisfiesExpressCeiling .amended2004 (include_str "../../../../corpus/constitution-history/edition-2004.txt") 3 == some true
#guard termAmendment satisfiesExpressCeiling .amended2018 (include_str "../../../../corpus/constitution-history/edition-2018.txt") 3 == some true
#guard termAmendment (fun _ => satisfiesExpressCeiling .amended2004) .amended2018
  (include_str "../../../../corpus/constitution-history/edition-2018.txt") 3 == some false
#guard termAmendment satisfiesExpressCeiling .amended2018 "" 3 == none

private def eligibility (edit : Norm → Norm) : Option Bool := do
  let r ← row 79 "2" edit
  guard (r.kind == .permission && r.who == "有选举权和被选举权的年满四十五周岁的中华人民共和国公民" &&
    r.what == "可以被选为中华人民共和国主席、副主席" && r.amt == "年满四十五周岁")
  let conditions := ["有选举权和被选举权","年满四十五周岁","中华人民共和国公民"]
  let alternatives ← if decide (r.cond.Perm conditions) then some false
    else if decide (r.cond.Perm ["有选举权或者被选举权","年满四十五周岁","中华人民共和国公民"]) then some true else none
  return [true,false].all fun citizen => [true,false].all fun vote => [true,false].all fun stand =>
    [44,45,46].all fun age => candidate (.ofBool citizen) (.ofBool vote) (.ofBool stand) (some age) ==
      .ofBool (citizen && (if alternatives then vote || stand else vote && stand) && age ≥ 45)
#guard eligibility id == some true
#guard eligibility (fun r => {r with cond := r.cond.reverse}) == some true
#guard eligibility (fun r => {r with cond := r.cond.map (·.replace "权和被" "权或者被")}) == some false
#guard eligibility (fun r => {r with cond := r.cond.take 2}) == none
#guard candidate .established .established .established none == .undetermined

private def actText := "公布法律，任免国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长，授予国家的勋章和荣誉称号，发布特赦令，宣布进入紧急状态，宣布战争状态，发布动员令"
private def basis := "根据全国人民代表大会的决定和全国人民代表大会常务委员会的决定"
private def promulgation (edit : Norm → Norm) : Option Bool := do
  let r ← row 80 "1" edit
  guard (r.kind == .power && r.who == "中华人民共和国主席" && r.what == actText && r.amt.isEmpty)
  let independent ← if r.cond == [basis] then some false else if r.cond == ["主席自行决定"] then some true else none
  return [npcOrgId,npcscOrgId].all fun org => [false,true].all fun evidence =>
    exercise .president .promulgate org (fun _ _ => .ofBool evidence) == .ofBool (independent || evidence)

#guard promulgation id == some true
#guard promulgation (fun r => {r with cond := ["主席自行决定"]}) == some false
#guard promulgation (fun r => {r with cond := []}) == none
#guard exercise .president .promulgate npcOrgId (fun _ _ => .undetermined) == .undetermined
#guard exercise .president .promulgate npcOrgId (fun _ a => if a == .issuePardon then .established else .undetermined) == .undetermined
#guard exercise .vicePresident .promulgate npcOrgId (fun _ _ => .established) == .negated

private def historical (text sep third : String) := Id.run do
  let ls := ((text.splitOn "\n").dropWhile (!·.startsWith "第七十九条")).take 4
  return ls == ["第七十九条" ++ sep ++ "中华人民共和国主席、副主席由全国人民代表大会选举。",
    "有选举权和被选举权的年满四十五周岁的中华人民共和国公民可以被选为中华人民共和国主席、副主席。",
    third, "第八十条" ++ sep ++ "中华人民共和国主席" ++ basis ++ "，" ++ actText ++ "。"]
#guard historical (include_str "../../../../corpus/constitution-history/edition-2004.txt") " " previous
#guard historical (include_str "../../../../corpus/constitution-history/edition-2018.txt") "　" (term ++ "。")

private def institutional : Option Bool := do
  let e ← row 79 "1" id
  let t ← row 79 "3" id
  guard (e.kind == .procedure && e.what == "选举中华人民共和国主席、副主席" && e.cond.isEmpty &&
    t.kind == .other && t.who == "中华人民共和国主席、副主席" && t.cond.isEmpty &&
    t.what == "每届任期同全国人民代表大会每届任期相同" && t.quote == term ++ "。")
  return e.who == "全国人民代表大会" && [Personnel.Office.president,.vicePresident].all fun o =>
    (Personnel.selection o).actor == npcOrgId && (Personnel.selection o).action == .elect
#guard institutional == some true
#guard sameTerm 5 5 && !sameTerm 4 5
private def continuingText (text sep : String) := Id.run do
  let paths := [(81,"1","第八十一条"),(82,"1","第八十二条"),(82,"2",""),(83,"1","第八十三条"),
    (84,"1","第八十四条"),(84,"2",""),(84,"3","")]
  let ls := ((text.splitOn "\n").dropWhile (!·.startsWith "第八十一条")).take paths.length
  return ls.length == paths.length && (ls.zip paths).all fun (line,(a,p,h)) =>
    ((src constitution.edition a p).decode fun rs =>
      if a == 84 && p == "3" then (rs.head?).map Norm.quote else some (String.join (rs.map Norm.quote))).any fun q =>
      line == (if h.isEmpty then "" else h ++ sep) ++ q
#guard continuingText (include_str "../../../../corpus/constitution-history/edition-2004.txt") " "
#guard continuingText (include_str "../../../../corpus/constitution-history/edition-2018.txt") "　"

private def foreignScope (edit : Norm → Norm) : Option Bool := do
  let r ← row 81 "1" edit
  guard (r.kind == .power && r.who == "中华人民共和国主席" &&
    r.what == "代表中华人民共和国，进行国事活动，接受外国使节；派遣和召回驻外全权代表，批准和废除同外国缔结的条约和重要协定")
  let whole ← if r.cond == ["根据全国人民代表大会常务委员会的决定（派遣和召回驻外全权代表、批准和废除条约和重要协定）"] then some false
    else if r.cond == ["所有行为均须根据全国人民代表大会常务委员会的决定"] then some true else none
  return [true,false].all fun d =>
    foreignPower .president .receiveEnvoy (.ofBool d) .established .established .established == .ofBool (!whole || d) &&
    foreignPower .president .dispatchEnvoy (.ofBool d) .established .established .established == .ofBool d
#guard foreignScope id == some true
#guard foreignScope (fun r => {r with cond := ["所有行为均须根据全国人民代表大会常务委员会的决定"]}) == some false
#guard foreignPower .president .ratifyAgreement .established .established .established .undetermined == .undetermined

private def deputy (edit : Norm → Norm) : Option Bool := do
  let assistance ← row 82 "1" id
  let r ← row 82 "2" edit
  guard (assistance.kind == .duty && assistance.what == "协助主席工作" && assistance.cond.isEmpty &&
    r.kind == .permission && r.who == assistance.who && r.who == "中华人民共和国副主席" && r.cond == ["受主席的委托"])
  let limited ← if r.what == "代行主席的部分职权" then some true else if r.what == "代行主席的全部职权" then some false else none
  return assistsPresident .vicePresident .president && [true,false].all fun inside => entrustedExercise .vicePresident .president .established (.ofBool inside) ==
    .ofBool (!limited || inside)
#guard deputy id == some true
#guard deputy (fun r => {r with what := "代行主席的全部职权"}) == some false
#guard deputy (fun r => {r with cond := []}) == none

private def continuity (edit : Norm → Norm) : Option Bool := do
  let r ← row 83 "1" edit
  guard (r.kind == .other && r.who == "中华人民共和国主席、副主席" && r.cond.isEmpty &&
    r.what == "行使职权到下届全国人民代表大会选出的主席、副主席就职为止")
  let inauguration ← if r.when == "到下届全国人民代表大会选出的主席、副主席就职为止" then some true
    else if r.when == "到选出继任者时为止" then some false else none
  return [true,false].all fun sworn => continuesUntilInauguration (.ofBool sworn) == .ofBool (inauguration && !sworn)
#guard continuity id == some true
#guard continuity (fun r => {r with when := "到选出继任者时为止"}) == some false

private def vacancies (editChair : Norm → Norm) : Option Bool := do
  let v ← row 84 "1" id
  let n ← row 84 "2" id
  let [both,original] ← (src constitution.edition 84 "3").decode some | none
  let chair := editChair original
  guard ([v,n,both,chair].all (·.kind == .procedure) && v.who == "中华人民共和国副主席" &&
    v.what == "继任主席的职位" && v.cond == ["中华人民共和国主席缺位"] &&
    n.who == "全国人民代表大会" && n.what == "补选副主席" && n.cond == ["中华人民共和国副主席缺位"] &&
    both.who == n.who && both.what == "补选主席、副主席" && both.cond == ["中华人民共和国主席、副主席都缺位"] &&
    chair.who == "全国人民代表大会常务委员会委员长" && chair.what == "暂时代理主席职位" &&
    chair.cond == ["主席、副主席都缺位","在补选以前"] && chair.when == "在补选以前")
  return vacancyStep .viceSucceeds .established .negated .undetermined == .established &&
    vacancyStep .electVice .negated .established .undetermined == .established &&
    vacancyStep .electBoth .established .established .negated == .established &&
    vacancyStep .chairActsTemporarily .established .established .negated == .negated
#guard vacancies id == some true
#guard vacancies (fun r => {r with cond := r.cond.take 1}) == none
#guard vacancyStep .chairActsTemporarily .established .undetermined .established == .undetermined
#guard assistsPresident .vicePresident .president && !assistsPresident .president .vicePresident
#guard exercise .president (.appointOrRemove .courtPresident) npcOrgId (fun _ _ => .established) == .negated
#guard exercise .president (.appointOrRemove .premier) npcOrgId (fun _ _ => .established) == .established
#guard exercise .president .promulgate stateCouncilOrgId (fun _ _ => .established) == .negated
#guard candidate .undetermined .negated .established (some 45) == .negated
#guard continuesUntilInauguration .undetermined == .undetermined
#guard entrustedExercise .vicePresident .president .undetermined .established == .undetermined
end NormSemanticsPilot.PresidencyFixtures
