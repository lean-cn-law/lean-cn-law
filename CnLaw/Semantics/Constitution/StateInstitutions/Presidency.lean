import CnLawNormVerify.Comparison
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Personnel
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.StandingCommitteeTerm

/-! 宪法第79至84条。第79条分别规定选举资格和任期；第80条所列行为须有相应机关的决定。 -/
namespace CnLaw.Semantics.Constitution.Presidency
open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority CnLaw.Semantics.ComparisonConditions

/-! ## 形式化模型 -/

def minimumAge : Bound := ⟨.ge,45,.count,⟨"candidate","completed years of age"⟩⟩

def candidate (prcCitizen voteRight standRight : FactStatus) (age : Option Nat) :=
  FactStatus.all [prcCitizen,voteRight,standRight,
    (age.map (fun a => FactStatus.ofBool (minimumAge.holds a))).getD .undetermined]

/-- 这里只核对所引版本第79条第三款明定的连续任职届数；某版未列上限，仍须另查个案资格。 -/
inductive Edition where | enacted1982 | amended2004 | amended2018 deriving DecidableEq, Repr
def consecutiveCeiling : Edition → Option Nat
  | .enacted1982 | .amended2004 => some 2
  | .amended2018 => none

def satisfiesExpressCeiling (e : Edition) (terms : Nat) :=
  (consecutiveCeiling e).map (fun n => decide (terms ≤ n))

abbrev sameTerm := StandingCommitteeTerm.sameTerm

inductive Act where
  | promulgate | appointOrRemove (office : Personnel.Office) | awardHonor | issuePardon
  | announceEmergency | announceWarState | issueMobilization
  deriving DecidableEq, Repr

/-- 证据须针对该行为及其对象，并证明有权机关作出了适用的决定。第80条列出决定机关，具体事项上的权限须另查依据。 -/
def exercise (office : Personnel.Office) (act : Act) (issuer : OrgId)
    (applicableDecision : OrgId → Act → FactStatus) : FactStatus :=
  let listed := match act with
    | .appointOrRemove o => [Personnel.Office.premier,.vicePremier,.stateCouncillor,
        .minister,.commissionDirector,.auditorGeneral,.secretaryGeneral].contains o
    | _ => true
  (FactStatus.ofBool (office == .president && listed && (issuer == npcOrgId || issuer == npcscOrgId))).and
    (applicableDecision issuer act)
inductive ForeignAct where
  | representState | conductStateAffairs | receiveEnvoy | dispatchEnvoy | recallEnvoy
  | ratifyTreaty | abrogateTreaty | ratifyAgreement | abrogateAgreement
  deriving DecidableEq, Repr

/-- 第81条的代表身份、外国相对方及协定重要性均须针对具体对象核定，决定也须适用于该行为。 -/
def foreignPower (office : Personnel.Office) (act : ForeignAct)
    (committeeDecision plenipotentiary concludedWithForeignState important : FactStatus) :=
  (FactStatus.ofBool (office == .president)).and <| match act with
    | .representState | .conductStateAffairs | .receiveEnvoy => .established
    | .dispatchEnvoy | .recallEnvoy => committeeDecision.and plenipotentiary
    | .ratifyTreaty | .abrogateTreaty => committeeDecision.and concludedWithForeignState
    | .ratifyAgreement | .abrogateAgreement => FactStatus.all [committeeDecision,concludedWithForeignState,important]

/-- 第82条区分协助主席工作与受委托代行主席的部分职权。 -/
def assistsPresident (helper recipient : Personnel.Office) := helper == .vicePresident && recipient == .president

def entrustedExercise (office entrustingOffice : Personnel.Office) (entrusted withinPartialScope : FactStatus) :=
  FactStatus.all [.ofBool (office == .vicePresident && entrustingOffice == .president), entrusted, withinPartialScope]

/-- 第83条以新一届全国人大选出的主席、副主席就职作为上一届继续行使职权的终点。 -/
def continuesUntilInauguration (successorElectedByNextNpcAndInOffice : FactStatus) :=
  successorElectedByNextNpcAndInOffice.not

inductive VacancyStep where | viceSucceeds | electVice | electBoth | chairActsTemporarily
  deriving DecidableEq, Repr

/-- 第84条临时代行主席职位者为全国人大常委会委员长；末项输入指主席、副主席均缺位时的补选。 -/
def vacancyStep (step : VacancyStep) (presidentVacant viceVacant electionPending : FactStatus) :=
  match step with
  | .viceSucceeds => presidentVacant.and viceVacant.not
  | .electVice => viceVacant.and presidentVacant.not
  | .electBoth => presidentVacant.and viceVacant
  | .chairActsTemporarily => FactStatus.all [presidentVacant,viceVacant,electionPending]


/-! ## 真实抽取回归（参数化） -/
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.Presidency
open NormSemanticsPilot (lookup)
-- 同一届数下，由正文独立给出预期；注入沿用旧限额的模型应在新版失配。

def presidencyNormRegressions (constitution : CnLawNormVerify.Snapshot)
    (edition_1982 edition_2004 edition_2018 amendment_2018 : String) : List Bool :=
  let src (edition : String) (a : Nat) (p : String) :=
    lookup ⟨constitution.law,edition,⟨a,0⟩,p⟩ constitution
  let row (a : Nat) (p : String) (edit : Norm → Norm) : Option Norm := do
    let [n] ← (src constitution.edition a p).decode some | none
    let r := edit n
    guard (r.quote == n.quote && r.scope.isEmpty && r.exc.isEmpty && (a == 83 || r.when.isEmpty) && r.refs.isEmpty)
    return r
  let term := "中华人民共和国主席、副主席每届任期同全国人民代表大会每届任期相同"
  let previous := term ++ "，连续任职不得超过两届。"
  let termLine (text : String) :=
    (((text.splitOn "\n").dropWhile (!·.startsWith "第七十九条"))[2]?)
  let termAmendment (evaluate : Edition → Nat → Option Bool) (edition : Edition)
      (text : String) (terms : Nat) : Option Bool := do
    let clause ← termLine text
    let expected : Option Bool ← if clause == previous then some (some (decide (terms ≤ 2)))
      else if clause == term ++ "。" then some none else none
    return evaluate edition terms == expected
  let eligibility (edit : Norm → Norm) : Option Bool := do
    let r ← row 79 "2" edit
    guard (r.kind == .permission && r.who == "有选举权和被选举权的年满四十五周岁的中华人民共和国公民" &&
      r.what == "可以被选为中华人民共和国主席、副主席" && r.amt == "年满四十五周岁")
    let conditions := ["有选举权和被选举权","年满四十五周岁","中华人民共和国公民"]
    let alternatives ← if decide (r.cond.Perm conditions) then some false
      else if decide (r.cond.Perm ["有选举权或者被选举权","年满四十五周岁","中华人民共和国公民"]) then some true else none
    return [true,false].all fun citizen => [true,false].all fun vote => [true,false].all fun stand =>
      [44,45,46].all fun age => candidate (.ofBool citizen) (.ofBool vote) (.ofBool stand) (some age) ==
        .ofBool (citizen && (if alternatives then vote || stand else vote && stand) && age ≥ 45)
  let actText := "公布法律，任免国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长，授予国家的勋章和荣誉称号，发布特赦令，宣布进入紧急状态，宣布战争状态，发布动员令"
  let basis := "根据全国人民代表大会的决定和全国人民代表大会常务委员会的决定"
  let promulgation (edit : Norm → Norm) : Option Bool := do
    let r ← row 80 "1" edit
    guard (r.kind == .power && r.who == "中华人民共和国主席" && r.what == actText && r.amt.isEmpty)
    let independent ← if r.cond == [basis] then some false else if r.cond == ["主席自行决定"] then some true else none
    return [npcOrgId,npcscOrgId].all fun org => [false,true].all fun evidence =>
      exercise .president .promulgate org (fun _ _ => .ofBool evidence) == .ofBool (independent || evidence)
  let historical (text sep third : String) := Id.run do
    let ls := ((text.splitOn "\n").dropWhile (!·.startsWith "第七十九条")).take 4
    return ls == ["第七十九条" ++ sep ++ "中华人民共和国主席、副主席由全国人民代表大会选举。",
      "有选举权和被选举权的年满四十五周岁的中华人民共和国公民可以被选为中华人民共和国主席、副主席。",
      third, "第八十条" ++ sep ++ "中华人民共和国主席" ++ basis ++ "，" ++ actText ++ "。"]
  let institutional : Option Bool := do
    let e ← row 79 "1" id
    let t ← row 79 "3" id
    guard (e.kind == .procedure && e.what == "选举中华人民共和国主席、副主席" && e.cond.isEmpty &&
      t.kind == .other && t.who == "中华人民共和国主席、副主席" && t.cond.isEmpty &&
      t.what == "每届任期同全国人民代表大会每届任期相同" && t.quote == term ++ "。")
    return e.who == "全国人民代表大会" && [Personnel.Office.president,.vicePresident].all fun o =>
      (Personnel.selection o).actor == npcOrgId && (Personnel.selection o).action == .elect
  let continuingText (text sep : String) := Id.run do
    let paths := [(81,"1","第八十一条"),(82,"1","第八十二条"),(82,"2",""),(83,"1","第八十三条"),
      (84,"1","第八十四条"),(84,"2",""),(84,"3","")]
    let ls := ((text.splitOn "\n").dropWhile (!·.startsWith "第八十一条")).take paths.length
    return ls.length == paths.length && (ls.zip paths).all fun (line,(a,p,h)) =>
      ((src constitution.edition a p).decode fun rs =>
        if a == 84 && p == "3" then (rs.head?).map Norm.quote else some (String.join (rs.map Norm.quote))).any fun q =>
        line == (if h.isEmpty then "" else h ++ sep) ++ q
  let foreignScope (edit : Norm → Norm) : Option Bool := do
    let r ← row 81 "1" edit
    guard (r.kind == .power && r.who == "中华人民共和国主席" &&
      r.what == "代表中华人民共和国，进行国事活动，接受外国使节；派遣和召回驻外全权代表，批准和废除同外国缔结的条约和重要协定")
    let whole ← if r.cond == ["根据全国人民代表大会常务委员会的决定（派遣和召回驻外全权代表、批准和废除条约和重要协定）"] then some false
      else if r.cond == ["所有行为均须根据全国人民代表大会常务委员会的决定"] then some true else none
    return [true,false].all fun d =>
      foreignPower .president .receiveEnvoy (.ofBool d) .established .established .established == .ofBool (!whole || d) &&
      foreignPower .president .dispatchEnvoy (.ofBool d) .established .established .established == .ofBool d
  let deputy (edit : Norm → Norm) : Option Bool := do
    let assistance ← row 82 "1" id
    let r ← row 82 "2" edit
    guard (assistance.kind == .duty && assistance.what == "协助主席工作" && assistance.cond.isEmpty &&
      r.kind == .permission && r.who == assistance.who && r.who == "中华人民共和国副主席" && r.cond == ["受主席的委托"])
    let limited ← if r.what == "代行主席的部分职权" then some true else if r.what == "代行主席的全部职权" then some false else none
    return assistsPresident .vicePresident .president && [true,false].all fun inside => entrustedExercise .vicePresident .president .established (.ofBool inside) ==
      .ofBool (!limited || inside)
  let continuity (edit : Norm → Norm) : Option Bool := do
    let r ← row 83 "1" edit
    guard (r.kind == .other && r.who == "中华人民共和国主席、副主席" && r.cond.isEmpty &&
      r.what == "行使职权到下届全国人民代表大会选出的主席、副主席就职为止")
    let inauguration ← if r.when == "到下届全国人民代表大会选出的主席、副主席就职为止" then some true
      else if r.when == "到选出继任者时为止" then some false else none
    return [true,false].all fun sworn => continuesUntilInauguration (.ofBool sworn) == .ofBool (inauguration && !sworn)
  let vacancies (editChair : Norm → Norm) : Option Bool := do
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
  [termLine edition_1982 == some previous,
   termLine edition_2004 == some previous,
   termLine edition_2018 == some (term ++ "。"),
   amendment_2018.contains ("宪法第七十九条第三款“" ++ previous ++ "”修改为：“" ++ term ++ "。”"),
   satisfiesExpressCeiling .enacted1982 2 == some true,
   satisfiesExpressCeiling .amended2004 3 == some false,
   satisfiesExpressCeiling .amended2018 3 == none,
   src "2004-03-14" 79 "3" == .unavailableEdition,
   termAmendment satisfiesExpressCeiling .amended2004 edition_2004 3 == some true,
   termAmendment satisfiesExpressCeiling .amended2018 edition_2018 3 == some true,
   termAmendment (fun _ => satisfiesExpressCeiling .amended2004) .amended2018 edition_2018 3 == some false,
   termAmendment satisfiesExpressCeiling .amended2018 "" 3 == none,
   eligibility id == some true,
   eligibility (fun r => {r with cond := r.cond.reverse}) == some true,
   eligibility (fun r => {r with cond := r.cond.map (·.replace "权和被" "权或者被")}) == some false,
   eligibility (fun r => {r with cond := r.cond.take 2}) == none,
   candidate .established .established .established none == .undetermined,
   promulgation id == some true,
   promulgation (fun r => {r with cond := ["主席自行决定"]}) == some false,
   promulgation (fun r => {r with cond := []}) == none,
   exercise .president .promulgate npcOrgId (fun _ _ => .undetermined) == .undetermined,
   exercise .president .promulgate npcOrgId (fun _ a => if a == .issuePardon then .established else .undetermined) == .undetermined,
   exercise .vicePresident .promulgate npcOrgId (fun _ _ => .established) == .negated,
   historical edition_2004 " " previous,
   historical edition_2018 "　" (term ++ "。"),
   institutional == some true,
   sameTerm 5 5 && !sameTerm 4 5,
   continuingText edition_2004 " ",
   continuingText edition_2018 "　",
   foreignScope id == some true,
   foreignScope (fun r => {r with cond := ["所有行为均须根据全国人民代表大会常务委员会的决定"]}) == some false,
   foreignPower .president .ratifyAgreement .established .established .established .undetermined == .undetermined,
   deputy id == some true,
   deputy (fun r => {r with what := "代行主席的全部职权"}) == some false,
   deputy (fun r => {r with cond := []}) == none,
   continuity id == some true,
   continuity (fun r => {r with when := "到选出继任者时为止"}) == some false,
   vacancies id == some true,
   vacancies (fun r => {r with cond := r.cond.take 1}) == none,
   vacancyStep .chairActsTemporarily .established .undetermined .established == .undetermined,
   assistsPresident .vicePresident .president && !assistsPresident .president .vicePresident,
   exercise .president (.appointOrRemove .courtPresident) npcOrgId (fun _ _ => .established) == .negated,
   exercise .president (.appointOrRemove .premier) npcOrgId (fun _ _ => .established) == .established,
   exercise .president .promulgate stateCouncilOrgId (fun _ _ => .established) == .negated,
   candidate .undetermined .negated .established (some 45) == .negated,
   continuesUntilInauguration .undetermined == .undetermined,
   entrustedExercise .vicePresident .president .undetermined .established == .undetermined]

end CnLaw.Semantics.Constitution.Presidency
