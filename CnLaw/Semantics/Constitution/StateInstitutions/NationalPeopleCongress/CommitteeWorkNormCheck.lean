-- @norm-verify-advisory
import CnLaw.Semantics.Constitution.NormSource2018
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeWork

namespace NormSemanticsPilot.CommitteeWorkFixtures
open CnLaw CnLaw.Organization CnLaw.Semantics.Constitution CnLaw.Semantics.OrganizationAuthority CommitteeWork

private def src (a : Nat) (p : String) := lookup ⟨constitution.law,constitution.edition,⟨a,0⟩,p⟩ constitution
private def quotes (a : Nat) (p : String) := (src a p).decode fun rs => some (String.join (rs.map Norm.quote))
private def paragraphs := [(68,"1","第六十八条"),(68,"2",""),(69,"1","第六十九条"),(70,"1","第七十条"),
  (70,"2",""),(71,"1","第七十一条"),(71,"2","")]
private def checkedText (text : String) (old : Bool) :=
  let ls := (((text.splitOn "\n").dropWhile (!·.startsWith "第六十八条")).takeWhile (!·.startsWith "第七十二条"))
  ls.length == paragraphs.length && (ls.zip paragraphs).all fun (line,(a,p,h)) =>
    (quotes a p).any fun q =>
      let q := if old && a == 70 && p == "1" then q.replace "宪法和法律委员会" "法律委员会" else q
      line == (if h.isEmpty then "" else h ++ (if old then " " else "　")) ++ q
#guard checkedText (include_str "../../../../../corpus/constitution-history/edition-2018.txt") false
#guard checkedText (include_str "../../../../../corpus/constitution-history/edition-2004.txt") true

private def row (a : Nat) (p : String) (i : Nat) (edit : Norm → Norm) : Option Norm := do
  let rs ← (src a p).decode some
  let n ← rs[i]?
  let r := edit n
  guard (r.quote == n.quote && r.exc.isEmpty && r.scope.isEmpty && r.when.isEmpty && r.refs.isEmpty && r.amt.isEmpty)
  return r

private def office : String → Option StandingCommitteeTerm.Office
  | "全国人民代表大会常务委员会委员长" | "委员长" => some .chair
  | "副委员长" => some .viceChair
  | "秘书长" => some .secretaryGeneral
  | _ => none

private def officers (edit : Norm → Norm) : Option Bool := do
  let leader ← row 68 "1" 0 edit
  let assistants ← row 68 "1" 1 id
  let meeting ← row 68 "2" 0 id
  guard (leader.kind == .power && assistants.kind == .duty && meeting.kind == .procedure &&
    [leader,assistants,meeting].all (·.cond.isEmpty) &&
    leader.what == "主持全国人民代表大会常务委员会的工作，召集全国人民代表大会常务委员会会议" &&
    assistants.what == "协助委员长工作" && meeting.what == "组成委员长会议，处理全国人民代表大会常务委员会的重要日常工作")
  let head ← office leader.who
  let aides ← (assistants.who.splitOn "、").mapM office
  let members ← (meeting.who.splitOn "、").mapM office
  return officerTask head .preside && officerTask head .convene && aides.all (officerTask · .assist) &&
    decide (members.Perm chairMeetingOffices)
#guard officers id == some true
#guard officers (fun r => {r with who := "副委员长"}) == some false
#guard chairMeetingWork .undetermined .established == .undetermined

private def specialty (edit : Norm → Norm) : Option Bool := do
  let r ← row 70 "1" 0 edit
  guard (r.kind == .power && r.who == "全国人民代表大会" && r.cond.isEmpty)
  let pre := "设立民族委员会、"
  let post := "、财政经济委员会、教育科学文化卫生委员会、外事委员会、华侨委员会和其他需要设立的专门委员会"
  guard (r.what.startsWith pre && r.what.endsWith post)
  let name := ((r.what.dropPrefix pre).dropSuffix post).toString
  let committee ← if name == "宪法和法律委员会" then some Specialty.constitutionAndLaw
    else if name == "法律委员会" then some .law else none
  return establish .amended2018 npcOrgId committee .undetermined == .established
#guard specialty id == some true
#guard specialty (fun r => {r with what := r.what.replace "宪法和法律委员会" "法律委员会"}) == some false
#guard establish .amended2004 npcOrgId .law .undetermined == .established
#guard establish .amended2018 npcOrgId .other .undetermined == .undetermined

private def proposalWork (edit : Norm → Norm) : Option Bool := do
  let leader ← row 70 "1" 1 id
  let r ← row 70 "2" 0 edit
  guard (leader.kind == .procedure && leader.who == "各专门委员会" &&
    leader.what == "受全国人民代表大会常务委员会的领导" && leader.cond == ["在全国人民代表大会闭会期间"] &&
    r.kind == .duty && r.who == "各专门委员会" && r.cond == ["在全国人民代表大会和全国人民代表大会常务委员会领导下"])
  let relatedOnly ← if r.what == "研究、审议和拟订有关议案" then some true
    else if r.what == "研究、审议和拟订所有议案" then some false else none
  return recessLeadership npcscOrgId .established == .established &&
    [ProposalTask.research,.deliberate,.draft].all fun t => [true,false].all fun related =>
      committeeProposalTask t (.ofBool related) .established == .ofBool (!relatedOnly || related)
#guard proposalWork id == some true
#guard proposalWork (fun r => {r with what := r.what.replace "有关" "所有"}) == some false
#guard proposalWork (fun r => {r with cond := []}) == none

private def accountability (edit : Norm → Norm) : Option Bool := do
  let r ← row 69 "1" 0 edit
  guard (r.who == "全国人民代表大会常务委员会" && r.cond.isEmpty)
  guard (r.kind == .power || r.kind == .duty)
  let target ← if r.what == "对全国人民代表大会负责并报告工作" then some npcOrgId
    else if r.what == "对国务院负责并报告工作" then some stateCouncilOrgId else none
  return r.kind == .duty && [Accountability.beResponsible,.reportWork].all (owes npcscOrgId target)
#guard accountability id == some true
#guard accountability (fun r => {r with kind := .power}) == some false
#guard accountability (fun r => {r with what := r.what.replace "全国人民代表大会" "国务院"}) == some false

private def inquiry (edit : Norm → Norm) : Option Bool := do
  let r ← row 71 "1" 0 edit
  guard (r.kind == .power && r.cond == ["认为必要的时候"] &&
    r.what == "组织关于特定问题的调查委员会，并且根据调查委员会的报告，作出相应的决议")
  let actors ← (r.who.splitOn "和").mapM fun name =>
    if name == "全国人民代表大会" then some npcOrgId
    else if name == "全国人民代表大会常务委员会" then some npcscOrgId
    else if name == "国务院" then some stateCouncilOrgId else none
  return [npcOrgId,npcscOrgId,stateCouncilOrgId].all fun actor =>
    mayOrganizeInquiry actor .established .established == .ofBool (actors.contains actor) &&
      inquiryResolution actor .established .established == .ofBool (actors.contains actor)
#guard inquiry id == some true
#guard inquiry (fun r => {r with who := "全国人民代表大会常务委员会和全国人民代表大会"}) == some true
#guard inquiry (fun r => {r with who := r.who ++ "和国务院"}) == some false
#guard inquiry (fun r => {r with cond := []}) == none
#guard inquiry (fun r => {r with what := r.what.replace "根据调查委员会的报告，" ""}) == none
#guard inquiryResolution npcOrgId .undetermined .established == .undetermined

private def material (edit : Norm → Norm) : Option Bool := do
  let r ← row 71 "2" 0 edit
  guard (r.kind == .duty && r.cond == ["调查委员会进行调查的时候"] &&
    r.what == "有义务向调查委员会提供必要的材料")
  let relatedOnly ← if r.who == "一切有关的国家机关、社会团体和公民" then some true
    else if r.who == "一切国家机关、社会团体和公民" then some false else none
  return [Supplier.stateOrgan,.socialGroup,.citizen].all fun s => [true,false].all fun related =>
    owesMaterial s .established (.ofBool related) .established .established == .ofBool (!relatedOnly || related)
#guard material id == some true
#guard material (fun r => {r with who := r.who.replace "有关的" ""}) == some false
#guard material (fun r => {r with what := r.what.replace "必要的" ""}) == none
#guard owesMaterial .citizen .established .established .undetermined .established == .undetermined
private def statuses := [FactStatus.established,.negated,.undetermined]

-- Each of these input pairs is assessed for one transaction; either negative
-- premise blocks the express route, and a missing premise alone never grants it.
#guard statuses.all fun necessity => statuses.all fun specific =>
  mayOrganizeInquiry npcscOrgId necessity specific == necessity.and specific
#guard statuses.all fun report => statuses.all fun corresponding =>
  inquiryResolution npcOrgId report corresponding == report.and corresponding
#guard owesMaterial .stateOrgan .established .established .established .negated == .negated
#guard owesMaterial .socialGroup .negated .established .established .established == .negated
#guard owesMaterial .other .established .established .established .established == .negated
#guard committeeProposalTask .deliberate .established .undetermined == .undetermined
#guard recessLeadership npcOrgId .established == .negated
end NormSemanticsPilot.CommitteeWorkFixtures
