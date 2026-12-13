import CnLawNormVerify.Comparison
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.StandingCommitteeTerm
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeLists

/-! 2004及2018年宪法第68至71条，各项证据分别对应特定议案、调查、报告或材料。 -/
namespace CnLaw.Semantics.Constitution.CommitteeWork
open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority StandingCommitteeTerm

/-! ## 形式化模型 -/

inductive OfficerTask where | preside | convene | assist deriving DecidableEq, Repr
def officerTask (o : Office) : OfficerTask → Bool
  | .preside | .convene => o == .chair
  | .assist => o == .viceChair || o == .secretaryGeneral

def chairMeetingOffices : List Office := [.chair,.viceChair,.secretaryGeneral]
def chairMeetingWork (important daily : FactStatus) := important.and daily

/-- 第69条规定常委会向全国人大负责并报告工作，两项义务的相对机关相同。 -/
inductive Accountability where | beResponsible | reportWork deriving DecidableEq, Repr
def owes (actor recipient : OrgId) (_ : Accountability) :=
  actor == npcscOrgId && recipient == npcOrgId

inductive Specialty where
  | ethnic | law | constitutionAndLaw | finance | educationScienceCultureHealth | foreignAffairs | overseasChinese | other
  deriving DecidableEq, Repr
def establish (edition : CommitteeLists.Edition) (actor : OrgId) (s : Specialty)
    (needed : FactStatus) : FactStatus :=
  if actor != npcOrgId then .negated else
  match s with
  | .other => needed
  | .law => .ofBool (edition == .amended2004)
  | .constitutionAndLaw => .ofBool (edition == .amended2018)
  | _ => .established

def recessLeadership (leader : OrgId) (recess : FactStatus) :=
  (FactStatus.ofBool (leader == npcscOrgId)).and recess

inductive ProposalTask where | research | deliberate | draft deriving DecidableEq, Repr
/-- underLeadership 表示第70条所定全国人大及其常委会的领导关系，不能据此推定需要两份签署。 -/
def committeeProposalTask (_ : ProposalTask) (related underLeadership : FactStatus) :=
  related.and underLeadership

def mayOrganizeInquiry (actor : OrgId) (deemsNecessary specificQuestion : FactStatus) :=
  FactStatus.all [.ofBool (actor == npcOrgId || actor == npcscOrgId), deemsNecessary, specificQuestion]

def inquiryResolution (actor : OrgId) (onThisCommissionReport corresponding : FactStatus) :=
  FactStatus.all [.ofBool (actor == npcOrgId || actor == npcscOrgId), onThisCommissionReport, corresponding]

inductive Supplier where | stateOrgan | socialGroup | citizen | other deriving DecidableEq, Repr
def owesMaterial (supplier : Supplier) (investigating related necessary forThisCommission : FactStatus) :=
  FactStatus.all [.ofBool (supplier != .other), investigating, related, necessary, forThisCommission]

/-! ## 真实抽取回归（参数化） -/
open CnLaw CnLaw.Organization CnLaw.Semantics.Constitution CnLaw.Semantics.OrganizationAuthority CommitteeWork
open NormSemanticsPilot (lookup)
-- Each of these input pairs is assessed for one transaction; either negative
-- premise blocks the express route, and a missing premise alone never grants it.

def committeeWorkNormRegressions (constitution : CnLawNormVerify.Snapshot)
    (edition_2018 edition_2004 : String) : List Bool :=
  let src (a : Nat) (p : String) := lookup ⟨constitution.law,constitution.edition,⟨a,0⟩,p⟩ constitution
  let quotes (a : Nat) (p : String) := (src a p).decode fun rs => some (String.join (rs.map Norm.quote))
  let paragraphs := [(68,"1","第六十八条"),(68,"2",""),(69,"1","第六十九条"),(70,"1","第七十条"),
    (70,"2",""),(71,"1","第七十一条"),(71,"2","")]
  let checkedText (text : String) (old : Bool) :=
    let ls := (((text.splitOn "\n").dropWhile (!·.startsWith "第六十八条")).takeWhile (!·.startsWith "第七十二条"))
    ls.length == paragraphs.length && (ls.zip paragraphs).all fun (line,(a,p,h)) =>
      (quotes a p).any fun q =>
        let q := if old && a == 70 && p == "1" then q.replace "宪法和法律委员会" "法律委员会" else q
        line == (if h.isEmpty then "" else h ++ (if old then " " else "　")) ++ q
  let row (a : Nat) (p : String) (i : Nat) (edit : Norm → Norm) : Option Norm := do
    let rs ← (src a p).decode some
    let n ← rs[i]?
    let r := edit n
    guard (r.quote == n.quote && r.exc.isEmpty && r.scope.isEmpty && r.when.isEmpty && r.refs.isEmpty && r.amt.isEmpty)
    return r
  let office : String → Option StandingCommitteeTerm.Office
    | "全国人民代表大会常务委员会委员长" | "委员长" => some .chair
    | "副委员长" => some .viceChair
    | "秘书长" => some .secretaryGeneral
    | _ => none
  let officers (edit : Norm → Norm) : Option Bool := do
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
  let specialty (edit : Norm → Norm) : Option Bool := do
    let r ← row 70 "1" 0 edit
    guard (r.kind == .power && r.who == "全国人民代表大会" && r.cond.isEmpty)
    let pre := "设立民族委员会、"
    let post := "、财政经济委员会、教育科学文化卫生委员会、外事委员会、华侨委员会和其他需要设立的专门委员会"
    guard (r.what.startsWith pre && r.what.endsWith post)
    let name := ((r.what.dropPrefix pre).dropSuffix post).toString
    let committee ← if name == "宪法和法律委员会" then some Specialty.constitutionAndLaw
      else if name == "法律委员会" then some .law else none
    return establish .amended2018 npcOrgId committee .undetermined == .established
  let proposalWork (edit : Norm → Norm) : Option Bool := do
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
  let accountability (edit : Norm → Norm) : Option Bool := do
    let r ← row 69 "1" 0 edit
    guard (r.who == "全国人民代表大会常务委员会" && r.cond.isEmpty)
    guard (r.kind == .power || r.kind == .duty)
    let target ← if r.what == "对全国人民代表大会负责并报告工作" then some npcOrgId
      else if r.what == "对国务院负责并报告工作" then some stateCouncilOrgId else none
    return r.kind == .duty && [Accountability.beResponsible,.reportWork].all (owes npcscOrgId target)
  let inquiry (edit : Norm → Norm) : Option Bool := do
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
  let material (edit : Norm → Norm) : Option Bool := do
    let r ← row 71 "2" 0 edit
    guard (r.kind == .duty && r.cond == ["调查委员会进行调查的时候"] &&
      r.what == "有义务向调查委员会提供必要的材料")
    let relatedOnly ← if r.who == "一切有关的国家机关、社会团体和公民" then some true
      else if r.who == "一切国家机关、社会团体和公民" then some false else none
    return [Supplier.stateOrgan,.socialGroup,.citizen].all fun s => [true,false].all fun related =>
      owesMaterial s .established (.ofBool related) .established .established == .ofBool (!relatedOnly || related)
  let statuses := [FactStatus.established,.negated,.undetermined]
  [checkedText edition_2018 false,
   checkedText edition_2004 true,
   officers id == some true,
   officers (fun r => {r with who := "副委员长"}) == some false,
   chairMeetingWork .undetermined .established == .undetermined,
   specialty id == some true,
   specialty (fun r => {r with what := r.what.replace "宪法和法律委员会" "法律委员会"}) == some false,
   establish .amended2004 npcOrgId .law .undetermined == .established,
   establish .amended2018 npcOrgId .other .undetermined == .undetermined,
   proposalWork id == some true,
   proposalWork (fun r => {r with what := r.what.replace "有关" "所有"}) == some false,
   proposalWork (fun r => {r with cond := []}) == none,
   accountability id == some true,
   accountability (fun r => {r with kind := .power}) == some false,
   accountability (fun r => {r with what := r.what.replace "全国人民代表大会" "国务院"}) == some false,
   inquiry id == some true,
   inquiry (fun r => {r with who := "全国人民代表大会常务委员会和全国人民代表大会"}) == some true,
   inquiry (fun r => {r with who := r.who ++ "和国务院"}) == some false,
   inquiry (fun r => {r with cond := []}) == none,
   inquiry (fun r => {r with what := r.what.replace "根据调查委员会的报告，" ""}) == none,
   inquiryResolution npcOrgId .undetermined .established == .undetermined,
   material id == some true,
   material (fun r => {r with who := r.who.replace "有关的" ""}) == some false,
   material (fun r => {r with what := r.what.replace "必要的" ""}) == none,
   owesMaterial .citizen .established .established .undetermined .established == .undetermined,
   statuses.all fun necessity => statuses.all fun specific => mayOrganizeInquiry npcscOrgId necessity specific == necessity.and specific,
   statuses.all fun report => statuses.all fun corresponding => inquiryResolution npcOrgId report corresponding == report.and corresponding,
   owesMaterial .stateOrgan .established .established .established .negated == .negated,
   owesMaterial .socialGroup .negated .established .established .established == .negated,
   owesMaterial .other .established .established .established .established == .negated,
   committeeProposalTask .deliberate .established .undetermined == .undetermined,
   recessLeadership npcOrgId .established == .negated]

end CnLaw.Semantics.Constitution.CommitteeWork
