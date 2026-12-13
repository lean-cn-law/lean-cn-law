import CnLawNormVerify.Comparison
import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers

/-! 宪法第75至78条。各谓词核对明文规定的范围；个人身份、实际事件及适用的法定程序须有外部认定。 -/
namespace CnLaw.Semantics.Constitution.DeputyMandate
open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 形式化模型 -/

inductive Conduct where | speech | vote | other deriving DecidableEq, Repr
def meetingProtection (deputy atNpcMeeting : FactStatus) (act : Conduct) :=
  FactStatus.all [deputy, atNpcMeeting, .ofBool (act != .other)]

inductive Duty where
  | observeConstitutionAndLaw | preserveStateSecrets | assistImplementation
  | contactElectingUnit | contactPeople | hearViewsAndRequests | conveyViewsAndRequests | striveToServe
  deriving DecidableEq, Repr

/-- 第76条“在生产、工作和社会活动中”的限定对应协助宪法和法律实施。 -/
def dutyApplies (d : Duty) (deputy inOwnProductionWorkOrSocialActivity : FactStatus) :=
  if d == .assistImplementation then deputy.and inOwnProductionWorkOrSocialActivity else deputy

def supervision (isDeputy electedByThisUnit : FactStatus) := isDeputy.and electedByThisUnit
def mayRecall (isDeputy electedByThisUnit applicableProcedureSatisfied : FactStatus) :=
  (supervision isDeputy electedByThisUnit).and applicableProcedureSatisfied

inductive StatutorySubject where | organization | workingProcedure | other deriving DecidableEq, Repr
/-- 第78条指向法律规定，须核对适用于具体组织安排或工作程序的法律条款。 -/
def statutoryBasis (organ : OrgId) (s : StatutorySubject) (applicableLaw : FactStatus) :=
  (FactStatus.ofBool ((organ == npcOrgId || organ == npcscOrgId) && s != .other)).and applicableLaw


/-! ## 真实抽取回归（参数化） -/
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.DeputyMandate
open NormSemanticsPilot (lookup)


def deputyMandateNormRegressions (constitution : CnLawNormVerify.Snapshot)
    (edition_2018 edition_2004 : String) : List Bool :=
  let src (a : Nat) (p : String) := lookup ⟨constitution.law,constitution.edition,⟨a,0⟩,p⟩ constitution
  let paths := [(75,"1","第七十五条"),(76,"1","第七十六条"),(76,"2",""),(77,"1","第七十七条"),(78,"1","第七十八条")]
  let anchored (text sep : String) :=
    let lines := ((text.splitOn "\n").dropWhile (!·.startsWith "第七十五条")).take 5
    lines.length == paths.length && (lines.zip paths).all fun (line,(a,p,h)) =>
      ((src a p).decode (some ∘ String.join ∘ List.map Norm.quote)).any fun q =>
        line == (if h.isEmpty then "" else h ++ sep) ++ q
  let row (a : Nat) (p : String) (i : Nat) (edit : Norm → Norm) : Option Norm := do
    let rs ← (src a p).decode some
    let n ← rs[i]?
    let r := edit n
    guard (r.quote == n.quote && r.exc.isEmpty && r.scope.isEmpty && r.when.isEmpty && r.amt.isEmpty && r.refs.isEmpty)
    return r
  let protection (edit : Norm → Norm) : Option Bool := do
    let r ← row 75 "1" 0 edit
    guard (r.kind == .exemption && r.who == "全国人民代表大会代表" && r.what == "发言和表决不受法律追究")
    let restricted ← if r.cond == ["在全国人民代表大会各种会议上"] then some true
      else if r.cond == ["在任何场合"] then some false else none
    return [true,false].all fun inside => [Conduct.speech,.vote].all fun c =>
      meetingProtection .established (.ofBool inside) c == .ofBool (!restricted || inside)
  let duties (readQuote : Bool) (edit : Norm → Norm) (editPublic : Norm → Norm := id) : Option Bool := do
    let r ← row 76 "1" 0 edit
    let publicWork ← row 76 "2" 0 editPublic
    guard (r.kind == .duty && publicWork.kind == .duty && r.who == "全国人民代表大会代表" &&
      publicWork.who == r.who && publicWork.cond.isEmpty &&
      publicWork.what == "同原选举单位和人民保持密切的联系，听取和反映人民的意见和要求，努力为人民服务" &&
      r.what == "模范地遵守宪法和法律，保守国家秘密，协助宪法和法律的实施" &&
      r.cond == ["在自己参加的生产、工作和社会活动中"])
    guard (readQuote && r.quote == "全国人民代表大会代表必须模范地遵守宪法和法律，保守国家秘密，并且在自己参加的生产、工作和社会活动中，协助宪法和法律的实施。")
    return [false,true].all fun active =>
      dutyApplies .assistImplementation .established (.ofBool active) == .ofBool active &&
      [Duty.observeConstitutionAndLaw,.preserveStateSecrets,.contactElectingUnit,.contactPeople,
        .hearViewsAndRequests,.conveyViewsAndRequests,.striveToServe].all fun d =>
          dutyApplies d .established (.ofBool active) == .established
  let recallScope (edit : Norm → Norm) : Option Bool := do
    let s ← row 77 "1" 0 id
    let r ← row 77 "1" 1 edit
    guard (s.kind == .duty && s.who == "全国人民代表大会代表" && s.what == "受原选举单位的监督" &&
      s.cond.isEmpty && r.kind == .power && r.cond.isEmpty)
    let original ← if r.who == "原选举单位" && r.what == "依照法律规定的程序罢免本单位选出的代表" then some true
      else if r.who == "任一选举单位" && r.what == "依照法律规定的程序罢免任何代表" then some false else none
    return [false,true].all fun elected => [false,true].all fun lawful =>
      supervision .established (.ofBool elected) == .ofBool elected &&
      mayRecall .established (.ofBool elected) (.ofBool lawful) == .ofBool ((!original || elected) && lawful)
  let basis (edit : Norm → Norm) : Option Bool := do
    let r ← row 78 "1" 0 edit
    guard (r.kind == .other && r.cond.isEmpty && r.who == "全国人民代表大会和全国人民代表大会常务委员会")
    let statutory ← if r.what == "组织和工作程序由法律规定" then some true
      else if r.what == "组织和工作程序由内部通知规定" then some false else none
    return [npcOrgId,npcscOrgId].all fun org => [StatutorySubject.organization,.workingProcedure].all fun s =>
      statutoryBasis org s (.ofBool statutory) == .established
  [anchored edition_2018 "　",
   anchored edition_2004 " ",
   protection id == some true,
   protection (fun r => {r with cond := ["在任何场合"]}) == some false,
   protection (fun r => {r with cond := []}) == none,
   meetingProtection .established .established .other == .negated,
   duties true id == some true,
   duties false id == none,
   duties true (fun r => {r with what := r.what.replace "保守国家秘密，" ""}) == none,
   duties true id (fun r => {r with what := r.what.replace "听取和反映" "听取"}) == none,
   duties true id (fun r => {r with cond := ["仅在会议期间"]}) == none,
   protection (fun r => {r with exc := ["另有例外"]}) == none,
   dutyApplies .assistImplementation .established .undetermined == .undetermined,
   dutyApplies .preserveStateSecrets .established .undetermined == .established,
   recallScope id == some true,
   recallScope (fun r => {r with who := "任一选举单位", what := "依照法律规定的程序罢免任何代表"}) == some false,
   recallScope (fun r => {r with what := r.what.replace "依照法律规定的程序" ""}) == none,
   mayRecall .established .established .undetermined == .undetermined,
   basis id == some true,
   basis (fun r => {r with what := "组织和工作程序由内部通知规定"}) == some false,
   statutoryBasis npcscOrgId .workingProcedure .undetermined == .undetermined,
   statutoryBasis stateCouncilOrgId .organization .established == .negated]

end CnLaw.Semantics.Constitution.DeputyMandate
