import CnLawNormVerify.Comparison
import CnLaw.Semantics.Constitutional.Organization.Authority
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.LegislativePowers
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.ListedPowers

/-! 宪法（2018年3月11日修正）第62条立法与列举职权、第64条修宪提议与表决门槛的独立核验回归。
第64条第1款同时核对结构化抽取的修宪提议主体/五分之一以上门槛与全国人民代表大会全体代表三分之二以上通过门槛，
不再将通过门槛退化为仅凭引句后缀补足。 -/
namespace CnLawNormVerify.LegislativePowersReview

open CnLaw CnLawNormVerify CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.LegislativePowers

private def src (constitution : Snapshot) (article : Nat) (paragraph := "1") : Lookup :=
  lookup ⟨.registered constitution.law, constitution.edition, ArticleId.ordinary article, paragraph⟩ constitution

private def clean (r : Norm) : Bool :=
  r.exc.isEmpty && r.cond.isEmpty && r.scope.isEmpty && r.when.isEmpty && r.refs.isEmpty

private def grant (label : String) (rs : List Norm) : Option (OrgId × List Function) := do
  let [r] := rs.filter (fun n => n.quote.startsWith label) | none
  guard (clean r && r.amt.isEmpty && r.kind == .power)
  let actor ← match r.who with
    | "全国人民代表大会" => some npcOrgId
    | "全国人民代表大会常务委员会" => some npcscOrgId
    | _ => none
  let actions ← match r.what with
    | "修改宪法" => some [.amendConstitution]
    | "监督宪法的实施" => some [.superviseImplementation]
    | "制定和修改刑事、民事、国家机构的和其他的基本法律" => some [.enactBasicLaw, .amendBasicLaw]
    | _ => none
  return (actor, actions)

private def agrees (constitution : Snapshot) (label : String) (actions : List Function) : Bool := Id.run do
  let some (actor, extracted) := (src constitution 62).decode (grant label) | return false
  return decide (actions = extracted) && actions.all (fun f => holder f == some actor)

private def art64p1Norm : Norm :=
  ⟨.procedure,
   "全国人民代表大会常务委员会或者五分之一以上的全国人民代表大会代表；全国人民代表大会",
   "提议修改宪法，并由全国人民代表大会以全体代表的三分之二以上的多数通过",
   [], [], "", "五分之一以上；三分之二以上", "", [],
   "宪法的修改，由全国人民代表大会常务委员会或者五分之一以上的全国人民代表大会代表提议，并由全国人民代表大会以全体代表的三分之二以上的多数通过。"⟩

private def proposalStructuredOk (r : Norm) : Bool :=
  clean r && r.kind == .procedure &&
    r.what == "提议修改宪法，并由全国人民代表大会以全体代表的三分之二以上的多数通过" &&
    r.who == "全国人民代表大会常务委员会或者五分之一以上的全国人民代表大会代表；全国人民代表大会" &&
    r.amt == "五分之一以上；三分之二以上"

private def proposal (byCommittee : Bool) (n total : Nat) : List Norm → Option Bool
  | [r] =>
    if proposalStructuredOk r then
      some (byCommittee || (total > 0 && n ≤ total && total ≤ n * 5))
    else none
  | _ => none

example (committee : Bool) (n total : Nat) :
    proposal committee n total [art64p1Norm] = some (amendmentProposal committee n total) := by
  simp only [proposal, proposalStructuredOk, clean, art64p1Norm, List.isEmpty_nil,
    beq_self_eq_true, Bool.and_self, amendmentProposal, Nat.mul_comm 5 n]
  rfl

private def vote (yes total : Nat) : List Norm → Option Bool
  | [r] => do
    guard (clean r && r.kind == .procedure)
    let valid := total > 0 && yes ≤ total
    if r.who == "全国人民代表大会" && r.what == "以全体代表的过半数通过法律和其他议案" &&
        r.amt == "过半数" then
      return valid && 2 * yes > total
    let [_, adoptWho] := r.who.splitOn "；" | none
    let [_, adoptWhat] := r.what.splitOn "，" | none
    let [_, adoptAmt] := r.amt.splitOn "；" | none
    guard (adoptWho == "全国人民代表大会" &&
      adoptWhat == "并由全国人民代表大会以全体代表的三分之二以上的多数通过" &&
      adoptAmt == "三分之二以上")
    return valid && 3 * yes ≥ 2 * total
  | _ => none

private def articleLines (text heading nextHeading : String) : Option (List String) := do
  let [_, tail] := text.splitOn heading | none
  let [body, _] := tail.splitOn nextHeading | none
  return (body.trimAscii.toString.splitOn "\n").filter (!·.isEmpty)

private def grantQuote (constitution : Snapshot) (edition2018 label : String) : Option Bool := do
  let lines ← articleLines edition2018 "第六十二条" "第六十三条"
  let [line] := lines.filter (·.startsWith label) | none
  let rules ← (src constitution 62).decode some
  let [r] := rules.filter (fun n => n.quote.startsWith label) | none
  return r.quote == line

section Listed
open CnLaw.Semantics.Constitution.ListedPowers

private def listedRecord (label : String) (rules : List Norm) : Option Norm := do
  let [r] := rules.filter (fun n => n.quote.startsWith label) | none
  guard (clean r && r.amt.isEmpty && r.kind == .power && r.who == "全国人民代表大会")
  return r

private def completeQuotes (constitution : Snapshot) (edition2018 : String)
    (edit : List Norm → List Norm) : Option Bool := do
  let _ :: items ← articleLines edition2018 "第六十二条" "第六十三条" | none
  let rs ← (src constitution 62).decode some
  return (edit rs).map Norm.quote == items

-- Synthetic assessment applies to one named matter only; the residual text grants
-- no answer about either test matter on its own.
private def assessed (m : String) : FactStatus :=
  if m == "fixture-A" then .established else .undetermined

def legislativeFixturesRegressions (constitution : Snapshot) (edition2018 : String) : List Bool :=
  [agrees constitution "（一）" [.amendConstitution],
   agrees constitution "（二）" [.superviseImplementation],
   agrees constitution "（三）" [.enactBasicLaw, .amendBasicLaw],
   !agrees constitution "（二）" [.amendConstitution],
   !agrees constitution "（三）" [.enactBasicLaw],
   src constitution 64 == .found [art64p1Norm],
   vote 4 6 [{ art64p1Norm with amt := "五分之一以上" }] == none,
   (src constitution 64).agreesWith (vote 4 6) (adoptedByVote .constitutionalAmendment npcOrgId 4 6) == some true,
   (src constitution 64).decode (vote 3 6) == some false,
   (src constitution 64 "2").agreesWith (vote 3 6) (adoptedByVote .lawOrOtherBill npcOrgId 3 6) == some true,
   (src constitution 64 "2").decode (vote 4 6) == some true,
   adoptedByVote .constitutionalAmendment npcscOrgId 4 6 == false,
   ["（一）", "（二）", "（三）"].all (fun label => grantQuote constitution edition2018 label == some true),
   (do
     let lines ← articleLines edition2018 "第六十四条　" "第六十五条"
     let [a] ← (src constitution 64).decode some | none
     let [b] ← (src constitution 64 "2").decode some | none
     return lines == [a.quote, b.quote]) == some true,
   listed npcOrgId .approve .sarEstablishment .established == .negated,
   listed npcOrgId .change .standingCommitteeDecision .undetermined == .undetermined,
   listed npcscOrgId .revoke .standingCommitteeDecision .established == .negated,
   completeQuotes constitution edition2018 id == some true,
   completeQuotes constitution edition2018 (fun rs => rs.filter (fun r => !r.quote.startsWith "（十三）")) == some false,
   completeQuotes constitution edition2018 (fun rs => rs ++ rs.filter (fun r => r.quote.startsWith "（十三）")) == some false,
   (src constitution 62).decode (fun rs => (listedRecord "（十六）" rs).map Norm.what) ==
     some "应当由最高国家权力机关行使的其他职权",
   otherPower npcOrgId "fixture-A" none == .undetermined,
   otherPower npcOrgId "fixture-A" (some assessed) == .established,
   otherPower npcOrgId "fixture-B" (some assessed) == .undetermined,
   otherPower npcscOrgId "fixture-A" (some assessed) == .negated]

end Listed

/-- 第64条第1款提议条件：从补齐后的结构字段提取提议段，与独立计数模型逐点比较。 -/
def _root_.CnLaw.Semantics.Constitution.LegislativePowers.amendmentProposalModelBindingReview
    (model : CnLaw.LegalModel (Bool → Nat → Nat → Bool))
    (snapshot : CnLawNormVerify.Snapshot) : List Bool :=
  let compare (data : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option Bool := do
    let [n] ← (lookup model.provision data).decode some | none
    let r := edit n
    let [proposerWho, _] := r.who.splitOn "；" | none
    let [proposerWhat, _] := r.what.splitOn "，" | none
    let [proposerAmt, _] := r.amt.splitOn "；" | none
    guard (r.quote == model.quotation && clean r && r.kind == .procedure && proposerWhat == "提议修改宪法")
    let disjunction ← match proposerWho with
      | "全国人民代表大会常务委员会或者五分之一以上的全国人民代表大会代表" => some true
      | "全国人民代表大会常务委员会并且五分之一以上的全国人民代表大会代表" => some false
      | "全国人民代表大会常务委员会或者四分之一以上的全国人民代表大会代表" => some true
      | _ => none
    let divisor ← if proposerAmt == "五分之一以上" && !(proposerWho.contains "四分之一") then some 5
      else if proposerAmt == "四分之一以上" && proposerWho.contains "四分之一" then some 4 else none
    return [true, false].all fun committee => [0, 1, 4, 5, 6, 10, 20, 21].all fun n =>
      [0, 5, 10, 20].all fun total =>
        let deputy := total > 0 && n ≤ total && total ≤ n * divisor
        model.expected committee n total == (if disjunction then committee || deputy else committee && deputy)
  let check := compare snapshot
  [check id == some true,
   check (fun r => {r with who := r.who.replace "或者" "并且"}) == some false,
   check (fun r => {r with who := r.who.replace "五分之一" "四分之一", amt := r.amt.replace "五分之一以上" "四分之一以上"}) == some false,
   check (fun r => {r with amt := ""}) == none,
   check (fun r => {r with who := ""}) == none,
   compare {snapshot with items := []} id == none,
   compare {snapshot with edition := "2004-03-14"} id == none]

/-- 第64条表决：分别核验第一款（修宪全体代表三分之二以上）与第二款（普通议案全体代表严格过半数）的结构字段。 -/
def _root_.CnLaw.Semantics.Constitution.LegislativePowers.adoptionVoteModelBindingReview
    (model : CnLaw.LegalModel (Motion → CnLaw.Organization.OrgId → Nat → Nat → Bool))
    (snapshot : CnLawNormVerify.Snapshot) : List Bool :=
  let comparePara2 (data : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option Bool := do
    let [companion] := model.supporting | none
    let [n] ← (lookup companion.provision data).decode some | none
    let r := edit n
    guard (r.quote == companion.quotation && clean r && r.kind == .procedure)
    let actor ← if r.who == "全国人民代表大会" then some npcOrgId
      else if r.who == "全国人民代表大会常务委员会" then some npcscOrgId else none
    let inclusive ← if r.what == "以全体代表的过半数通过法律和其他议案" && r.amt == "过半数" then some false
      else if r.what == "以全体代表的半数以上通过法律和其他议案" && r.amt == "半数以上" then some true else none
    return [npcOrgId, npcscOrgId].all fun who => [0, 1, 3, 4, 5, 6, 7].all fun yes =>
      [0, 5, 6].all fun total => model.expected .lawOrOtherBill who yes total ==
        (who == actor && total > 0 && yes ≤ total && (if inclusive then yes + yes ≥ total else yes + yes > total))
  let comparePara1 (data : CnLawNormVerify.Snapshot) (edit : Norm → Norm) : Option Bool := do
    let [n] ← (lookup model.provision data).decode some | none
    let r := edit n
    guard (r.quote == model.quotation && clean r && r.kind == .procedure)
    let [_, adoptWho] := r.who.splitOn "；" | none
    let [_, adoptWhat] := r.what.splitOn "，" | none
    let [_, adoptAmt] := r.amt.splitOn "；" | none
    let actor ← if adoptWho == "全国人民代表大会" then some npcOrgId
      else if adoptWho == "全国人民代表大会常务委员会" then some npcscOrgId else none
    let inclusive ←
      if adoptWhat == "并由" ++ adoptWho ++ "以全体代表的三分之二以上的多数通过" && adoptAmt == "三分之二以上" then
        some true
      else if adoptWhat == "并由" ++ adoptWho ++ "以全体代表的过三分之二的多数通过" && adoptAmt == "过三分之二" then
        some false
      else none
    return [npcOrgId, npcscOrgId].all fun who => [0, 1, 3, 4, 5, 6, 7].all fun yes =>
      [0, 5, 6].all fun total => model.expected .constitutionalAmendment who yes total ==
        (who == actor && total > 0 && yes ≤ total &&
          (if inclusive then yes + yes + yes ≥ total + total else yes + yes + yes > total + total))
  let check2 := comparePara2 snapshot
  let check1 := comparePara1 snapshot
  [check2 id == some true,
   check2 (fun r => {r with what := "以全体代表的半数以上通过法律和其他议案", amt := "半数以上"}) == some false,
   check2 (fun r => {r with who := "全国人民代表大会常务委员会"}) == some false,
   check2 (fun r => {r with what := "以出席代表的过半数通过法律和其他议案"}) == none,
   check2 (fun r => {r with amt := ""}) == none,
   comparePara2 {snapshot with items := []} id == none,
   comparePara2 {snapshot with edition := "2004-03-14"} id == none,
   check1 id == some true,
   check1 (fun r => { r with what := r.what.replace "三分之二以上" "过三分之二", amt := r.amt.replace "三分之二以上" "过三分之二" }) == some false,
   check1 (fun r => { r with who := "全国人民代表大会常务委员会或者五分之一以上的全国人民代表大会代表；全国人民代表大会常务委员会", what := r.what.replace "并由全国人民代表大会" "并由全国人民代表大会常务委员会" }) == some false,
   check1 (fun r => { r with what := r.what.replace "全体代表" "出席代表" }) == none,
   check1 (fun r => { r with who := "全国人民代表大会常务委员会或者五分之一以上的全国人民代表大会代表", what := "提议修改宪法", amt := "五分之一以上" }) == none,
   comparePara1 {snapshot with items := []} id == none]

end CnLawNormVerify.LegislativePowersReview
