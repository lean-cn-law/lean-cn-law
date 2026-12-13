-- @norm-verify-advisory
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.ListedPowers
import CnLaw.Semantics.Constitution.NormSource2018
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.LegislativePowers

namespace NormSemanticsPilot.LegislativeFixtures
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.LegislativePowers

private def src (article : Nat) (paragraph := "1") :=
  lookup ⟨constitution.law, constitution.edition, ⟨article, 0⟩, paragraph⟩ constitution

private def clean (r : Norm) := r.exc.isEmpty && r.cond.isEmpty && r.scope.isEmpty &&
  r.when.isEmpty && r.refs.isEmpty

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

private def agrees (label : String) (actions : List Function) : Bool := Id.run do
  let some (actor, extracted) := (src 62).decode (grant label) | return false
  return decide (actions = extracted) && actions.all (fun f => holder f == some actor)

#guard agrees "（一）" [.amendConstitution] && agrees "（二）" [.superviseImplementation] &&
  agrees "（三）" [.enactBasicLaw, .amendBasicLaw]
#guard !agrees "（二）" [.amendConstitution]
#guard !agrees "（三）" [.enactBasicLaw]

private def proposal (byCommittee : Bool) (n total : Nat) : List Norm → Option Bool
  | [r] => do
    guard (clean r && r.kind == .procedure && r.what == "提议修改宪法" &&
      r.who == "全国人民代表大会常务委员会或者五分之一以上的全国人民代表大会代表" &&
      r.amt == "五分之一以上")
    return byCommittee || (total > 0 && n ≤ total && total ≤ n * 5)
  | _ => none

example (committee : Bool) (n total : Nat) :
    (src 64).decode (proposal committee n total) = some (amendmentProposal committee n total) := by
  simp only [src, lookup, constitution, CnLawNational.N.Constitution.S001.items, List.filter_append]
  unfold amendmentProposal
  rw [Nat.mul_comm 5 n]
  rfl

private def vote (readQuote : Bool) (yes total : Nat) : List Norm → Option Bool
  | [r] => do
    guard (clean r && r.kind == .procedure)
    let valid := total > 0 && yes ≤ total
    if r.who == "全国人民代表大会" && r.what == "以全体代表的过半数通过法律和其他议案" &&
        r.amt == "过半数" then return valid && 2 * yes > total
    guard (readQuote && r.quote == "宪法的修改，由全国人民代表大会常务委员会或者五分之一以上的全国人民代表大会代表提议，并由全国人民代表大会以全体代表的三分之二以上的多数通过。")
    return valid && 3 * yes ≥ 2 * total
  | _ => none

#guard (src 64).decode (vote false 4 6) = none
#guard (src 64).agreesWith (vote true 4 6) (adoptedByVote .constitutionalAmendment npcOrgId 4 6) = some true
#guard (src 64).decode (vote true 3 6) = some false
#guard (src 64 "2").agreesWith (vote false 3 6) (adoptedByVote .lawOrOtherBill npcOrgId 3 6) = some true
#guard (src 64 "2").decode (vote false 4 6) = some true
#guard adoptedByVote .constitutionalAmendment npcscOrgId 4 6 = false

private def articleLines (heading nextHeading : String) : Option (List String) := do
  let text := include_str "../../../../../corpus/constitution-history/edition-2018.txt"
  let [_, tail] := text.splitOn heading | none
  let [body, _] := tail.splitOn nextHeading | none
  return (body.trimAscii.toString.splitOn "\n").filter (!·.isEmpty)

private def grantQuote (label : String) : Option Bool := do
  let lines ← articleLines "第六十二条" "第六十三条"
  let [line] := lines.filter (·.startsWith label) | none
  let rules ← (src 62).decode some
  let [r] := rules.filter (fun n => n.quote.startsWith label) | none
  return r.quote == line

#guard ["（一）", "（二）", "（三）"].all (fun label => grantQuote label == some true)
#guard (do
  let lines ← articleLines "第六十四条　" "第六十五条"
  let [a] ← (src 64).decode some | none
  let [b] ← (src 64 "2").decode some | none
  return lines == [a.quote, b.quote]) = some true

namespace Listed
open CnLaw.Semantics.Constitution.ListedPowers

private def record (label : String) (rules : List Norm) : Option Norm := do
  let [r] := rules.filter (fun n => n.quote.startsWith label) | none
  guard (clean r && r.amt.isEmpty && r.kind == .power && r.who == "全国人民代表大会")
  return r

private def subjects : String → Option (List Subject)
  | "国民经济和社会发展计划和计划执行情况的报告" => some [.developmentPlan, .planExecutionReport]
  | "国家的预算和预算执行情况的报告" => some [.stateBudget, .budgetExecutionReport]
  | "全国人民代表大会常务委员会不适当的决定" => some [.standingCommitteeDecision]
  | "省、自治区和直辖市的建置" => some [.provinceEstablishment, .autonomousRegionEstablishment, .municipalityEstablishment]
  | "特别行政区的设立及其制度" => some [.sarEstablishment, .sarSystem]
  | "战争和和平的问题" => some [.warAndPeace]
  | _ => none

private def decodeListed (label : String) (rs : List Norm) : Option (List Action × List Subject) := do
  let r ← record label rs
  let verbs : List (String × List Action) :=
    [("审查和批准", [.examine, .approve]), ("改变或者撤销", [.change, .revoke]),
     ("批准", [.approve]), ("决定", [.decide])]
  let [(actions, rest)] := verbs.filterMap (fun (verb, actions) =>
    (r.what.dropPrefix? verb).map fun rest => (actions, rest.toString)) | none
  return (actions, ← subjects rest)

private def rows : List (String × List Action × List Subject) :=
  [("（十）", [.examine,.approve], [.developmentPlan,.planExecutionReport]),
   ("（十一）", [.examine,.approve], [.stateBudget,.budgetExecutionReport]),
   ("（十二）", [.change,.revoke], [.standingCommitteeDecision]),
   ("（十三）", [.approve], [.provinceEstablishment,.autonomousRegionEstablishment,.municipalityEstablishment]),
   ("（十四）", [.decide], [.sarEstablishment,.sarSystem]),
   ("（十五）", [.decide], [.warAndPeace])]

#guard rows.all fun (label, actions, objects) =>
  (src 62).agreesWith (decodeListed label) (actions, objects) == some true &&
  actions.all (fun a => objects.all (fun o => listed npcOrgId a o .established == .established))
#guard (src 62).agreesWith (decodeListed "（十）")
    ([.examine,.approve], [.stateBudget,.budgetExecutionReport]) = some false
#guard listed npcOrgId .approve .sarEstablishment .established = .negated
#guard listed npcOrgId .change .standingCommitteeDecision .undetermined = .undetermined
#guard listed npcscOrgId .revoke .standingCommitteeDecision .established = .negated

private def completeQuotes (edit : List Norm → List Norm) : Option Bool := do
  let _ :: items ← articleLines "第六十二条" "第六十三条" | none
  let rs ← (src 62).decode some
  return (edit rs).map Norm.quote == items

#guard completeQuotes id = some true
#guard completeQuotes (fun rs => rs.filter (fun r => !r.quote.startsWith "（十三）")) = some false
#guard completeQuotes (fun rs => rs ++ rs.filter (fun r => r.quote.startsWith "（十三）")) = some false

#guard (src 62).decode (fun rs => (record "（十六）" rs).map Norm.what) =
    some "应当由最高国家权力机关行使的其他职权"
-- Synthetic assessment applies to one named matter only; the residual text grants
-- no answer about either test matter on its own.
private def assessed (m : String) : FactStatus :=
  if m == "fixture-A" then .established else .undetermined
#guard otherPower npcOrgId "fixture-A" none = .undetermined
#guard otherPower npcOrgId "fixture-A" (some assessed) = .established
#guard otherPower npcOrgId "fixture-B" (some assessed) = .undetermined
#guard otherPower npcscOrgId "fixture-A" (some assessed) = .negated

end Listed
end NormSemanticsPilot.LegislativeFixtures
