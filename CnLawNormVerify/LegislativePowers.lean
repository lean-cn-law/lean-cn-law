import CnLawNormVerify.Pilot
import CnLaw.Semantics.Constitutional.Constitution.LegislativePowers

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
  let text := include_str "../corpus/constitution-history/edition-2018.txt"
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

end NormSemanticsPilot.LegislativeFixtures
