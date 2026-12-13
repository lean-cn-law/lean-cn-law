import CnLawNormVerify.Pilot
import CnLaw.Semantics.Constitutional.Constitution.Congress

namespace NormSemanticsPilot.CongressFixtures
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority CnLaw.Semantics.Constitution.Congress

private def source (article : Nat) (path : String) :=
  lookup ⟨constitution.law, constitution.edition, ⟨article, 0⟩, path⟩ constitution

private def composition : List Norm → Option (List ElectingUnit)
  | r :: _ => do
    guard (r.kind == .definition && r.who == "全国人民代表大会" &&
      r.what == "由省、自治区、直辖市、特别行政区和军队选出的代表组成")
    return [.province, .autonomousRegion, .municipality, .specialAdministrativeRegion, .armedForces]
  | [] => none

example : (source 59 "1").agreesWith composition electingUnits = some true := by
  simp only [source, lookup, constitution, CnLawNational.N.Constitution.S001.items, List.filter_append]
  rfl

private def officer (index : Nat) (kind : NKind) (action : String) (rules : List Norm) : Option OrgId := do
  let r ← rules[index]?
  guard (r.kind == kind && r.what == action)
  match r.who with
  | "全国人民代表大会" => some npcOrgId
  | "全国人民代表大会常务委员会" => some npcscOrgId
  | _ => none

example :
    (source 59 "2").agreesWith (officer 0 .procedure "主持全国人民代表大会代表的选举")
      Function.presideDeputyElection.holder = some true ∧
    (source 61 "1").agreesWith (officer 0 .procedure "召集全国人民代表大会会议")
      Function.conveneSession.holder = some true ∧
    (source 62 "1").agreesWith (officer 6 .power "选举国家监察委员会主任")
      Function.electSupervisionDirector.holder = some true ∧
    (source 62 "1").agreesWith (officer 6 .power "选举国家监察委员会主任")
      Function.conveneSession.holder = some false := by
  simp only [source, lookup, constitution, CnLawNational.N.Constitution.S001.items, List.filter_append]
  exact ⟨rfl, rfl, rfl, rfl⟩

private def termYears : List Norm → Option Nat
  | [r] => if r.kind == .procedure && r.who == "全国人民代表大会" && r.what == "每届任期五年"
    then some 5 else none
  | _ => none

example : (source 60 "1").agreesWith termYears ordinaryTermYears = some true ∧
    (source 59 "2").agreesWith termYears ordinaryTermYears = none := by
  simp only [source, lookup, constitution, CnLawNational.N.Constitution.S001.items, List.filter_append]
  exact ⟨rfl, rfl⟩

private def proposalEvidence (necessary : Bool) (n total : Nat) (rules : List Norm) : Option Bool := do
  let [r] := rules.filter (fun x => x.kind == .procedure && x.what == "临时召集全国人民代表大会会议") | none
  guard (r.who == "全国人民代表大会常务委员会" &&
    r.cond == ["全国人民代表大会常务委员会认为必要", "或者有五分之一以上的全国人民代表大会代表提议"])
  guard (total > 0 && n ≤ total)
  return necessary || n * 5 ≥ total

example (necessary : Bool) (n total : Nat) (h : 0 < total) (le : n ≤ total) :
    (source 61 "1").decode (proposalEvidence necessary n total) =
      some (@decide (extraordinaryGround necessary n total) (by unfold extraordinaryGround; infer_instance)) := by
  simp only [source, lookup, constitution, CnLawNational.N.Constitution.S001.items, List.filter_append]
  change (do
    guard (total > 0 && n ≤ total)
    pure (necessary || decide (total ≤ n * 5)) : Option Bool) = _
  simp [h, le, Nat.mul_comm, extraordinaryGround, guard]

example : extraordinaryGround false 20 100 ∧ ¬ extraordinaryGround false 19 100 ∧
    extraordinaryGround true 0 100 := by simp [extraordinaryGround]

-- The extractor preserved the vote in the quotation but omitted it from cond/amt.
-- Only the reviewed quotation can supply this missing component.
private def extensionEvidence (readQuote : Bool) (rules : List Norm) : Option (OrgId × Bool × Nat × Nat) := do
  let r ← rules[1]?
  guard (r.kind == .procedure && r.who == "全国人民代表大会常务委员会" &&
    r.what == "可以推迟选举，延长本届全国人民代表大会的任期" && r.cond == ["遇到不能进行选举的非常情况"] &&
    r.amt == "")
  guard (readQuote && r.quote == "如果遇到不能进行选举的非常情况，由全国人民代表大会常务委员会以全体组成人员的三分之二以上的多数通过，可以推迟选举，延长本届全国人民代表大会的任期。")
  return (npcscOrgId, true, 2, 3)

private theorem termParagraph :
    source 60 "2" = .found CnLawNational.N.Constitution.S001.i_131.rules := by
  simp only [source, lookup, constitution, CnLawNational.N.Constitution.S001.items, List.filter_append]
  rfl

private theorem extension_at :
    (source 60 "2").decode (extensionEvidence true) = some (npcscOrgId, true, 2, 3) ∧
    (source 60 "2").decode (extensionEvidence false) = none := by
  rw [termParagraph]
  simp [Lookup.decode, CnLawNational.N.Constitution.S001.i_131, extensionEvidence, guard]

example (actor : OrgId) (blocked : Bool) (yes members : Nat) :
    ((source 60 "2").decode (extensionEvidence true)).any (fun (holder, needsEmergency, num, den) =>
      actor == holder && blocked == needsEmergency && members > 0 && yes ≤ members &&
        num * members ≤ den * yes) = mayExtendTerm actor blocked yes members := by
  rw [extension_at.1]
  cases blocked <;> rfl

example : mayExtendTerm npcscOrgId true 4 6 ∧ !mayExtendTerm npcscOrgId true 3 6 ∧
    !mayExtendTerm npcOrgId true 4 6 ∧ !mayExtendTerm npcscOrgId false 4 6 := by decide

private def postEndYears (rules : List Norm) : Option Nat := do
  let r ← rules[2]?
  guard (r.kind == .procedure && r.who == "全国人民代表大会常务委员会" &&
    r.what == "必须完成下届全国人民代表大会代表的选举" && r.cond == ["非常情况结束后一年内"] &&
    r.when == "非常情况结束后一年内")
  return 1

example (ended elected : CnLaw.TimePeriod.Ymd) :
    (do
      let years ← (source 60 "2").decode postEndYears
      let last ← ended.addYearsClamped? years
      guard elected.valid
      return ended.lt elected && elected.le last) = electionAfterEmergency ended elected := by
  rw [termParagraph]
  rfl

example : electionAfterEmergency ⟨2024,2,29⟩ ⟨2024,2,28⟩ = some false ∧
    electionAfterEmergency ⟨2024,2,29⟩ ⟨2024,2,29⟩ = some false ∧
    electionAfterEmergency ⟨2024,2,29⟩ ⟨2025,2,28⟩ = some true ∧
    electionAfterEmergency ⟨2024,2,29⟩ ⟨2025,3,1⟩ = some false ∧
    electionAfterEmergency ⟨2024,2,29⟩ ⟨2025,2,29⟩ = none := by decide

private def presidiumSelection (rules : List Norm) : Option OrgId := do
  let [r] := rules | none
  guard (r.cond == ["全国人民代表大会举行会议的时候"])
  officer 0 .procedure "选举主席团主持会议" [r]

example : (source 61 "2").agreesWith presidiumSelection Function.electSessionPresidium.holder =
    some true ∧ presidiumMayChair npcOrgId true true ∧
    !presidiumMayChair npcscOrgId true true ∧ !presidiumMayChair npcOrgId true false := by
  simp only [source, lookup, constitution, CnLawNational.N.Constitution.S001.items, List.filter_append]
  exact ⟨rfl, rfl, rfl, rfl⟩

end NormSemanticsPilot.CongressFixtures
