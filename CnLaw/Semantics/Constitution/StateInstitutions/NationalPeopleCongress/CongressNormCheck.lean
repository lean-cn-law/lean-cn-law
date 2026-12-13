-- @norm-verify-advisory
import CnLaw.Semantics.Constitution.NormSource2018
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Congress

namespace NormSemanticsPilot.CongressFixtures
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority CnLaw.Semantics.Constitution.Congress

private def source (article : Nat) (path : String) :=
  lookup ⟨constitution.law, constitution.edition, ⟨article, 0⟩, path⟩ constitution

private def readUnit : String → Option ElectingUnit
  | "省" => some .province
  | "自治区" => some .autonomousRegion
  | "直辖市" => some .municipality
  | "特别行政区" => some .specialAdministrativeRegion
  | "军队" => some .armedForces
  | _ => none

private def composition (rules : List Norm) : Option (List ElectingUnit) := do
  let [r] := rules.filter (fun r => r.kind == .definition) | none
  guard (r.who == "全国人民代表大会" && r.cond.isEmpty && r.exc.isEmpty && r.scope.isEmpty &&
    r.when.isEmpty && r.amt.isEmpty && r.refs.isEmpty)
  let some body := r.what.dropPrefix? "由" | none
  let some units := body.dropSuffix? "选出的代表组成" | none
  let names := (units.toString.splitOn "、").flatMap (fun name => name.splitOn "和")
  let parsed ← names.mapM readUnit
  guard (parsed.eraseDups.length == parsed.length)
  return parsed

-- Compare membership independently of presentation order. Both directions matter.
private def compositionAgrees (edit : List Norm → List Norm) : Option Bool := do
  let units ← (source 59 "1").decode (fun rules => composition (edit rules))
  return units.all electingUnits.contains && electingUnits.all units.contains

#guard compositionAgrees id = some true
private def replaceUnits (text : String) (rs : List Norm) :=
  rs.map fun r => if r.kind == .definition then {r with what := text} else r

#guard compositionAgrees (replaceUnits "由自治区、省、直辖市、特别行政区和军队选出的代表组成") = some true
#guard compositionAgrees (replaceUnits "由省、自治区、直辖市和军队选出的代表组成") = some false
#guard compositionAgrees (fun rs => rs ++ (replaceUnits "由省选出的代表组成" rs).filter
    (fun r => r.kind == .definition)) = none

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

-- Audit the connective independently of condition count. These are the two
-- reviewed grounds of 61(1); an unreviewed expression has no projection.
private def sessionConnective (conditions : List String) : Option (Bool → Bool → Bool) :=
  let necessity := "全国人民代表大会常务委员会认为必要"
  let proposal := "有五分之一以上的全国人民代表大会代表提议"
  match conditions with
  | [a, b] =>
    if (a == necessity && b == "或者" ++ proposal) || (a == proposal && b == "或者" ++ necessity)
    then some (· || ·)
    else if (a == necessity && b == "并且" ++ proposal) || (a == proposal && b == "并且" ++ necessity)
    then some (· && ·)
    else none
  | _ => none

private def compareSessionGrounds (edit : List String → List String) : Option Bool :=
  (source 61 "1").decode fun rules => do
    let [r] := rules.filter (fun x => x.kind == .procedure &&
      x.what == "临时召集全国人民代表大会会议") | none
    guard (r.who == "全国人民代表大会常务委员会")
    let op ← sessionConnective (edit r.cond)
    return [false, true].all fun necessary => [false, true].all fun qualifies =>
      let count := if qualifies then 1 else 0
      op necessary qualifies == @decide (extraordinaryGround necessary count 5) (by unfold extraordinaryGround; infer_instance)

#guard compareSessionGrounds id == some true
#guard compareSessionGrounds (fun xs => xs.map (·.replace "或者" "并且")) == some false
#guard compareSessionGrounds (fun xs => match xs with
  | [a, b] => [(b.dropPrefix "或者").toString, "或者" ++ a]
  | _ => xs) == some true
#guard compareSessionGrounds (·.take 1) == none
#guard compareSessionGrounds (· ++ ["另有条件"]) == none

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

private def advanceMonths (rules : List Norm) : Option Nat := do
  let r ← rules[0]?
  guard (r.kind == .procedure && r.who == "全国人民代表大会常务委员会" &&
    r.what == "必须完成下届全国人民代表大会代表的选举" &&
    r.cond == ["全国人民代表大会任期届满的两个月以前"] && r.when == "任期届满的两个月以前")
  return 2

example (expiry completed : CnLaw.TimePeriod.Ymd) :
    (do
      let months ← (source 60 "2").decode advanceMonths
      let cutoff ← expiry.subMonthsClamped? months
      guard completed.valid
      return completed.le cutoff) = ordinaryElectionTimely expiry completed := by
  rw [termParagraph]
  rfl

example : ordinaryElectionTimely ⟨2024,4,30⟩ ⟨2024,2,29⟩ = some true ∧
    ordinaryElectionTimely ⟨2024,4,30⟩ ⟨2024,3,1⟩ = some false ∧
    ordinaryElectionTimely ⟨2023,4,30⟩ ⟨2023,2,29⟩ = none := by decide

private def minorityRequirement {Group : Type} (assessment : Group → FactStatus)
    (rules : List Norm) : Option Prop := do
  let r ← rules[1]?
  guard (r.kind == .duty && r.who == "各少数民族" && r.what == "应当有适当名额的代表" &&
    r.amt == "" && r.quote == "各少数民族都应当有适当名额的代表。")
  return ∀ g, assessment g = .established

example {Group : Type} (assessment : Group → FactStatus) :
    (source 59 "1").decode (minorityRequirement assessment) =
      some (minorityRepresentationSupported assessment) := by
  simp only [source, lookup, constitution, CnLawNational.N.Constitution.S001.items, List.filter_append]
  rfl

-- Omit the denominator from the actual rule's quotation, preserving its
-- structured fields and the words “三分之二以上”. The evidence is now incomplete.
example : ((source 60 "2").decode fun rules => extensionEvidence true
    (rules.modify 1 fun r => {r with quote := "如果遇到不能进行选举的非常情况，由全国人民代表大会常务委员会以三分之二以上的多数通过，可以推迟选举，延长本届全国人民代表大会的任期。"})) = none := by
  rw [termParagraph]
  simp [Lookup.decode, CnLawNational.N.Constitution.S001.i_131, extensionEvidence, guard, List.modify]

end NormSemanticsPilot.CongressFixtures
