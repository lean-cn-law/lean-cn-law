-- @norm-verify-advisory
import CnLaw.Semantics.Constitution.NormSource2018
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.StandingCommitteeTerm

namespace NormSemanticsPilot.CommitteeTermFixtures
open CnLaw CnLaw.Organization CnLaw.Semantics.Constitution.StandingCommitteeTerm

private def src (article : Nat) (path : String) :=
  lookup ⟨constitution.law, constitution.edition, ⟨article, 0⟩, path⟩ constitution

private def title : String → Option Office
  | "委员长" => some .chair
  | "副委员长" => some .viceChair
  | "秘书长" => some .secretaryGeneral
  | "委员" => some .member
  | _ => none

-- The snapshot separates each Art. 65 office onto its own path.
private def officeAt (path : String) : Option Office := (src 65 path).decode fun rs => do
  let [r] := rs | none
  guard (r.kind == .definition && r.who == "全国人民代表大会常务委员会" &&
    r.cond.isEmpty && r.exc.isEmpty && r.scope.isEmpty)
  let some office := r.what.dropPrefix? "组成人员包括" | none
  title ((office.dropSuffix? "若干人").getD office).toString

#guard ["2","3","4","5"].mapM officeAt =
    some [.chair,.viceChair,.secretaryGeneral,.member]
#guard officeAt "6" = none

private def termLimit (o : Office) (n : Nat) : List Norm → Option Bool
  | [r] => do
    guard (r.kind == .prohibition && r.what == "连续任职不得超过两届" &&
      r.when == "连续任职" && r.amt == "两届" && r.cond.isEmpty && r.exc.isEmpty && r.scope.isEmpty)
    let covered ← (r.who.splitOn "、").mapM title
    guard (covered.contains o)
    return n ≤ 2
  | _ => none

#guard [Office.chair,.viceChair,.secretaryGeneral,.member].all fun o =>
  [2,3].all fun n => (src 66 "2").decode (termLimit o n) == withinConsecutiveLimit o n

private def continuation (elected : FactStatus) (committee congress : Nat) : List Norm → Option (Bool × FactStatus)
  | [r] => do
    guard (r.kind == .procedure && r.who == "全国人民代表大会常务委员会" &&
      r.what == "每届任期同全国人民代表大会每届任期相同，行使职权到下届全国人民代表大会选出新的常务委员会为止" &&
      r.when == "每届" && r.exc.isEmpty && r.cond.isEmpty && r.scope.isEmpty)
    return (committee == congress, elected.not)
  | _ => none

private theorem termAnchor : src 66 "1" = .found CnLawNational.N.Constitution.S001.i_146.rules := by
  simp only [src, lookup, constitution, CnLawNational.N.Constitution.S001.items, List.filter_append]
  rfl

example (e : FactStatus) (a b : Nat) : (src 66 "1").decode (continuation e a b) =
    some (sameTerm a b, outgoingContinues e) := by
  rw [termAnchor]
  simp [Lookup.decode, CnLawNational.N.Constitution.S001.i_146, continuation, guard,
    sameTerm, outgoingContinues]

#guard outgoingContinues .undetermined = .undetermined
#guard outgoingContinues .established = .negated
#guard outgoingContinues .negated = .established

-- Only the duty, actor, allocation criterion and absence of qualifications
-- are projected. Neither a seat count nor an assessment is extracted here.
private def allocationDuty (edit : Norm → Norm) : Option Bool :=
  (src 65 "6").decode fun rs => do
    let [n] := rs | none
    let r := edit n
    guard (r.who == "全国人民代表大会常务委员会" &&
      r.what == "组成人员中应当有适当名额的少数民族代表" && r.amt == "适当名额" &&
      r.cond.isEmpty && r.exc.isEmpty && r.scope.isEmpty && r.refs.isEmpty && r.when.isEmpty)
    return r.kind == .duty

#guard allocationDuty id == some true
#guard allocationDuty (fun r => {r with kind := .prohibition}) == some false
#guard allocationDuty (fun r => {r with amt := "一名"}) == none
#guard minorityAllocationCompliance .undetermined == .undetermined
#guard minorityAllocationCompliance .established == .established
#guard minorityAllocationCompliance .negated == .negated

open CnLaw.Semantics.OrganizationAuthority in
private def memberPower (edit : Norm → Norm) : Option Bool := (src 65 "7").decode fun rs => do
  let [n] := rs | none
  let r := edit n
  guard (r.kind == .power && r.what == "选举并有权罢免全国人民代表大会常务委员会的组成人员" &&
    r.exc.isEmpty && r.cond.isEmpty && r.scope.isEmpty && r.when.isEmpty && r.amt.isEmpty && r.refs.isEmpty)
  let who ← if r.who == "全国人民代表大会" then some npcOrgId
    else if r.who == "全国人民代表大会常务委员会" then some npcscOrgId else none
  return electsOrMayRemoveMembers who npcscOrgId

#guard memberPower id == some true
#guard memberPower (fun r => {r with who := "全国人民代表大会常务委员会"}) == some false
#guard memberPower (fun r => {r with who := ""}) == none

end NormSemanticsPilot.CommitteeTermFixtures
