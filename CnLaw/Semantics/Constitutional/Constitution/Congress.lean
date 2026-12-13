import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Shared.NumericBounds
import CnLaw.Semantics.Constitutional.Constitution.InstitutionalPowers

/-! 1982年宪法（2018年修正文本）第59条、第60条第一、二款、第61条第一、二款、
第62条第七项。法源：https://www.cac.gov.cn/2018-03/22/c_1122572643.htm -/
namespace CnLaw.Semantics.Constitution.Congress

open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-- 第59条第一款列举的代表选出单位。代表具体名额、选举资格与程序另依法律确定。 -/
inductive ElectingUnit where
  | province | autonomousRegion | municipality | specialAdministrativeRegion | armedForces
  deriving DecidableEq, Repr

def electingUnits : List ElectingUnit :=
  [.province, .autonomousRegion, .municipality, .specialAdministrativeRegion, .armedForces]

/-- 主持全国人大代表选举、召集会议、选举国家监察委员会主任的机关。 -/
inductive Function where
  | presideDeputyElection | conveneSession | electSessionPresidium | electSupervisionDirector
  deriving DecidableEq, Repr

def Function.holder : Function → OrgId
  | .presideDeputyElection | .conveneSession => npcscOrgId
  | .electSessionPresidium | .electSupervisionDirector => npcOrgId

/-- 第61条第二款。主席团须由正在举行会议的全国人大选出，主持本次会议。 -/
def presidiumMayChair (elector : OrgId) (inSession electedForSession : Bool) : Bool :=
  elector == Function.electSessionPresidium.holder && inSession && electedForSession

/-- 第60条第一款的通常届期，以年计。第二款的非常情况延任见下文。 -/
def ordinaryTermYears : Nat := 5

/-- 第61条第一、二款的两条临时召集路径。输入人数为已核定的全体代表数及提议人数。
本谓词只确认召集条件，不断言会议已经召开。 -/
def extraordinaryGround (committeeDeemsNecessary : Bool) (proposers total : Nat) : Prop :=
  committeeDeemsNecessary = true ∨ (0 < total ∧ proposers ≤ total ∧ total ≤ 5 * proposers)

theorem proposalGround_iff (proposers total : Nat) :
    extraordinaryGround false proposers total ↔
      0 < total ∧ proposers ≤ total ∧ total ≤ 5 * proposers := by
  simp [extraordinaryGround]

open CnLaw.Semantics.ComparisonConditions CnLaw.TimePeriod

/-- Votes are counted against the entire Standing Committee, including absent members. -/
def extensionVoteBound (members : Nat) : Bound :=
  ⟨.ge, 2 * members, .count, ⟨"常委会全体组成人员", "赞成票乘三与全体人数乘二比较"⟩⟩

/-- Permission to defer the election and extend the present term. The factual input
means that exceptional circumstances actually prevent the election. -/
def mayExtendTerm (actor : OrgId) (exceptionPreventsElection : Bool) (yes members : Nat) : Bool :=
  actor == npcscOrgId && exceptionPreventsElection && members > 0 && yes ≤ members &&
    (extensionVoteBound members).holds (3 * yes)

theorem mayExtendTerm_iff (actor : OrgId) (blocked : Bool) (yes members : Nat) :
    mayExtendTerm actor blocked yes members = true ↔
      actor = npcscOrgId ∧ blocked = true ∧ 0 < members ∧ yes ≤ members ∧ 2 * members ≤ 3 * yes := by
  simp [mayExtendTerm, extensionVoteBound, Bound.holds, and_assoc]
  intros; exact decide_eq_true_iff

/-- Calendar-day model assumption: exclude the end day and include the clamped
first anniversary. No holiday adjustment or finding that the emergency ended. -/
def electionAfterEmergency (ended elected : Ymd) : Option Bool := do
  let deadline ← ended.addYearsClamped? 1
  guard elected.valid
  return ended.lt elected && elected.le deadline

/-- Article 59(1), second sentence. The caller supplies the domain of all minority
groups and an external assessment for each. Missing evidence stays undetermined. -/
def minorityRepresentationSupported {Group : Type} (assessment : Group → FactStatus) : Prop :=
  ∀ group, assessment group = .established

/-- Article 60(2), ordinary election. The date of term expiry and the date the
next deputy election was completed are supplied by the caller. This date model
counts back two calendar months, clamps at month end, and includes the cutoff. -/
def ordinaryElectionTimely (expiry completed : Ymd) : Option Bool := do
  let cutoff ← expiry.subMonthsClamped? 2
  guard completed.valid
  return completed.le cutoff

end CnLaw.Semantics.Constitution.Congress
