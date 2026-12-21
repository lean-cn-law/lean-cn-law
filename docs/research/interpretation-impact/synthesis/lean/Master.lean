import Residual
import ReviewScope

namespace S3Port
open RuleGauge.Contest S2Route S3Delta S3Ask

structure Input where
  file : Evidence
  matter : Subject
  stage : Phase
  impact : Impact
  roster : Alternatives
  loss : Bool

def active (x : Input) :=
  clearFor x.file ∧ (x.matter = .procedure ∨ x.matter = .result) ∧
  (x.stage = .named ∨ x.stage = .signed) ∧ x.impact ≠ .none

def run (x : Input) (v : Status) :=
  dispose x.file x.matter x.stage x.impact (project x.roster v) x.loss

def cert (x : Input) (v : Status) (c q : List Nat) :=
  ∀ u, agree v u (c ++ q) → run x u = run x v

theorem inactive (x : Input) (h : ¬active x) (u v : Status) : run x u = run x v := by
  apply Classical.byContradiction
  intro diff
  obtain ⟨e,s,p,i,_⟩ := (dispose_changes ..).mp diff
  exact h ⟨e,s,p,i⟩

theorem active_iff (x : Input) (h : active x) (pos : 0 < x.roster.threshold)
    (v : Status) (c q : List Nat) :
    cert x v c q ↔ fixes (fromAlt x.roster) v (c ++ q) := by
  obtain ⟨e,s,p,i⟩ := h
  unfold cert fixes run
  exact forall_congr' fun u =>
    forall_congr' fun _ => complaint _ _ _ _ _ _ pos e s p i u v

def budget (x : Input) (v : Status) (c : List Nat) : Nat :=
  if x.file.withdrawalWritten || rejectGround x.file ||
      decide (x.file.findings ≠ some true) then 0
  else if decide ((x.matter = .procedure ∨ x.matter = .result) ∧
      (x.stage = .named ∨ x.stage = .signed) ∧ x.impact ≠ .none) then
    extra (fromAlt x.roster) v c
  else 0

theorem budget_eq (x : Input) (v : Status) (c : List Nat) :
    (active x ∧ budget x v c = extra (fromAlt x.roster) v c) ∨
    (¬active x ∧ budget x v c = 0) := by
  have gate : (x.file.withdrawalWritten || rejectGround x.file ||
      decide (x.file.findings ≠ some true)) = false ↔ clearFor x.file := by
    simp [clearFor,and_assoc]
  unfold budget active
  split
  next bad =>
    exact .inr ⟨fun on => by rw [gate.mpr on.1] at bad; contradiction,rfl⟩
  next good =>
    have file := gate.mp (Bool.eq_false_iff.mpr good)
    split
    next yes => exact .inl ⟨⟨file,of_decide_eq_true yes⟩,rfl⟩
    next no => exact .inr ⟨fun on => no (decide_eq_true on.2),rfl⟩

-- Under a fixed docket, phase, feasible independent bits and a positive
-- threshold, this is the exact minimum over every finite question list.
theorem minimum (x : Input) (v : Status) (c : List Nat) (pos : 0 < x.roster.threshold) :
    (∃ q, cert x v c q ∧ q.length = budget x v c) ∧
      ∀ q, cert x v c q → budget x v c ≤ q.length := by
  rcases budget_eq x v c with ⟨on,amount⟩|⟨off,amount⟩
  · rw [amount]
    have ans := incremental_optimum (fromAlt x.roster) v c (roster_unique _)
    obtain ⟨q,hq,len⟩ := ans.1
    exact ⟨⟨q,(active_iff x on pos v c q).mpr hq,len⟩,
      fun y h => ans.2 y ((active_iff x on pos v c y).mp h)⟩
  · rw [amount]
    exact ⟨⟨[],fun u _ => inactive x off u v,rfl⟩,fun _ _ => Nat.zero_le _⟩

theorem zero_iff (x : Input) (v : Status) (c : List Nat) (pos : 0 < x.roster.threshold) :
    budget x v c = 0 ↔ ∀ u, agree v u c → run x u = run x v := by
  have m := minimum x v c pos
  constructor
  · intro h
    obtain ⟨q,t,len⟩ := m.1
    have e : q = [] := List.length_eq_zero_iff.mp (len.trans h)
    simpa [cert,e] using t
  · intro ok
    exact Nat.eq_zero_of_le_zero (m.2 [] (by simpa [cert] using ok))

-- One old approval can be carried only if it is still authorised, agrees
-- with the current result and the unresolved answers cannot change it.
def window (x : Input) (v : Status) (c : List Nat)
    (old : Disposal) (allowed : Prop) : S3Scope.Window Status Unit Disposal :=
  ⟨fun u => agree v u c, fun _ _ => allowed,fun _ => old,fun u _ => run x u⟩

theorem master (x : Input) (v : Status) (c : List Nat) (old : Disposal)
    (allowed : Prop) (pos : 0 < x.roster.threshold) :
    S3Scope.adequate (window x v c old allowed) (fun _ => False) ↔
      allowed ∧ old = run x v ∧ budget x v c = 0 := by
  rw [zero_iff x v c pos]
  have self : agree v v c := fun _ _ => rfl
  constructor
  · intro h
    have present : allowed ∧ old = run x v := h.2 v self () (fun bad => bad)
    exact ⟨present.1,present.2,fun u hu =>
      ((h.2 u hu () (fun bad => bad)).2).symm.trans present.2⟩
  · rintro ⟨grant,same,stable⟩
    exact ⟨⟨v,self⟩,fun u hu _ _ => ⟨grant,same.trans (stable u hu).symm⟩⟩

-- No access to unobserved values is needed for the zero-cost check.
theorem implementable (x : Input) (v : Status) (c : List Nat)
    (pos : 0 < x.roster.threshold) :
    budget x v c = 0 ↔ run x (low v c) = run x (high v c) := by
  rw [zero_iff x v c pos]
  constructor
  · intro h
    exact (h _ (answers_low v c)).trans (h _ (answers_high v c)).symm
  · intro eq
    by_cases h : active x
    · have a := (active_iff x h pos v c []).mpr
      have gate := h
      obtain ⟨e,s,p,i⟩ := gate
      have edge := (complaint _ _ _ _ _ _ pos e s p i (low v c) (high v c)).mp eq
      have test := (endpoints _ _ _).mpr edge.mpr
      simpa [cert] using a (by simpa using test)
    · exact fun u _ => inactive x h u v

end S3Port
