import Remake

/- Each live field is compared with its old counterpart. A gap does not
   certify equality and does not establish a change. The abstract domain
   below permits any missing tag to vary independently. -/
namespace S3Obs

structure Row where
  old : Option Nat
  now : Option Nat
  permission : Bool := true
  deriving Repr

inductive Label where
  | carry | recheck | pending
  deriving DecidableEq, Repr

def classify (d : Row) : Label :=
  if d.permission then
    match d.old,d.now with
    | some a,some b => if a = b then .carry else .recheck
    | _,_ => .pending
  else .recheck

def fit (x : Option Nat) (a : Nat) : Prop := ∀ n, x = some n → a = n
def ok (d : Row) (w : Nat × Nat) := fit d.old w.1 ∧ fit d.now w.2
def licensed (d : Row) (w : Nat × Nat) := d.permission = true ∧ w.1 = w.2

-- Real authority and the mapping to tokens have to be checked independently.
def supportsEqual (d : Row) := d.permission = true ∧
  ∃ w, ok d w ∧ w.1 = w.2

theorem ruledOut (d : Row) : classify d = .recheck ↔ ¬ supportsEqual d := by
  rcases d with ⟨a,b,c⟩
  cases c
  · simp [classify,supportsEqual]
  · cases a with
    | none =>
      constructor
      · cases b <;> simp [classify]
      · intro no
        have h : ∀ t : Option Nat, fit t (t.getD 0) := by
          intro t; cases t <;> simp [fit]
        exact (no ⟨rfl,(b.getD 0,b.getD 0),⟨by simp [fit],h b⟩,rfl⟩).elim
    | some a =>
      cases b with
      | none =>
        constructor
        · simp [classify]
        · intro no
          exact (no ⟨rfl,(a,a),⟨by simp [fit],by simp [fit]⟩,rfl⟩).elim
      | some b =>
        by_cases e : a = b
        · subst b
          constructor
          · simp [classify]
          · intro no
            exact (no ⟨rfl,(a,a),⟨by simp [fit],by simp [fit]⟩,rfl⟩).elim
        · refine ⟨fun _ h => ?_,fun _ => by simp [classify,e]⟩
          obtain ⟨_,w,⟨x,y⟩,same⟩ := h
          exact e ((x a rfl).symm.trans (same.trans (y b rfl)))

def witness (d : Row) : Nat × Nat :=
  match d.old,d.now with
  | some a,some b => (a,b)
  | some a,none => (a,a+1)
  | none,some b => (b+1,b)
  | none,none => (0,1)

theorem legal_completion (d : Row) : ok d (witness d) := by
  rcases d with ⟨a,b,p⟩
  cases a <;> cases b <;> simp [ok,fit,witness]

theorem holds (d : Row) : licensed d (witness d) ↔ classify d = .carry := by
  rcases d with ⟨a,b,p⟩
  cases a <;> cases b <;> cases p <;> simp [licensed,classify,witness]

theorem carry_sound (d : Row) (w : Nat × Nat) (valid : ok d w)
    (keep : classify d = .carry) : licensed d w := by
  rcases d with ⟨a,b,p⟩
  cases p <;> cases a <;> cases b <;> simp [classify] at keep
  obtain ⟨ha,hb⟩ := valid
  exact ⟨rfl,(ha _ rfl).trans (keep.trans (hb _ rfl).symm)⟩

theorem pending_iff (d : Row) : classify d = .pending ↔
    (∃ w, ok d w ∧ licensed d w) ∧ (∃ w, ok d w ∧ ¬licensed d w) := by
  constructor
  · intro l
    have e : supportsEqual d := Classical.byContradiction fun h => by
      have q := (ruledOut d).mpr h
      rw [l] at q
      contradiction
    obtain ⟨p,w,legal,same⟩ := e
    exact ⟨⟨w,legal,p,same⟩,witness d,legal_completion d,fun yes => by
      have wrong := (holds d).mp yes; rw [l] at wrong; contradiction⟩
  · rintro ⟨⟨a,ha,pa,eq⟩,⟨b,hb,no⟩⟩
    cases t : classify d with
    | pending => rfl
    | carry => exact (no (carry_sound d b hb t)).elim
    | recheck => exact ((ruledOut d).mp t ⟨pa,a,ha,eq⟩).elim

-- In this window true is the requirement that the paired values coincide.
-- A simultaneous countercompletion attains every possible mismatch.
variable {I : Type}
def asWindow (rows : I → Row) : S3Scope.Window (I → Nat × Nat) I Bool :=
  ⟨fun w => ∀ i, ok (rows i) (w i),
   fun _ i => (rows i).permission = true,fun _ => true,
   fun w i => decide ((w i).1 = (w i).2)⟩

theorem exact_rechecks (rows : I → Row) (s : I → Prop) :
    S3Scope.adequate (asWindow rows) s ↔
      ∀ i, classify (rows i) ≠ .carry → s i := by
  have good : (asWindow rows).feasible (fun i => witness (rows i)) :=
    fun i => legal_completion (rows i)
  constructor
  · intro test i no
    apply Classical.byContradiction
    intro skip
    obtain ⟨perm,eq⟩ := test.2 _ good i skip
    exact no ((holds _).mp ⟨perm,of_decide_eq_true eq.symm⟩)
  · intro must
    refine ⟨⟨_,good⟩,?_⟩
    intro w valid i skip
    have isSame : classify (rows i) = .carry :=
      Classical.byContradiction fun h => skip (must i h)
    have h := carry_sound _ _ (valid i) isSame
    exact ⟨h.1,(decide_eq_true h.2).symm⟩

end S3Obs
