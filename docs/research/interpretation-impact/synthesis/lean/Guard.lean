import Update

namespace S1Guard
open S1Cost S1Delta

-- "hold" blocks use of the plan until the disagreement is resolved.
-- It is a state of the review, not a negative judgement on an actual bid.
inductive Status where
  | ok | missing | hold
  deriving DecidableEq, Repr
open Status

variable {A I : Type}

def cells (s : A → Status) (p : List A) : List A × List A :=
  (gap (fun a => decide (s a ≠ missing)) p, gap (fun a => decide (s a ≠ hold)) p)

theorem cells_iff (s t : A → Status) (p : List A) :
    cells s p = cells t p ↔ ∀ a ∈ p, s a = t a := by
  simp only [cells,Prod.mk.injEq,gap_iff]
  constructor
  · intro h a ha
    have m := h.1 a ha
    have b := h.2 a ha
    cases hs : s a <;> cases ht : t a <;> simp [hs,ht] at m b ⊢
  · intro h
    exact ⟨fun a ha => by rw [h a ha],fun a ha => by rw [h a ha]⟩

theorem least_three (ps : I → List A) (s t : A → Status) (allow redo : I → Prop) :
    U2147.Safe allow (fun i => cells s (ps i)) (fun i => cells t (ps i)) redo ↔
      ∀ i, (¬ allow i ∨ ∃ a ∈ ps i, s a ≠ t a) → redo i := by
  classical
  rw [U2147.least]
  apply forall_congr'
  intro i
  by_cases a : allow i <;> simp [U2147.Need,cells_iff,a]

-- Projecting entirely blocked plans to a single value loses information on
-- what must be revised when the last conflicting item is lifted.
def available (s : A → Status) (p : List A) : Option (List A) :=
  if (cells s p).2.isEmpty then some (cells s p).1 else none

theorem hidden_under_hold :
    let s : Bool → Status := fun i => if i then ok else hold
    let t : Bool → Status := fun i => if i then missing else hold
    let unblock : (Bool → Status) → Bool → Status :=
      fun x i => if i then x true else ok
    let p : List Bool := [false,true]
    available s p = available t p ∧ cells s p ≠ cells t p ∧
      available (unblock s) p ≠ available (unblock t) p := by
  decide

-- Synthetic prerequisite for a specific compound requirement. It says
-- nothing about whether an actual dossier was supplied.
inductive Evidence where
  | seen | absent | unseen
  deriving DecidableEq, Repr
open Evidence

structure Record where
  technical : Status
  copyAtBid : Evidence
  promiseAtBid : Evidence
  laterStamped : Evidence

def grade (x : Record) : Status :=
  if x.technical = hold ∨ x.copyAtBid = absent ∨ x.promiseAtBid = absent then hold
  else if x.technical = ok ∧ x.copyAtBid = seen ∧ x.promiseAtBid = seen then ok
  else missing

theorem bid_iff (x : Record) :
    grade x = ok ↔ x.technical = ok ∧ x.copyAtBid = seen ∧ x.promiseAtBid = seen := by
  unfold grade
  split
  · rename_i h
    rcases h with h | h | h <;> simp [h]
  · split <;> simp_all

theorem later_separate (x : Record) (s : Evidence) :
    grade {x with laterStamped := s} = grade x := rfl

theorem not_found_not_absent :
    grade ⟨ok,unseen,seen,seen⟩ = missing ∧
    grade ⟨ok,absent,seen,seen⟩ = hold ∧
    grade ⟨ok,seen,seen,unseen⟩ = ok := by decide

theorem no_stitching :
    let a : Record := ⟨ok,seen,unseen,seen⟩
    let b : Record := ⟨ok,unseen,seen,seen⟩
    a.copyAtBid = seen ∧ b.promiseAtBid = seen ∧ grade a ≠ ok ∧ grade b ≠ ok := by decide
end S1Guard
