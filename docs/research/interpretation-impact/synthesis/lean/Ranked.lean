import Docket

/- Conditional refusal port (GPR article 49). Only use this for a live
   award and a documented refusal, with the original already excluded and
   the order certified by an independent source. "v" tests whether this
   row is available for this inquiry, not general entitlement to bid.
   This list operation is NOT a rule requiring the buyer to skip a
   particular ranked person or to choose promotion rather than restart. -/
namespace S3Rank
open RuleGauge.Fulfil RuleGauge.Contest

def pick (v : Nat → Bool) : List Nat → Option Nat
  | [] => none
  | a :: xs => if v a then some a else pick v xs

def prefixOf (v : Nat → Bool) : List Nat → List Nat
  | [] => []
  | a :: xs => if v a then [a] else a :: prefixOf v xs

theorem member (v : Nat → Bool) (xs : List Nat) (n : Nat)
    (h : pick v xs = some n) : n ∈ xs ∧ v n = true := by
  induction xs with
  | nil => simp [pick] at h
  | cons a xs ih =>
    cases t : v a with
    | false =>
      simp only [pick,t,Bool.false_eq_true,ite_false] at h
      exact ⟨List.mem_cons_of_mem _ (ih h).1,(ih h).2⟩
    | true =>
      simp [pick,t] at h
      subst n
      exact ⟨by simp,t⟩

-- Exact trace, not just an upper bound. Repeats cause no problem for
-- equality. Later cardinality or billing must count a distinct ID once.
theorem equal_iff (xs : List Nat) (v w : Nat → Bool) :
    pick v xs = pick w xs ↔ ∀ i ∈ prefixOf v xs, v i = w i := by
  induction xs with
  | nil => simp [pick,prefixOf]
  | cons a xs ih =>
    cases hv : v a <;> cases hw : w a
    · simp [pick,hv,hw,prefixOf,ih]
    · have h : pick v xs ≠ some a :=
        fun e => Bool.false_ne_true (hv.symm.trans (member _ _ _ e).2)
      simp [pick,hv,hw,prefixOf,h]
    · have h : some a ≠ pick w xs :=
        fun e => Bool.false_ne_true (hw.symm.trans (member _ _ _ e.symm).2)
      simp [pick,hv,hw,prefixOf,h]
    · simp [pick,hv,hw,prefixOf]

-- Only exact ID-status queries are admitted. Known replies are fixed.
def cert (xs : List Nat) (v : Nat → Bool) (known ask : Nat → Prop) :=
  ∀ w, (∀ i, known i ∨ ask i → v i = w i) → pick v xs = pick w xs

theorem minimum (xs : List Nat) (v : Nat → Bool) (known ask : Nat → Prop) :
    cert xs v known ask ↔ ∀ i ∈ prefixOf v xs, ¬known i → ask i := by
  constructor
  · intro h i mem old
    apply Classical.byContradiction
    intro skip
    let w : Nat → Bool := fun j => if i = j then !(v j) else v j
    have same : pick v xs = pick w xs := by
      apply h
      intro j obs
      have neq : i ≠ j := by
        rintro rfl
        exact obs.elim old skip
      simp [w,neq]
    have conflict := (equal_iff ..).mp same i mem
    simp [w] at conflict
  · intro h w keep
    apply (equal_iff ..).mpr
    intro i mem
    by_cases e : known i
    · exact keep i (.inl e)
    · exact keep i (.inr (h i mem e))

theorem restart_independent (refused x y : Bool) :
    refusalOK refused .restart x = refusalOK refused .restart y ∧
    refusalOK refused .restart x = refused := by cases refused <;> simp [refusalOK]

theorem navigation (xs : List Nat) (v : Nat → Bool) :
    refusalOK true .nextCandidate (pick v xs).isSome = true ↔ ∃ i ∈ xs, v i = true := by
  induction xs with
  | nil => simp [refusalOK,pick]
  | cons x xs ih =>
    cases hx : v x <;> simp [refusalOK,pick,hx] at ih ⊢
    exact ih

theorem permission_not_identity :
    let v := fun _ : Nat => true
    let a := [2,3]
    let b := [3,2]
    refusalOK true .nextCandidate (pick v a).isSome = true ∧
    refusalOK true .nextCandidate (pick v b).isSome = true ∧
    refusalOK true .restart true = true ∧
    pick v a ≠ pick v b ∧ prefixOf v a ≠ prefixOf v b := by decide

theorem masked_later :
    let a := [2,3,4,5]
    let v := fun i : Nat => i == 4
    let w := fun i : Nat => i == 4 || i == 5
    let u := fun i : Nat => i == 2 || i == 4
    prefixOf v a = [2,3,4] ∧ pick v a = pick w a ∧ pick v a ≠ pick u a := by decide

-- Scope of time and validity is supplied outside the upstream Boolean.
def test (active : Bool) (refused : Bool) (choice : RefusalChoice) (next : Bool) :=
  if active then some (refusalOK refused choice next) else none

theorem gate (live refused next : Bool) :
    test live refused .restart next = some true ↔ live = true ∧ refused = true := by
  cases live <;> cases refused <;> simp [test,refusalOK]

-- Two grounds after admission with the same disposition tag. Wrong
-- inference: a reported rejection always denies the merits of the claim.
def factsShort : Evidence := { findings := some false }
def notAdmittedHere : Evidence := { newInadmissibility := true }
theorem reasons (s : Subject) (p : Phase) (i : Impact) (a : Alternatives) (loss : Bool) :
    dispose factsShort s p i a loss = .reject ∧
    dispose notAdmittedHere s p i a loss = .reject ∧
    factsShort.findings ≠ notAdmittedHere.findings ∧
    factsShort.newInadmissibility ≠ notAdmittedHere.newInadmissibility :=
  ⟨rfl,rfl,by decide,by decide⟩
end S3Rank
