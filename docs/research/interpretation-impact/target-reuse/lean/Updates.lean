import Selector

namespace Updates
open Frontier TargetIndex
variable {F I V W : Type} {s r : Mask F}

theorem tighten {m : Mask F} (ord : Frontier.Sub s r) (a : Alive m r) :
    Alive m s := fun f h => a f (ord f h)

theorem refine_query (b : Index I F) (p : I → Prop) (i : I)
    (ord : Frontier.Sub s r) (old : Skip b p s i) :
    Skip b p r i ↔ May b.live r := by
  refine ⟨fun h => h.1,fun h => ⟨h,old.2.1,?_⟩⟩
  rintro ⟨m,k,v⟩
  exact old.2.2 ⟨m,k,tighten ord v⟩

-- Withdrawing evidence opens exactly the masks that were previously blocked.
theorem withdraw_query (b : Index I F) (p : I → Prop) (i : I)
    (ord : Frontier.Sub s r) (old : Skip b p r i) :
    Skip b p s i ↔ ¬ ∃ m, b.bad i m ∧ Alive m s ∧ ¬ Alive m r := by
  constructor
  · rintro k ⟨m,h,a,_⟩
    exact k.2.2 ⟨m,h,a⟩
  · intro h
    obtain ⟨m,k,a⟩ := old.1
    refine ⟨⟨m,k,tighten ord a⟩,old.2.1,?_⟩
    rintro ⟨z,t,e⟩
    exact h ⟨z,t,e,fun v => old.2.2 ⟨z,t,v⟩⟩

-- An edit may change both the admissible worlds and the evaluator. On their
-- intersection we require identity only for the target in question.
theorem patch {t u : Safe46.Ticket W I V} {D E : W → Prop} {i : I}
    (c : Safe46.Clear t D i)
    (anchor : u.old i = t.old i)
    (same : ∀ w, D w → E w → u.fresh w i = t.fresh w i) :
    Safe46.Clear u E i ↔ Safe46.Live E ∧ u.valid i ∧
      ∀ w, E w → ¬ D w → u.old i = u.fresh w i := by
  constructor
  · exact fun g => ⟨g.1,g.2.1,fun w e _ => g.2.2 w e⟩
  · rintro ⟨l,v,k⟩
    refine ⟨l,v,?_⟩
    intro w e
    by_cases d : D w
    · exact anchor.trans ((c.2.2 w d).trans (same w d e).symm)
    · exact k w e d

-- A changed implementation can instead carry a proof over just the unmarked
-- intersection. The residual contains new worlds and retained marked worlds.
theorem residual {t u : Safe46.Ticket W I V} {D E : W → Prop} {i : I}
    (c : Safe46.Clear t D i) (mark : W → Prop)
    (anchor : u.old i = t.old i)
    (same : ∀ w, D w → E w → ¬ mark w → u.fresh w i = t.fresh w i) :
    Safe46.Clear u E i ↔ Safe46.Live E ∧ u.valid i ∧
      ∀ w, E w → (¬ D w ∨ mark w) → u.old i = u.fresh w i := by
  constructor
  · exact fun g => ⟨g.1,g.2.1,fun w e _ => g.2.2 w e⟩
  · rintro ⟨l,v,k⟩
    refine ⟨l,v,?_⟩
    intro w e
    by_cases d : D w
    · by_cases m : mark w
      · exact k w e (.inr m)
      · exact anchor.trans ((c.2.2 w d).trans (same w d e m).symm)
    · exact k w e (.inl d)

-- Both histories have the same frontier for live and bad, as well as a shared
-- good row [0,1]. Drop the identical bad row [] from each. The formerly
-- dominated bad row [0] now matters. No frontier-only deletion rule is total.
open Selector
def cache (a b : Data) : Data × Data := (trim (a ++ b),trim b)
def after (a b : Data) := decideAt (trim (a ++ b.tail)) (trim b.tail) true []

theorem deletion_pair :
    cache [[0,1]] [[]] = cache [[0,1]] [[],[0]] ∧
    after [[0,1]] [[]] = true ∧ after [[0,1]] [[],[0]] = false := by decide

theorem deletion_impossible :
    ¬ ∃ drop : Data × Data → Bool, ∀ a b, b.head? = some [] →
      drop (cache a b) = after a b := by
  rintro ⟨f,h⟩
  have e := (h [[0,1]] [[]] rfl).symm.trans
    ((congrArg f deletion_pair.1).trans (h [[0,1]] [[],[0]] rfl))
  rw [deletion_pair.2.1,deletion_pair.2.2] at e
  contradiction

theorem coloured : trim [[],[0]] = [[]] ∧
    decideAt [[]] [[0]] true [] = false ∧ decideAt [[]] [] true [] = true ∧
    decideAt [[]] [[0]] true [0] = true := by decide

theorem positive_conflict : decideAt [[0]] [] true [] = true ∧
    decideAt [[0]] [] true [0] = false ∧ decideAt [[0]] [] false [] = false := by decide

-- Restricting the observation language can invalidate the all-tests lower bound.
theorem restricted : (∀ s : Row, 0 ∉ s → anyAt [[0]] s = anyAt [[]] s) ∧
    anyAt [[0]] [0] ≠ anyAt [[]] [0] := by
  refine ⟨fun s h => ?_,by decide⟩
  apply Bool.eq_iff_iff.mpr
  simp [anyAt]
  intro f hf he
  exact h (he ▸ hf)

-- Only variables with actual measurement contracts can be filled here.
-- Base buys the cut once. Extra is the cost per batch of checking the index.
theorem amortised (base extra saved n : Nat) :
    base + n * extra < n * saved ↔
      extra < saved ∧ base < n * (saved - extra) := by
  constructor
  · intro h
    have e : extra < saved := by
      apply Classical.byContradiction
      intro ng
      have u := Nat.mul_le_mul_left n (Nat.le_of_not_gt ng)
      omega
    exact ⟨e,by rw [Nat.mul_sub]; omega⟩
  · rintro ⟨_,h⟩
    rw [Nat.mul_sub] at h
    omega

end Updates
