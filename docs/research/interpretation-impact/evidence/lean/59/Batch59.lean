import Cost59
import Ground59
namespace Batch59
open Closure59 Pattern59 Width59 Ground59 Sparse59 Cost59 Anchor59 Refine59
variable {N W Y D T V : Type} [DecidableEq N] [DecidableEq T] [DecidableEq D] [DecidableEq V]
variable (bs : List (Book N)) (cols : List N) (ys : List Y) (q : W → Y → List N)
    (t : List T) (tags : List D) (rows : List (Entry D))
    (f : Site T D → W → V) (pairs : List (W × W))

def check := if valid bs then
  match fast t tags rows f pairs (signature bs cols ys q) with
    | none => Status.deficit
    | some k => Status.passed k
  else Status.conflict

theorem same :
    check bs cols ys q t tags rows f pairs =
    audit bs cols ys q t tags (observe t tags rows f) pairs := by
  unfold check audit minBudget
  rw [exactFast]
  cases width t tags (observe t tags rows f) pairs (signature bs cols ys q) <;> rfl

def job (k : Nat) : Problem W (Site T D) (Option V) (List (List (Option (List N)))) :=
  ⟨index t tags rows k,pairs,observe t tags rows f,signature bs cols ys q⟩

theorem minimise (allY : ∀ y, y ∈ ys) (allC : ∀ w y, q w y ⊆ cols) (k : Nat)
    (ok : check bs cols ys q t tags rows f pairs = .passed k) :
    let d := job bs cols ys q t tags rows f pairs k
    (∃ v, Admissible bs v) ∧ (solve d).witness = none ∧ (solve d).chosen.Nodup ∧
    (∀ a ∈ (solve d).chosen, spell t tags k a) ∧
    (∀ p ∈ pairs, (∀ a ∈ (solve d).chosen, f a p.1 = f a p.2) →
      ∀ v, Admissible bs v → Answers q v p.1 = Answers q v p.2) ∧
    (∀ j, Robust bs q t tags (observe t tags rows f) pairs j ↔ k ≤ j) := by
  rw [same] at ok
  have res := passed bs cols ys q t tags _ pairs allY allC k ok
  have safe := (bridge bs cols ys q t tags _ pairs allY allC k).mp
    ((res.2.1 k).mpr (Nat.le_refl k))
  let d := job bs cols ys q t tags rows f pairs k
  have success : (solve d).witness = none :=
    (Anchor59.indexed t tags _ pairs _ k _ (Sparse59.indexed t tags rows f k pairs)).mpr safe
  have spec := solve_spec d
  refine ⟨res.1,success,spec.2.1,fun a ma =>
    ((precise t tags rows k a).mp (spec.1 a ma)).2,?_,res.2.1⟩
  intro p mp eq
  apply (complete bs cols ys q allY allC _ _).mp
  apply success_sound d _ (exact_trials d).2 success p mp
  intro a m
  change observe t tags rows f a p.1 = observe t tags rows f a p.2
  simp only [observe,eq a m]

theorem obstruction (allY : ∀ y, y ∈ ys) (allC : ∀ w y, q w y ⊆ cols) :
    check bs cols ys q t tags rows f pairs = .deficit ↔
      ∃ p ∈ pairs, (∀ k a, spell t tags k a →
        observe t tags rows f a p.1 = observe t tags rows f a p.2) ∧
        ∃ v, Admissible bs v ∧ Answers q v p.1 ≠ Answers q v p.2 := by
  rw [same]
  exact deficit bs cols ys q t tags _ pairs allY allC
end Batch59
#print axioms Batch59.same
#print axioms Batch59.minimise
#print axioms Batch59.obstruction
