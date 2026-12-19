import Pattern59
import Width59
namespace Ground59
open Closure59 Pattern59 Width59 Anchor59 Refine59
variable {N W Y D T V I : Type} [DecidableEq N]
variable (bs : List (Book N)) (cols : List N) (ys : List Y) (q : W → Y → List N)
    (t : List T) (tags : List D) (obs : Site T D → W → V) (pairs : List (W × W))

def Robust (k : Nat) :=
  ∀ p ∈ pairs, (∀ a, spell t tags k a → obs a p.1 = obs a p.2) →
    ∀ v, Admissible bs v → Answers q v p.1 = Answers q v p.2

-- This is where the text-derived dictionary meets the independent partial theory.
theorem bridge (allY : ∀ y, y ∈ ys) (allC : ∀ w y, q w y ⊆ cols) (k : Nat) :
    Robust bs q t tags obs pairs k ↔ Safe t tags obs pairs (signature bs cols ys q) k :=
  ⟨fun h p mp eq => (complete bs cols ys q allY allC _ _).mpr (h p mp eq),
   fun h p mp eq => (complete bs cols ys q allY allC _ _).mp (h p mp eq)⟩

-- Sufficient local external evidence: simultaneously realised implications and denials.
-- Different facts of the same interpretation do not get independent assignments.
omit [DecidableEq N] in
theorem externalUse {k : Nat} (ok : Robust bs q t tags obs pairs k)
    (law : I → W → Y → Prop)
    (localProof : ∀ i, ∃ v, Admissible bs v ∧ ∀ w y, law i w y ↔ Extends (q w y) v) :
    ∀ p ∈ pairs, (∀ a, spell t tags k a → obs a p.1 = obs a p.2) →
      ∀ i, law i p.1 = law i p.2 := by
  intro p mp eq i
  obtain ⟨v,mv,d⟩ := localProof i
  funext y
  exact propext (((d p.1 y).trans (Iff.of_eq (congrFun (ok p mp eq v mv) y))).trans (d p.2 y).symm)

-- It suffices to realise distinctions, rather than every member of an over-approximation.
omit [DecidableEq N] in
theorem enoughSeparation (law : I → W → Y → Prop)
    (lift : ∀ p ∈ pairs, ∀ v, Admissible bs v → Answers q v p.1 ≠ Answers q v p.2 →
        ∃ i, law i p.1 ≠ law i p.2) (k : Nat)
    (safe : ∀ p ∈ pairs, (∀ a, spell t tags k a → obs a p.1 = obs a p.2) →
        ∀ i, law i p.1 = law i p.2) :
    Robust bs q t tags obs pairs k := by
  intro p mp eq v mv
  apply Classical.byContradiction
  intro diff
  obtain ⟨i,d⟩ := lift p mp v mv diff
  exact d (safe p mp eq i)

variable [DecidableEq T] [DecidableEq D] [DecidableEq V]
def minBudget := width t tags obs pairs (signature bs cols ys q)
inductive Status where
  | conflict
  | deficit
  | passed (k : Nat)
  deriving DecidableEq, Repr
def audit := if valid bs then
  match minBudget bs cols ys q t tags obs pairs with
  | none => Status.deficit
  | some k => Status.passed k
  else Status.conflict

omit [DecidableEq T] [DecidableEq D] in
theorem conflict :
    audit bs cols ys q t tags obs pairs = .conflict ↔ ¬ ∃ v, Admissible bs v := by
  rw [← validIff]
  unfold audit
  cases h : valid bs <;> cases minBudget bs cols ys q t tags obs pairs <;> simp

theorem passed (allY : ∀ y, y ∈ ys) (allC : ∀ w y, q w y ⊆ cols) (k : Nat)
    (ok : audit bs cols ys q t tags obs pairs = .passed k) :
    (∃ v, Admissible bs v) ∧ (∀ l, Robust bs q t tags obs pairs l ↔ k ≤ l) ∧
    ∃ costs : List (Site T D), (∀ a ∈ costs, spell t tags k a) ∧
      ∀ p ∈ pairs, (∀ a ∈ costs, obs a p.1 = obs a p.2) →
        ∀ v, Admissible bs v → Answers q v p.1 = Answers q v p.2 := by
  unfold audit at ok
  split at ok
  · rename_i live
    cases e : minBudget bs cols ys q t tags obs pairs with
    | none => simp [e] at ok
    | some n =>
      have nk : n = k := by simpa [e] using ok
      subst n
      have m := optimal t tags obs pairs (signature bs cols ys q) e
      refine ⟨(validIff bs).mp live,fun l =>
        (bridge bs cols ys q t tags obs pairs allY allC l).trans (m l),?_⟩
      have cert := selected t tags obs pairs _ k ((m k).mpr (Nat.le_refl k))
      exact ⟨_,cert.1,fun p mp agree => (complete bs cols ys q allY allC _ _).mp
        (cert.2 p mp agree)⟩
  · contradiction

theorem deficit (allY : ∀ y, y ∈ ys) (allC : ∀ w y, q w y ⊆ cols) :
    audit bs cols ys q t tags obs pairs = .deficit ↔
      ∃ p ∈ pairs, (∀ k a, spell t tags k a → obs a p.1 = obs a p.2) ∧
        ∃ v, Admissible bs v ∧ Answers q v p.1 ≠ Answers q v p.2 := by
  constructor
  · intro h
    unfold audit at h
    split at h
    · have e : minBudget bs cols ys q t tags obs pairs = none := by
        cases e : minBudget bs cols ys q t tags obs pairs <;> simp_all
      obtain ⟨p,mp,diff,same⟩ := (impossible t tags obs pairs _).mp e
      refine ⟨p,mp,same,?_⟩
      apply Classical.byContradiction
      intro no
      exact diff ((complete bs cols ys q allY allC _ _).mpr (fun v mv =>
        Classical.byContradiction fun ne => no ⟨v,mv,ne⟩))
    · contradiction
  · rintro ⟨p,mp,same,v,mv,diff⟩
    have e : minBudget bs cols ys q t tags obs pairs = none :=
      (impossible t tags obs pairs _).mpr ⟨p,mp,fun eq => diff
        ((complete bs cols ys q allY allC _ _).mp eq v mv),same⟩
    simp [audit,(validIff bs).mpr ⟨v,mv⟩,e]
end Ground59
#print axioms Ground59.bridge
#print axioms Ground59.externalUse
#print axioms Ground59.enoughSeparation
#print axioms Ground59.conflict
#print axioms Ground59.passed
#print axioms Ground59.deficit
