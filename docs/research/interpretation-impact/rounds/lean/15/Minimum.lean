namespace Minimum
open Observation
variable {I X V Y : Type}
variable (P : X → Prop) (read : X → I → V) (out : X → Y) (x : X)
abbrev Scope (I : Type) := I → Prop
def Valid (s : Scope I) := P x ∧ Cert P read out x s
def Opt (allowed : Scope I → Prop) (cost : Scope I → Nat) (s : Scope I) :=
  allowed s ∧ Valid P read out x s ∧
  ∀ t, allowed t → Valid P read out x t → cost s ≤ cost t

-- A cheaper candidate must have a concrete refuting world.
theorem optimalIff (allowed : Scope I → Prop) (cost : Scope I → Nat) (s : Scope I) :
    Opt P read out x allowed cost s ↔
      allowed s ∧ P x ∧ Hits P read out x s ∧
      ∀ t, allowed t → cost t < cost s →
        ∃ y, P y ∧ (∀ i, t i → read x i = read y i) ∧ out x ≠ out y := by
  constructor
  · rintro ⟨a,⟨px,c⟩,le⟩
    refine ⟨a,px,(certIff _ _ _ _ _).mp c,?_⟩
    intro t ht lt
    apply Classical.byContradiction
    intro none
    apply (Nat.not_le.mpr lt)
    apply le t ht
    refine ⟨px,?_⟩
    intro y fy eq
    exact Classical.byContradiction (fun d => none ⟨y,fy,eq,d⟩)
  · rintro ⟨a,px,h,w⟩
    refine ⟨a,⟨px,(certIff _ _ _ _ _).mpr h⟩,?_⟩
    intro t ht vt
    apply Nat.le_of_not_gt
    intro lt
    obtain ⟨y,fy,eq,d⟩ := w t ht lt
    exact d (vt.2 y fy eq)

theorem attain (allowed : Scope I → Prop) (cost : Scope I → Nat)
    (start : ∃ s, allowed s ∧ Valid P read out x s) :
    ∃ t, Opt P read out x allowed cost t := by
  obtain ⟨s,a,h⟩ := start
  suffices q : ∀ n : Nat, ∀ u, allowed u → Valid P read out x u → cost u ≤ n →
      ∃ t, Opt P read out x allowed cost t from q (cost s) s a h (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro u au vu b
    exact ⟨u,au,vu,fun t _ _ => Nat.le_trans b (Nat.zero_le _)⟩
  | succ n ih =>
    intro u au vu b
    by_cases small : ∃ v, allowed v ∧ Valid P read out x v ∧ cost v < cost u
    · obtain ⟨v,av,vv,lt⟩ := small
      exact ih v av vv (by omega)
    · exact ⟨u,au,vu,fun v av vv => Nat.le_of_not_gt (fun z => small ⟨v,av,vv,z⟩)⟩

-- A pool of fields is sufficient precisely when no two feasible mismatched
-- observations are indistinguishable by this pool.
theorem poolIff (pool : Scope I) (px : P x) :
    (∃ s, (∀ i, s i → pool i) ∧ Valid P read out x s) ↔ Hits P read out x pool := by
  constructor
  · rintro ⟨s,sub,_,c⟩
    exact (certIff _ _ _ _ _).mp (fun y py eq => c y py (fun i a => eq i (sub i a)))
  · intro h
    exact ⟨pool,fun _ a => a,px,(certIff _ _ _ _ _).mpr h⟩

-- Complete answer sets, including multiple answers; quantified over all outputs.
theorem setIff (answers : X → Y → Prop) (s : Scope I) :
    Valid P read answers x s ↔ P x ∧
      ∀ y, P y → ∀ q, ¬(answers x q ↔ answers y q) →
        ∃ i, s i ∧ read x i ≠ read y i := by
  constructor
  · rintro ⟨p,c⟩
    refine ⟨p,?_⟩
    intro y py q d
    apply (certIff _ _ _ _ _).mp c y py
    exact fun eq => d (by rw [eq])
  · rintro ⟨p,h⟩
    refine ⟨p,?_⟩
    intro y py eq
    funext q
    apply propext
    apply Classical.byContradiction
    intro d
    obtain ⟨i,a,b⟩ := h y py q d
    exact b (eq i a)

-- Changing the feasible domain may invalidate an otherwise correct certificate.
theorem restrict (Q : X → Prop) (hx : Q x) (incl : ∀ y, Q y → P y)
    (s : Scope I) (h : Valid P read out x s) : Valid Q read out x s :=
  ⟨hx,fun y fy e => h.2 y (incl y fy) e⟩
theorem enlargeFails :
    Valid (fun b : Bool => b = true) (fun b (_ : Unit) => b) id true (fun _ => False) ∧
    ¬Valid (fun _ : Bool => True) (fun b (_ : Unit) => b) id true (fun _ => False) := by
  refine ⟨⟨rfl,fun _ fy _ => fy.symm⟩,?_⟩
  intro v
  have e : true = false := v.2 false trivial (fun _ f => False.elim f)
  cases e
end Minimum

#print axioms Minimum.optimalIff
#print axioms Minimum.attain
#print axioms Minimum.poolIff
#print axioms Minimum.setIff
#print axioms Minimum.restrict
#print axioms Minimum.enlargeFails
