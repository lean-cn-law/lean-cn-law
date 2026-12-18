namespace Bound23
variable {X Y P : Type}

-- Each permitted path has a label and remains true under joint mixing.
def disjoint [DecidableEq Y] (f : X → Y) (mix : X → X → X → Bool)
    (hints : List X) (x y : X) : Bool :=
  decide (f x ≠ f y) || hints.any (fun z => mix x y z && decide (f z ≠ f x))

theorem lower (rows : List X) (paths : List P) (hit : P → X → Prop)
    (covers : ∀ x ∈ rows, ∃ p ∈ paths, hit p x)
    (sep : rows.Pairwise (fun x y => ∀ p ∈ paths, hit p x → hit p y → False)) :
    rows.length ≤ paths.length := by
  classical
  induction rows generalizing paths with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨p,m,hp⟩ := covers x (by simp)
    obtain ⟨apart,tail⟩ := List.pairwise_cons.mp sep
    have remain : ∀ y ∈ xs, ∃ q ∈ paths.erase p, hit q y := by
      intro y hy
      obtain ⟨q,h,z⟩ := covers y (by simp [hy])
      have n : q ≠ p := by
        intro e
        subst q
        exact apart y hy p m hp z
      exact ⟨q,(List.mem_erase_of_ne n).mpr h,z⟩
    have smaller := ih (paths.erase p) remain
      (tail.imp (fun e q h => e q (List.mem_of_mem_erase h)))
    rw [List.length_erase_of_mem m] at smaller
    have pos := List.length_pos_of_mem m
    simp only [List.length_cons]
    omega

def valid (f : X → Y) (mix : X → X → X → Bool) (paths : List P)
    (hit : P → X → Prop) (value : P → Y) :=
  (∀ x, ∃ p ∈ paths, hit p x) ∧
  (∀ p ∈ paths, ∀ x, hit p x → f x = value p) ∧
  (∀ p ∈ paths, ∀ x y z, hit p x → hit p y → mix x y z = true → hit p z)

theorem packing [DecidableEq Y] (f : X → Y) (mix : X → X → X → Bool)
    (w hints : List X) (proofs : w.Pairwise (fun x y => disjoint f mix hints x y = true))
    (ps : List P) (hit : P → X → Prop) (value : P → Y) (v : valid f mix ps hit value) :
    w.length ≤ ps.length := by
  refine lower w ps hit (fun x _ => v.1 x) (proofs.imp ?_)
  intro x y h p m a b
  have eq := v.2.1 p m x a
  simp only [disjoint,Bool.or_eq_true] at h
  rcases h with e|e
  · exact (of_decide_eq_true e) (eq.trans (v.2.1 p m y b).symm)
  obtain ⟨z,k,t⟩ := List.any_eq_true.mp e
  simp only [Bool.and_eq_true] at t
  obtain ⟨u,n⟩ := t
  exact (of_decide_eq_true n) ((v.2.1 p m z (v.2.2 p m x y z a b u)).trans eq.symm)

def allowed [DecidableEq X] (a b c : X) := decide (c = a ∨ c = b)

theorem combine [DecidableEq X] (a b c : X) (p : X → Bool)
    (q : allowed a b c = true) (u : p a = true) (v : p b = true) : p c = true := by
  rcases of_decide_eq_true q with rfl|rfl <;> assumption
end Bound23

#print axioms Bound23.lower
#print axioms Bound23.packing
#print axioms Bound23.combine
