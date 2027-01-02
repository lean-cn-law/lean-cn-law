namespace Rebuild24
open Trace24 Gen24 PR23 Edge24
variable {X Y : Type}
def flat (D R : X → Prop) (l r : List (X → Y)) :=
  ∀ f, fits (fun x => D x ∧ ¬ R x) f l ∧ fits (fun x => D x ∧ R x) f r ↔ fits D f r

-- If every other coordinate still has a nearby witness for a retired trace, the remaining
-- coordinate must be reviewed when matching ignores which witness produced each block.
theorem necessary (D R : X → Prop) (l r : List (X → Y)) (f : X → Y) (i : X)
    (old : f ∈ l) (gone : ¬ fits D f r)
    (near : fits (fun x => D x ∧ x ≠ i) f r)
    (ok : flat D R l r) : R i := by
  apply Classical.byContradiction
  intro skip
  obtain ⟨g,m,h⟩ := near
  exact gone ((ok f).mp ⟨⟨f,old,fun _ _ => rfl⟩,
    ⟨g,m,fun x d => h x ⟨d.1,fun e => skip (e ▸ d.2)⟩⟩⟩)

def lost := trace (1,2)
theorem gone : ¬ fits target lost (five.map trace) := by
  rintro ⟨q,m,e⟩
  obtain ⟨p,h,rfl⟩ := List.mem_map.mp m
  have pos : ∀ t ∈ five, 0 < t.1 ∧ 0 < t.2 := by
    intro t ht
    simp only [five,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl <;> decide
  have k := pairUnique (1,2) p (by decide) (pos p h) e
  rw [← k] at h
  exact (by decide : (1,2) ∉ five) h

theorem single (i : Obs) (hi : i = a ∨ i = b ∨ i = c) :
    fits (fun x => target x ∧ x ≠ i) lost (five.map trace) := by
  rcases hi with rfl|rfl|rfl
  · refine ⟨trace (2,2),List.mem_map.mpr ⟨(2,2),by decide,rfl⟩,?_⟩
    rintro ⟨_|_,n⟩ ⟨d,e⟩
    · change 0 < n at d
      have u : n ≠ 1 := fun k => e (by rw [k];rfl)
      simp [lost,trace,answer,show 2 ≤ n by omega,show 1 ≤ n by omega]
    · rfl
  · refine ⟨trace (1,1),List.mem_map.mpr ⟨(1,1),by decide,rfl⟩,?_⟩
    rintro ⟨_|_,n⟩ ⟨d,e⟩
    · rfl
    · change 0 < n at d
      have u : n ≠ 1 := fun k => e (by rw [k];rfl)
      simp [lost,trace,answer,show 2 ≤ n by omega,show 1 ≤ n by omega]
  · refine ⟨trace (1,3),List.mem_map.mpr ⟨(1,3),by decide,rfl⟩,?_⟩
    rintro ⟨_|_,n⟩ ⟨d,e⟩
    · rfl
    · have u : n ≠ 2 := fun k => e (by rw [k];rfl)
      by_cases v : 2 ≤ n
      · simp [lost,trace,answer,v,show 3 ≤ n by omega]
      · simp [lost,trace,answer,v,show ¬ 3 ≤ n by omega]

theorem exact (R : Obs → Prop) :
    flat target R (six.map trace) (five.map trace) ↔ R a ∧ R b ∧ R c := by
  constructor
  · intro h
    have old : lost ∈ six.map trace := List.mem_map.mpr ⟨(1,2),by decide,rfl⟩
    have need := fun i hi => necessary _ _ _ _ _ i old gone (single i hi) h
    exact ⟨need a (by simp),need b (by simp),need c (by simp)⟩
  · rintro ⟨m,n,k⟩ f
    constructor
    · rintro ⟨⟨u,i,t⟩,v,j,h⟩
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp i
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp j
      have sub : five ⊆ six := by decide
      have g := (rep p q hp (sub hq) R true true true (by simp [m]) (by simp [n]) (by simp [k])).mp
        (by simp [cover])
      refine ⟨trace q,List.mem_map.mpr ⟨_,hq,rfl⟩,?_⟩
      intro x d
      by_cases z : R x
      · exact h x ⟨d,z⟩
      · exact (t x ⟨d,z⟩).trans (g x ⟨d,z⟩)
    · rintro ⟨v,j,h⟩
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp j
      have sub : five ⊆ six := by decide
      exact ⟨⟨trace q,List.mem_map.mpr ⟨_,sub hq,rfl⟩,fun x d => h x d.1⟩,
        ⟨trace q,List.mem_map.mpr ⟨_,hq,rfl⟩,fun x d => h x d.1⟩⟩
end Rebuild24

#print axioms Rebuild24.necessary
#print axioms Rebuild24.gone
#print axioms Rebuild24.single
#print axioms Rebuild24.exact
