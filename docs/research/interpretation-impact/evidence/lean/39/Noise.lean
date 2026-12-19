namespace Noise39
open Pools39
variable {T R : Type}
def within (d a : R → Prop) := ∀ r, a r → d r
def cleanTest (p : T → R → Prop) (d : R → Prop) (live : T → Prop)
    (fault : (T → Prop) → Prop) :=
  ∀ r, ¬ d r → ∀ u v, fault u → fault v →
    ∃ t, live t ∧ ¬ u t ∧ ¬ v t ∧ p t r ∧ ¬hit p d t

/-- Only boundary pairs D vs D plus one missing root need be tested.
    The same family of allowed corruptions is available in every world. -/
theorem boundary (p : T → R → Prop) (d : R → Prop) (live : T → Prop)
    (fault : (T → Prop) → Prop) :
    Fault38.safe (fun _ => True) (within d) (hit p) live (fun _ => fault) ↔
      cleanTest p d live fault := by
  classical
  rw [Fault38.criterion]
  constructor
  · intro test r out u v a b
    let more := fun x => d x ∨ x = r
    have ne : within d d ≠ within d more := by
      intro eq
      have h : within d d := fun _ h => h
      have z : within d more := eq ▸ h
      exact out (z r (.inr rfl))
    obtain ⟨t,l,x,y,h⟩ := test d more trivial trivial ne u v a b
    have miss : ¬hit p d t := by
      rintro ⟨k,m,n⟩
      exact h (propext ⟨fun _ => ⟨k,m,.inl n⟩,fun _ => ⟨k,m,n⟩⟩)
    refine ⟨t,l,x,y,?_,miss⟩
    apply Classical.byContradiction
    intro no
    apply h
    apply propext
    constructor
    · exact fun z => False.elim (miss z)
    · rintro ⟨k,m,n|rfl⟩
      · exact ⟨k,m,n⟩
      · exact False.elim (no m)
  · intro test s a _ _ diff u v hu hv
    apply Classical.byContradiction
    intro fail
    have eq : ∀ t, live t → ¬u t → ¬v t → hit p s t = hit p a t :=
      fun t l m n => Classical.byContradiction fun ne => fail ⟨t,l,m,n,ne⟩
    apply diff
    apply propext
    constructor
    · intro sub r ar
      apply Classical.byContradiction
      intro no
      obtain ⟨t,l,m,n,h,neg⟩ := test r no u v hu hv
      have witness : hit p a t := ⟨r,h,ar⟩
      obtain ⟨k,touch,ks⟩ := (eq t l m n).mpr witness
      exact neg ⟨k,touch,sub k ks⟩
    · intro sub r sr
      apply Classical.byContradiction
      intro no
      obtain ⟨t,l,m,n,h,neg⟩ := test r no u v hu hv
      have witness : hit p s t := ⟨r,h,sr⟩
      obtain ⟨k,touch,ka⟩ := (eq t l m n).mp witness
      exact neg ⟨k,touch,sub k ka⟩

/-- Invisible roots cannot be excluded from a certificate by further
    testing in the same family, even if other test results are exact. -/
theorem blind (p : T → R → Prop) (d : R → Prop) (live : T → Prop)
    (fault : (T → Prop) → Prop) (r : R) (out : ¬d r)
    (u : T → Prop) (ok : fault u)
    (masked : ∀ t, live t → p t r → u t ∨ hit p d t) :
    ¬ Fault38.safe (fun _ => True) (within d) (hit p) live (fun _ => fault) := by
  intro good
  obtain ⟨t,l,x,_,h,n⟩ := (boundary ..).mp good r out u u ok ok
  exact (masked t l h).elim x n
end Noise39

#print axioms Noise39.boundary
#print axioms Noise39.blind
