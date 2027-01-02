import Block60
namespace Basis60
open Residual60
variable {W B V A K : Type} {D E : W → Prop} {obs : W → B} {ans : W → A}
    {test : K → W → V} {keys : List K}
-- A least set (all sufficient sets contain it) is stronger than a cheapest set.
def Pins (D : W → Prop) (obs : W → B) (ans : W → A) (test : K → W → V) (ks : List K) :=
  ∀ k ∈ ks, ∃ x y, D x ∧ D y ∧ obs x = obs y ∧ ans x ≠ ans y ∧
                    ∀ i, i ≠ k → test i x = test i y

theorem need (corners : Pins D obs ans test keys) {qs} (ok : Safe D obs ans test qs) :
    keys ⊆ qs := by
  intro k hk
  obtain ⟨x,y,hx,hy,e,d,all⟩ := corners k hk
  apply Classical.byContradiction
  intro absent
  exact d (ok x y hx hy e fun i m => all i (fun eq => absent (eq ▸ m)))

theorem sandwich (sub : ∀ x, D x → E x) (wide : Safe E obs ans test keys)
    (corners : Pins D obs ans test keys) (qs : List K) :
    Safe D obs ans test qs ↔ keys ⊆ qs := by
  constructor
  · exact need corners
  · intro covers x y hx hy e same
    exact wide x y (sub x hx) (sub y hy) e fun k m => same k (covers m)

-- Conversely a least set under unrestricted coordinate queries forces singleton conflicts.
-- Finite enumeration is only needed in this direction.
theorem iffLeast (cat : List K) (total : ∀ k, k ∈ cat) :
    (∀ qs, Safe D obs ans test qs ↔ keys ⊆ qs) ↔
      Safe D obs ans test keys ∧ Pins D obs ans test keys := by
  classical
  constructor
  · intro h
    refine ⟨(h keys).mpr (fun {_} m => m),?_⟩
    intro k hk
    apply Classical.byContradiction
    intro bad
    let drop := cat.filter (fun i => decide (i ≠ k))
    have valid : Safe D obs ans test drop := by
      intro x y hx hy e same
      apply Classical.byContradiction
      intro d
      exact bad ⟨x,y,hx,hy,e,d,fun i ne => same i
        (List.mem_filter.mpr ⟨total i,decide_eq_true ne⟩)⟩
    have m := (h drop).mp valid hk
    exact (of_decide_eq_true (List.mem_filter.mp m).2) rfl
  · rintro ⟨wide,small⟩ qs
    exact sandwich (fun _ m => m) wide small qs

theorem leastCost (valid : Safe D obs ans test keys) (small : Pins D obs ans test keys)
    (nodup : keys.Nodup) :
    Safe D obs ans test keys ∧ ∀ qs, Safe D obs ans test qs → keys.length ≤ qs.length :=
  ⟨valid,fun _ ok => List.Nodup.length_le_of_subset nodup (need small ok)⟩
-- Two tests can substitute for each other. In that case there may be no least set.
theorem substitutes : let readTwo := fun (_ : Bool) (x : Bool) => x
    Safe (fun _ => True) (fun _ => ()) id readTwo [true] ∧
    Safe (fun _ => True) (fun _ => ()) id readTwo [false] ∧
    ¬ ∃ ks, ∀ qs, Safe (fun _ => True) (fun _ => ()) id readTwo qs ↔ ks ⊆ qs := by
  intro f
  have one (q : Bool) : Safe (fun _ => True) (fun _ => ()) id f [q] :=
    fun _ _ _ _ _ h => h q (by simp)
  refine ⟨one _,one _,?_⟩
  rintro ⟨ks,h⟩
  have nil : ks ⊆ [] := by
    intro k m
    have a : k ∈ [true] := (h _).mp (one _) m
    have b : k ∈ [false] := (h _).mp (one _) m
    simp at a b
    cases a.symm.trans b
  have impossible : id false = id true := (h []).mpr nil false true trivial trivial rfl (by simp)
  cases impossible
end Basis60

#print axioms Basis60.need
#print axioms Basis60.sandwich
#print axioms Basis60.iffLeast
#print axioms Basis60.leastCost
#print axioms Basis60.substitutes
