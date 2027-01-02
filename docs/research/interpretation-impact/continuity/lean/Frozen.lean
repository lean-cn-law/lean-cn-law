import FiniteGate

namespace Frozen
open Audit46 Policy
abbrev Row := Nat × Nat

-- First coordinate is a lossless code of the observable key. The second
-- encodes the joint answer, including both ordered grounds.
def tableModel (d : List Row) : Model Row Nat Nat :=
  ⟨fun w q => decide (w.1 = q),Prod.snd,d.map Prod.fst,fun _ => 1⟩
def clean (d : List Row) :=
  d.all fun x => d.all fun y => decide (x.1 = y.1 → x.2 = y.2)

theorem noCollision (d : List Row) (h : clean d = true) :
    separates (tableModel d) d := by
  simp only [clean,List.all_eq_true,decide_eq_true_eq] at h
  intro x hx y hy diff
  have ne : y.1 ≠ x.1 := fun e => diff (h _ hx _ hy e.symm)
  exact ⟨x.1,List.mem_map.mpr ⟨x,hx,rfl⟩,by simp [tableModel,ne]⟩

theorem exactCut (d r : List Row) (h : clean d = true) (part : r ⊆ d) :
    allPlans (tableModel d) d r ↔ d ⊆ r := by
  constructor
  · intro yes x hx
    have sep : separates (tableModel d) r :=
      fun u hu v hv => noCollision d h u (part hu) v (part hv)
    have span := ((criterion (tableModel d) d r (fun n => ⟨n+1,by omega⟩)
       1 (fun _ _ => Nat.le_refl _)).mp yes).resolve_left (fun f => f sep)
    obtain ⟨y,hy,eq,tag⟩ := span x hx
    have z := eq x.1 (List.mem_map.mpr ⟨x,hx,rfl⟩)
    have k : y.1 = x.1 := by simpa [tableModel] using z
    have he : x = y := Prod.ext k.symm tag
    exact he.symm ▸ hy
  · exact fun sub p _ fit => Policy.shrink _ sub p _ fit

def sub (a b : List Row) := a.all fun x => b.contains x
theorem included {a b : List Row} (h : sub a b = true) : a ⊆ b := by
  simp only [sub,List.all_eq_true] at h
  exact fun x hx => by simpa using h x hx

def optimalRows (d r : List Row) (n : Nat) :=
  r ⊆ d ∧ r.length = n ∧ allPlans (tableModel d) d r ∧
  ∀ t, t ⊆ d → allPlans (tableModel d) d t → n ≤ t.length

theorem fewest (d r : List Row) (n : Nat)
    (ok : clean d = true) (a : sub r d = true) (b : sub d r = true)
    (nd : r.Nodup) (len : r.length = n) : optimalRows d r n := by
  refine ⟨included a,len,(exactCut _ _ ok (included a)).mpr (included b),?_⟩
  intro t part all
  rw [← len]
  exact nd.length_le_of_subset (fun x hx => ((exactCut d t ok part).mp all) (included a hx))

theorem blocked (d : List Row) (k u v : Nat) (l : (k,u) ∈ d) (r : (k,v) ∈ d)
    (diff : u ≠ v) : ∀ b, ¬attainable (tableModel d) d b := by
  rintro b ⟨p,h⟩
  obtain ⟨q,_,bad⟩ := must_separate (tableModel d) d p
    (fun x hx => (h x hx).1) _ l _ r diff
  exact bad rfl
end Frozen
