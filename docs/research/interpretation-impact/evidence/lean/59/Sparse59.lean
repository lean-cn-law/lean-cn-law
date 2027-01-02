import Anchor59
namespace Sparse59
open Anchor59 Mask59
variable {T D W V : Type} [DecidableEq D]
abbrev Entry (D : Type) := D × Mask
variable (t : List T) (tags : List D) (rows : List (Entry D))
def budget := (t.length+1)/2
def encode (a : Entry D) : Site T D := (a.1,pickFrom 0 t a.2)
def legal (a : Entry D) := a.1 ∈ tags ∧ a.2.length = t.length
def indices (k : Nat) :=
  rows.filter (fun a => decide (a.1 ∈ tags ∧ a.2.length = t.length ∧ blocks a.2 ≤ k))
def index (k : Nat) := (indices t tags rows k).map (encode t)

theorem indexIff (k : Nat) (x : Site T D) :
    x ∈ index t tags rows k ↔
      ∃ a ∈ rows, legal t tags a ∧ blocks a.2 ≤ k ∧ encode t a = x := by
  simp [index,indices,legal,List.mem_map,and_assoc]

theorem precise (k : Nat) (x : Site T D) :
    x ∈ index t tags rows k ↔
      x ∈ index t tags rows (budget t) ∧ spell t tags k x := by
  rw [indexIff,indexIff]
  constructor
  · rintro ⟨a,ma,⟨tag,len⟩,le,rfl⟩
    have := (block_bounds a.2).2
    exact ⟨⟨a,ma,⟨tag,len⟩,by unfold budget; omega,rfl⟩,tag,a.2,len,le,rfl⟩
  · rintro ⟨⟨a,ma,⟨tag,len⟩,_,rfl⟩,_,m,lm,le,e⟩
    have same := pickFrom_injective t 0 m a.2 lm len e
    exact ⟨a,ma,⟨tag,len⟩,same ▸ le,rfl⟩

variable [DecidableEq T] (f : Site T D → W → V)
-- An unregistered location is explicitly unobserved by this instrument.
def observe (a : Site T D) (w : W) : Option V :=
  if a ∈ index t tags rows (budget t) then some (f a w) else none

theorem indexed (k : Nat) (pairs : List (W × W)) :
    SoundIndex t tags (observe t tags rows f) pairs k (index t tags rows k) := by
  refine ⟨fun a m => ((precise t tags rows k a).mp m).2,?_⟩
  intro p _ a ma diff
  have seen : a ∈ index t tags rows (budget t) := by
    apply Classical.byContradiction
    intro miss
    exact diff (by simp [observe,miss])
  exact ⟨a,(precise t tags rows k a).mpr ⟨seen,ma⟩,diff⟩

theorem character (k : Nat) (p : W × W) :
    (∃ x, spell t tags k x ∧ observe t tags rows f x p.1 ≠ observe t tags rows f x p.2) ↔
      ∃ a ∈ rows, legal t tags a ∧ blocks a.2 ≤ k ∧
        f (encode t a) p.1 ≠ f (encode t a) p.2 := by
  constructor
  · rintro ⟨x,sp,d⟩
    have mt : x ∈ index t tags rows (budget t) := by
      by_cases mm : x ∈ index t tags rows (budget t)
      · exact mm
      · exact False.elim (d (by simp [observe,mm]))
    obtain ⟨a,m,ha,l,e⟩ := (indexIff t tags rows k x).mp
      ((precise t tags rows k x).mpr ⟨mt,sp⟩)
    exact ⟨a,m,ha,l,by rw [e]; simpa [observe,mt] using d⟩
  · rintro ⟨a,m,l,h,d⟩
    have hm := (precise t tags rows k _).mp
      ((indexIff t tags rows k _).mpr ⟨a,m,l,h,rfl⟩)
    exact ⟨encode t a,hm.2,by simpa [observe,hm.1] using d⟩
end Sparse59
#print axioms Sparse59.indexIff
#print axioms Sparse59.precise
#print axioms Sparse59.indexed
#print axioms Sparse59.character
