import Cuts63
/-!
Executable coverage test over finite candidates. A single representative
of a nonempty output cell suffices to name that cell. Outcome names across
different facts need not match. Raw facts need not be enumerable.
-/
namespace Search63
open Cuts63
variable {X W Y : Type} [DecidableEq Y] {m : W → Prop} {f : X → W → Y}

def refines (rs : List W) (f : X → W → Y) (t : X) (r : W) (x : X) (w : W) :=
  rs.all fun v => (f t v != f t r) || (f x v == f x w)
def accepts (rs : List W) (f : X → W → Y) (ts : List X) (x : X) (w : W) :=
  (rs.all fun v => f x v == f x w) ||
    ts.any fun t => rs.any fun r => refines rs f t r x w
def check (rs : List W) (f : X → W → Y) (xs ts : List X) :=
  xs.all fun x => rs.all fun w => accepts rs f ts x w

variable {rs : List W} (listed : ∀ w, m w ↔ w ∈ rs)
include listed in
theorem cmp (t r x w) :
    refines rs f t r x w = true ↔ covers (cell m f t (f t r)) (cell m f x (f x w)) := by
  rw [refines,List.all_eq_true]
  constructor
  · intro h i a
    have d := h i ((listed i).mp a.1)
    exact ⟨a.1,by simpa [a.2] using d⟩
  · intro h i a
    by_cases q : f t i = f t r
    · simp [(h i ⟨(listed i).mpr a,q⟩).2]
    · simp [q]

include listed in
theorem local_check (ts : List X) (x : X) (w : W) :
    accepts rs f ts x w = true ↔ (proper m (cell m f x (f x w)) →
      ∃ t y, t ∈ ts ∧ occupied (cell m f t y) ∧ covers (cell m f t y) (cell m f x (f x w))) := by
  simp only [accepts,Bool.or_eq_true,List.all_eq_true,beq_iff_eq,List.any_eq_true]
  constructor
  · rintro (u|⟨t,a,r,b,c⟩) p
    · obtain ⟨v,h,n⟩ := p
      exact False.elim (n ⟨h,u v ((listed v).mp h)⟩)
    · exact ⟨t,_,a,⟨r,(listed r).mpr b,rfl⟩,(cmp listed ..).mp c⟩
  · intro test
    by_cases h : proper m (cell m f x (f x w))
    · obtain ⟨t,y,a,⟨r,b,rfl⟩,c⟩ := test h
      exact Or.inr ⟨t,a,r,(listed r).mp b,(cmp listed ..).mpr c⟩
    · exact Or.inl fun v p => Classical.byContradiction fun n =>
        h ⟨v,(listed v).mpr p,fun k => n k.2⟩

include listed in
theorem finite_test (xs ts : List X) :
    check rs f xs ts = true ↔ ∀ s : Pool63.Pool m,
      (∀ t, t ∈ ts → pass s f t) → ∀ x, x ∈ xs → pass s f x := by
  simp only [check,List.all_eq_true,local_check listed]
  constructor
  · intro d s q x h y a
    obtain ⟨w,k,rfl⟩ := a
    by_cases p : proper m (cell m f x (f x w))
    · obtain ⟨t,b,l,g,e⟩ := d x h w ((listed w).mp k) p
      obtain ⟨v,u,c⟩ := q _ l _ g
      exact ⟨v,u,e _ c⟩
    · obtain ⟨v,j⟩ := s.property.1
      exact ⟨v,j,Classical.byContradiction fun n => p ⟨v,s.property.2 v j,n⟩⟩
  · intro d x h w k p
    apply Classical.byContradiction
    intro no
    obtain ⟨s,a,b⟩ := witness (T := (· ∈ ts)) x (f x w)
      ⟨w,(listed w).mpr k,rfl⟩ p no
    exact b (d s a x h)

include listed in
theorem reduces (xs ts : List X) (complete : detects m f (· ∈ xs)) :
    check rs f xs ts = true ↔ detects m f (· ∈ ts) := by
  rw [finite_test listed]
  exact ⟨fun d s h => complete s (d s h),fun d s h x _ => d s h x⟩

include listed in
theorem all_rows (xs ts : List X) (cover : ∀ x, x ∈ xs) :
    check rs f xs ts = true ↔ detects m f (· ∈ ts) :=
  reduces listed xs ts fun _ d x => d x (cover x)
end Search63
