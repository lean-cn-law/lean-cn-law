import Isolation60
namespace Partition60
open Grouping60
variable {K : Type} {xs : List K} {a b : Group K} {pivot : K}
-- Unique blocks by membership. Duplicated copies of the very same list do not affect a Boolean union.
def split (g : Group K) : Prop :=
  ∀ r ∈ g, ∀ t ∈ g, ∀ k ∈ r, k ∈ t → r = t
def ProbeExcept (seen : (K → Bool) → Prop) (i : K) (g : Group K) :=
  ∀ r ∈ g, i ∉ r → ∃ v, seen v ∧ ∀ k, v k = false ↔ k ∈ r
def Match (a b : Group K) (i : K) :=
  ∀ r ∈ a, i ∉ r → ∃ t ∈ b, t ⊆ r
theorem test {seen : (K → Bool) → Prop}
    (can : ProbeExcept seen pivot a)
    (e : ∀ v, seen v → view a v = view b v) : Match a b pivot := by
  intro r m no
  obtain ⟨v,hv,defv⟩ := can r m no
  have yes := (whenTrue a v).mpr ⟨r,m,fun k mk => (defv k).mpr mk⟩
  rw [e v hv] at yes
  obtain ⟨t,n,u⟩ := (whenTrue b v).mp yes
  exact ⟨t,n,fun {k} mk => (defv k).mp (u k mk)⟩

theorem restore (ca : covers xs a) (cb : covers xs b) (sa : split a) (sb : split b)
    (ha : Match a b pivot) (hb : Match b a pivot) : refines a b := by
  intro r m
  by_cases yes : pivot ∈ r
  · obtain ⟨t,n,z⟩ := (cb.2 pivot).mp ((ca.2 pivot).mpr ⟨r,m,yes⟩)
    refine ⟨t,n,?_⟩
    intro k kt
    obtain ⟨s,u,w⟩ := (ca.2 k).mp ((cb.2 k).mpr ⟨t,n,kt⟩)
    by_cases h : pivot ∈ s
    · exact (sa s u r m pivot h yes) ▸ w
    · obtain ⟨v,hv,part⟩ := ha s u h
      obtain ⟨q,hq,small⟩ := hb v hv (fun bad => h (part bad))
      obtain ⟨j,jq⟩ := List.exists_mem_of_ne_nil q (ca.1 _ hq)
      have eq := sa q hq s u j jq (part (small jq))
      have kv : k ∈ v := small (eq.symm ▸ w)
      have back := sb t n v hv k kt kv
      exact False.elim (h (part (back ▸ z)))
  · exact ha r m yes

theorem identify (ca : covers xs a) (cb : covers xs b) (sa : split a) (sb : split b)
    {seen : (K → Bool) → Prop} (pa : ProbeExcept seen pivot a) (pb : ProbeExcept seen pivot b)
    (e : ∀ v, seen v → view a v = view b v) :
    ∀ v, view a v = view b v := by
  have ab := test pa e
  have ba := test pb (fun v m => (e v m).symm)
  intro v
  exact (sameFunction _ _ _ (probes a) (probes b)).mpr
    ⟨restore ca cb sa sb ab ba,restore cb ca sb sa ba ab⟩ v trivial
theorem tests (i : K) (g : Group K) :
    ProbeExcept (fun v => v i = true ∧ Isolation60.mixed v) i g ∨ ∃ u ∈ g, u = [] := by
  classical
  by_cases bad : [] ∈ g
  · exact Or.inr ⟨[],bad,rfl⟩
  left
  intro u m h
  have nz : u ≠ [] := fun nil => bad (nil ▸ m)
  obtain ⟨j,t⟩ := List.exists_mem_of_ne_nil u nz
  let v : K → Bool := fun k => !(decide (k ∈ u))
  have p : v i = true := by simp [v,h]
  exact ⟨v,⟨p,⟨j,by simp [v,t]⟩,i,p⟩,by simp [v]⟩
theorem anchor (ca : covers xs a) (cb : covers xs b) (sa : split a) (sb : split b)
    (i : K) (e : ∀ v : K → Bool, v i = true → Isolation60.mixed v → view a v = view b v) :
    ∀ v, view a v = view b v := by
  obtain pa|⟨r,m,n⟩ := tests i a
  · obtain pb|⟨t,k,l⟩ := tests i b
    · exact identify ca cb sa sb pa pb fun v m => e v m.1 m.2
    · exact False.elim (cb.1 t k l)
  · exact False.elim (ca.1 r m n)
-- If blocks may overlap, observing pivot-positive assignments alone can miss an entire reading.
theorem crossing : let a : Group Bool := [[true,false],[true]]
    let b : Group Bool := [[true,false]]
    covers [true,false] a ∧ covers [true,false] b ∧
    (∀ v, v true = true → view a v = view b v) ∧ view a (!·) ≠ view b (!·) := by
  intro a b
  refine ⟨?_,?_,?_,by decide⟩
  · simp [covers,a]
  · simp [covers,b]
  · intro v h; simp [view,a,b,h]
end Partition60

#print axioms Partition60.test
#print axioms Partition60.restore
#print axioms Partition60.identify
#print axioms Partition60.tests
#print axioms Partition60.anchor
#print axioms Partition60.crossing
