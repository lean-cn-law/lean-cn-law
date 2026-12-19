import Groups63

/-!
Sharp distinction between a fixed list of individual licences, questions
about groups, and marginal knowledge of the individual switches.
-/
namespace Permissions63
open Pool63
variable {W Y : Type} {m : W → Prop} {f : W → Y}

def determines (m : W → Prop) (f : W → Y) (seen : W → Prop) :=
  ∀ s t : Pool m, (∀ w, seen w → (s.val w ↔ t.val w)) → out f s = out f t
def constant (m : W → Prop) (f : W → Y) :=
  ∀ r, m r → ∀ t, m t → f r = f t

theorem pointwise (seen : W → Prop) :
    determines m f seen ↔ constant m f ∨ (∀ w, m w → seen w) := by
  constructor
  · intro h
    by_cases c : constant m f
    · exact Or.inl c
    right
    intro w a
    apply Classical.byContradiction
    intro n
    apply c
    have same (r : W) (u : m r) : f r = f w := by
      let S : Pool m := ⟨fun i => i = r,⟨r,rfl⟩,fun i e => e.symm ▸ u⟩
      let T : Pool m := ⟨fun i => i = r ∨ i = w,⟨r,Or.inl rfl⟩,by
        rintro i (rfl|rfl) <;> assumption⟩
      have eq := h S T fun i v => ⟨Or.inl,fun k =>
        Or.resolve_right k (fun e => n (e ▸ v))⟩
      have good : out f T (f w) := ⟨w,Or.inr rfl,rfl⟩
      rw [← eq] at good
      obtain ⟨z,b,q⟩ := good
      change z = r at b
      exact b ▸ q
    exact fun r u t v => (same r u).trans (same t v).symm
  · rintro (c|c) s t h
    · obtain ⟨r,u⟩ := s.property.1
      obtain ⟨v,j⟩ := t.property.1
      funext y
      apply propext
      exact ⟨fun ⟨i,z,e⟩ => ⟨v,j,(c v (t.property.2 v j) i (s.property.2 i z)).trans e⟩,
        fun ⟨i,z,e⟩ => ⟨r,u,(c r (s.property.2 r u) i (t.property.2 i z)).trans e⟩⟩
    · funext y
      apply propext
      exact ⟨fun ⟨i,z,e⟩ => ⟨i,(h i (c _ (s.property.2 _ z))).mp z,e⟩,
        fun ⟨i,z,e⟩ => ⟨i,(h i (c _ (t.property.2 _ z))).mpr z,e⟩⟩

open Cards63 Merits63 Boundary63 Concrete63
def marginal (M : Scheme → Prop) :=
  ((fun u => ∃ v, M ⟨u,v⟩), (fun v => ∃ u, M ⟨u,v⟩))
theorem same_signals : marginal diagonal = marginal (Menu false) := by
  apply Prod.ext
  · funext u
    apply propext
    exact ⟨fun _ => ⟨_,base false u⟩,fun _ => by
      cases u
      · exact ⟨_,Or.inl rfl⟩
      · exact ⟨_,Or.inr rfl⟩⟩
  · funext v
    apply propext
    constructor
    · rintro ⟨u,h⟩
      exact ⟨u,by cases v <;> simp [diagonal,Menu] at h ⊢⟩
    · rintro ⟨u,h⟩
      cases v with
      | substance => exact ⟨_,Or.inl rfl⟩
      | parallel => exact ⟨_,Or.inr rfl⟩
      | channel => simp [Menu] at h

theorem cannot_recover :
    ¬∃ d : ((Bool → Prop) × (Reading → Prop)) → Pair → Prop,
      ∀ M, Live M → (∀ r, M r → Menu false r) → d (marginal M) = May hidden M := by
  rintro ⟨d,h⟩
  have sub : ∀ r, diagonal r → Menu false r := by
    rintro r (rfl|rfl) <;> simp [Menu]
  have z := h diagonal ⟨_,Or.inl rfl⟩ sub
  rw [same_signals,h _ (live false) (fun _ q => q)] at z
  exact missed_middle.2.2.2.2 (z ▸ missed_middle.2.2.2.1)

theorem active_points (x : Facts) (l : Bool) (a : allowed x) (q : Scheme → Prop) :
    determines (Menu l) (joint x) q ↔
      (Ask63.ask x l).length = 0 ∨ (∀ w, Menu l w → q w) := by
  rw [pointwise, Ask63.none_iff a]
  rfl
end Permissions63
