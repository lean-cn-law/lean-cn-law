import Product

/- All assertions in this module concern EXTENDING A POSITIVE LIST.
   Outside that list nothing negative is asserted about any real product. -/
namespace S1List
open JMJoint
variable {B C : Type}

def extend (m : B → C → Prop) (xs : List (B × C)) (b : B) (c : C) :=
  m b c ∨ (b,c) ∈ xs

def soleGap (m : B → C → Prop) (x : B × C) :=
  ¬ m x.1 x.2 ∧ ∀ c, c ≠ x.2 → m x.1 c

theorem two_only (q : B → Prop) (u v : B) (small : ∀ b, q b → b = u ∨ b = v) :
    ¬ three q := by
  rintro ⟨a,b,c,ab,ac,bc,ha,hb,hc⟩
  rcases small a ha with rfl|rfl <;> rcases small b hb with h|h <;>
    rcases small c hc with k|k <;> simp_all

theorem member_required (q : B → Prop) (u a b : B) (many : three q)
    (sub : ∀ z, q z → z = u ∨ z = a ∨ z = b) :
    a ≠ u ∧ a ≠ b ∧ q a := by
  classical
  by_cases h : a ≠ u ∧ a ≠ b ∧ q a
  · exact h
  · exfalso
    refine two_only q u b ?_ many
    intro z hz
    rcases sub z hz with hu|ha|hb
    · exact .inl hu
    · subst z
      by_cases eu : a = u
      · exact .inl eu
      by_cases eb : a = b
      · exact .inr eb
      exact False.elim (h ⟨eu,eb,hz⟩)
    · exact .inr hb

theorem at_least_two (m : B → C → Prop) (u : B)
    (old : ∀ b, candidate m b → b = u) (xs : List (B × C))
    (ok : three (candidate (extend m xs))) : 2 ≤ xs.length := by
  classical
  cases xs with
  | nil =>
    apply False.elim
    refine two_only _ u u ?_ ok
    exact fun b h => .inl (old b (by simpa [candidate,extend] using h))
  | cons x tail =>
    cases tail with
    | cons => simp
    | nil =>
      apply False.elim
      refine two_only _ u x.1 ?_ ok
      intro b h
      by_cases e : b = x.1
      · exact .inr e
      · left
        refine old b (fun c => ?_)
        rcases h c with yes|yes
        · exact yes
        · exact False.elim (e (congrArg Prod.fst (List.mem_singleton.mp yes)))

theorem gap_of_row (m : B → C → Prop) (u : B) (old : ∀ b, candidate m b → b = u)
    (x y : B × C) (xu : x.1 ≠ u) (xy : x.1 ≠ y.1)
    (new : candidate (extend m [x,y]) x.1) : soleGap m x := by
  classical
  have rest : ∀ c, c ≠ x.2 → m x.1 c := by
    intro c no
    rcases new c with h|h
    · exact h
    · rcases List.mem_cons.mp h with e|e
      · exact False.elim (no (congrArg Prod.snd e))
      · have eq : (x.1,c) = y := List.mem_singleton.mp e
        have clash := congrArg Prod.fst eq
        exact False.elim (xy clash)
  refine ⟨?_,rest⟩
  intro was
  apply xu
  apply old
  intro c
  by_cases e : c = x.2
  · exact e.symm ▸ was
  · exact rest c e

-- This equivalence quantifies over unlisted identities too, including a
-- previously unseen brand. The original common brand is an explicit premise.
theorem exact_pairs (m : B → C → Prop) (u : B)
    (unique : ∀ b, candidate m b → b = u) (base : candidate m u) (x y : B × C) :
    three (candidate (extend m [x,y])) ↔
      x.1 ≠ y.1 ∧ x.1 ≠ u ∧ y.1 ≠ u ∧ soleGap m x ∧ soleGap m y := by
  classical
  constructor
  · intro h
    have sub : ∀ z, candidate (extend m [x,y]) z → z = u ∨ z = x.1 ∨ z = y.1 := by
      intro z hz
      by_cases hx : z = x.1
      · exact .inr (.inl hx)
      by_cases hy : z = y.1
      · exact .inr (.inr hy)
      left
      apply unique
      intro c
      rcases hz c with a|a
      · exact a
      · rcases List.mem_cons.mp a with e|e
        · exact False.elim (hx (congrArg Prod.fst e))
        · exact False.elim (hy (congrArg Prod.fst (List.mem_singleton.mp e)))
    obtain ⟨xu,xy,hx⟩ := member_required _ _ _ _ h sub
    obtain ⟨yu,yx,hy⟩ := member_required _ u y.1 x.1 h
      (fun z hz => (sub z hz).imp_right Or.symm)
    refine ⟨xy,xu,yu,gap_of_row m u unique x y xu xy hx,gap_of_row m u unique y x yu yx ?_⟩
    intro c
    rcases hy c with e|e
    · exact .inl e
    · right
      simpa [or_comm] using e
  · rintro ⟨xy,xu,yu,⟨_,hx⟩,⟨_,hy⟩⟩
    refine ⟨x.1,y.1,u,xy,xu,yu,?_,?_,fun c => .inl (base c)⟩
    · intro c
      by_cases e : c = x.2
      · exact .inr (by simp [e])
      · exact .inl (hx c e)
    · intro c
      by_cases e : c = y.2
      · exact .inr (by simp [e])
      · exact .inl (hy c e)

-- Even after repairing the projection, product-level support may still fail.
theorem same_display_opposite (m : B → C → Prop) (tag : C → Bool)
    (c d : C) (diff : tag c ≠ tag d) (many : three (candidate m)) :
    ∃ e f : B → Bool → C → Prop, projected e = m ∧ projected f = m ∧
      three (joint e) ∧ ¬ three (joint f) := by
  obtain ⟨e,he,eq⟩ := (exact_range m tag c d diff (candidate m)).mpr (fun _ x => x)
  obtain ⟨f,hf,none⟩ := (exact_range m tag c d diff (fun _ => False)).mpr
    (fun _ h => False.elim h)
  refine ⟨e,f,he,hf,eq.symm ▸ many,?_⟩
  rw [none]
  exact fun ⟨_,_,_,_,_,_,bad,_⟩ => bad
end S1List
