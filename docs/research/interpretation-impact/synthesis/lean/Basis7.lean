import Cut7
/- Finite evidence names suffice. The set of attack worlds, source
   completions and allowed interpretations can still be infinite. -/
namespace S7.System
open Classical
variable {E : Type} (a b : System E)

noncomputable def weight (p : E → Prop) : List E → Nat
 | [] => 0
 | x::xs => (if p x then 1 else 0) + weight p xs

theorem weak (r q : E → Prop) (sub : ∀ i, r i → q i) (xs : List E) :
    weight r xs ≤ weight q xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [weight,weight]
    apply Nat.add_le_add _ ih
    by_cases h : r x
    · simp [h,sub _ h]
    · simp [h]

theorem strict (r q : E → Prop) (sub : ∀ i, r i → q i) (x : E)
    (miss : ¬r x) (taken : q x) (xs : List E) (mem : x ∈ xs) :
    weight r xs < weight q xs := by
  induction xs with
  | nil => simp at mem
  | cons y ys ih =>
    rw [weight,weight]
    rcases List.mem_cons.mp mem with e|e
    · subst y
      simp only [ite_eq_right miss,ite_eq_left taken]
      exact Nat.add_lt_add_of_lt_of_le (by decide) (weak _ _ sub _)
    · apply Nat.add_lt_add_of_le_of_lt _ (ih e)
      by_cases h : r y
      · simp [h,sub _ h]
      · simp [h]

theorem smaller (xs : List E) (full : ∀ e, e ∈ xs) (r q : E → Prop)
    (sub : ∀ i, r i → q i) (ne : r ≠ q) :
    weight r xs < weight q xs := by
  apply Classical.byContradiction
  intro u
  apply ne
  funext x
  exact propext ⟨sub x,fun v =>
    Classical.byContradiction (fun h => u (strict r q sub x h v xs (full x)))⟩

theorem finiteEvidence (xs : List E) (full : ∀ e, e ∈ xs) :
    a.wellBased b := by
  have aux : ∀ m r, weight r xs ≤ m → a.extra b r → (a.basis b).inherited r := by
    intro m
    induction m with
    | zero =>
      intro r card ext
      refine ⟨r,⟨ext,?_⟩,fun _ v => v⟩
      intro q _ sub
      apply Classical.byContradiction
      intro ne
      have := smaller xs full q r sub ne
      omega
    | succ m ih =>
      intro r card ext
      by_cases e : a.essential b r
      · exact ⟨r,e,fun _ x => x⟩
      have t : ∃ q, a.extra b q ∧ (∀ i, q i → r i) ∧ q ≠ r := by
        apply Classical.byContradiction
        intro no
        exact e ⟨ext,fun q v sub => Classical.byContradiction (fun h => no ⟨q,v,sub,h⟩)⟩
      obtain ⟨q,v,sub,h⟩ := t
      have := smaller xs full q r sub h
      obtain ⟨z,u,p⟩ := ih q (by omega) v
      exact ⟨z,u,fun i y => sub i (p i y)⟩
  exact fun r v => aux (weight r xs) r (Nat.le_refl _) v

theorem finiteLeast (xs : List E) (full : ∀ e, e ∈ xs) :
    a.refinementTarget b (a.basis b) ∧
    ∀ z, (∀ r, z.row r → b.row r) → a.refinementTarget b z →
      ∀ r, (a.basis b).row r → z.row r :=
  a.basisLeast b (a.finiteEvidence b xs full)

-- Every missing member has a certificate which succeeds on the old
-- version and every other new blocker, but fails on that member.
theorem indispensable (r : E → Prop) (h : a.essential b r) :
    a.safe (fun e => ¬r e) ∧ ¬b.safe (fun e => ¬ r e) ∧
    ∀ q, b.row q → q ≠ r → hit (fun e => ¬r e) q := by
  have f := b.fresh a r h.1
  refine ⟨f.1,f.2,?_⟩
  intro q v ne
  apply Classical.byContradiction
  intro l
  have sub : ∀ e, q e → r e :=
    fun e y => Classical.byContradiction fun z => l ⟨e,z,y⟩
  have n : ¬a.inherited q := by
    rintro ⟨p,o,k⟩
    exact h.1.2 ⟨p,o,fun e w => sub _ (k _ w)⟩
  exact ne (h.2 q ⟨v,n⟩ sub)
end S7.System
