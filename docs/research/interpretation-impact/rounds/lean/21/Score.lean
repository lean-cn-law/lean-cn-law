namespace Score21
variable {X I : Type}

-- Each reading has ONE assignment across all probes.
def points (Q : List X) (p : X → Bool) : Nat :=
  (Q.filter p).length
def lo (xs : List I) (f : I → Nat) (base : Nat) :=
  xs.foldr (fun i a => min (f i) a) base
def hi (xs : List I) (f : I → Nat) :=
  xs.foldr (fun i a => max (f i) a) 0

theorem leLo (xs : List I) (f : I → Nat) (n b : Nat) :
    n ≤ lo xs f b ↔ n ≤ b ∧ ∀ i ∈ xs, n ≤ f i := by
  induction xs with
  | nil => simp [lo]
  | cons i xs h =>
    change n ≤ min (f i) (lo xs f b) ↔ _
    have e : n ≤ min (f i) (lo xs f b) ↔ n ≤ f i ∧ n ≤ lo xs f b := by omega
    rw [e,h,List.forall_mem_cons]
    exact ⟨fun p => ⟨p.2.1,p.1,p.2.2⟩,fun p => ⟨p.2.1,p.1,p.2.2⟩⟩

theorem hiLe (xs : List I) (f : I → Nat) (n : Nat) :
    hi xs f ≤ n ↔ ∀ i ∈ xs, f i ≤ n := by
  induction xs with
  | nil => simp [hi]
  | cons i xs h =>
    change max (f i) (hi xs f) ≤ n ↔ _
    rw [List.forall_mem_cons,← h]
    omega

theorem endpointWitness (x : I) (xs : List I) (f : I → Nat) (b : Nat)
    (bound : ∀ i, f i ≤ b) :
    (∃ i ∈ x::xs, f i = lo (x::xs) f b) ∧ (∃ i ∈ x::xs, f i = hi (x::xs) f) := by
  induction xs generalizing x with
  | nil => exact ⟨⟨x,by simp, by simp [lo,Nat.min_eq_left (bound x)]⟩,
                  ⟨x,by simp,by simp [hi]⟩⟩
  | cons y ys ih =>
    obtain ⟨⟨u,h,e⟩,⟨v,k,z⟩⟩ := ih y
    constructor
    · change ∃ i ∈ x::y::ys, f i = min (f x) (lo (y::ys) f b)
      rw [← e]
      by_cases a : f x ≤ f u
      · exact ⟨x,by simp,(Nat.min_eq_left a).symm⟩
      · exact ⟨u,List.mem_cons_of_mem _ h,(Nat.min_eq_right (by omega)).symm⟩
    · change ∃ i ∈ x::y::ys, f i = max (f x) (hi (y::ys) f)
      rw [← z]
      by_cases a : f v ≤ f x
      · exact ⟨x,by simp,(Nat.max_eq_left a).symm⟩
      · exact ⟨v,List.mem_cons_of_mem _ k,(Nat.max_eq_right (by omega)).symm⟩

theorem refineBounds (small big : List I) (f : I → Nat) (b : Nat)
    (sub : ∀ i ∈ small, i ∈ big) :
    lo big f b ≤ lo small f b ∧ hi small f ≤ hi big f := by
  have a := (leLo big f _ b).mp (Nat.le_refl (lo big f b))
  have z := (hiLe big f _).mp (Nat.le_refl (hi big f))
  exact ⟨(leLo small f _ b).mpr ⟨a.1,fun i e => a.2 i (sub i e)⟩,
    (hiLe small f _).mpr (fun i e => z i (sub i e))⟩

theorem pointwiseUpper (Q : List X) (p r : X → Bool)
    (inc : ∀ x ∈ Q, p x = true → r x = true) :
    points Q p ≤ points Q r ∧
    (points Q p = points Q r ↔ ∀ x ∈ Q, r x = true → p x = true) := by
  induction Q with
  | nil => simp [points]
  | cons x q ih =>
    have hd := inc x (by simp)
    have z := ih (fun y e => inc y (by simp [e]))
    have m := z.1
    have e := z.2
    rw [List.forall_mem_cons]
    unfold points at *
    cases a : p x <;> cases b : r x <;>
      simp [a,b] at hd ⊢ <;> first | exact ⟨m,e⟩ | omega

theorem coherentTop (Q : List X) (xs : List I) (f : I → X → Bool) :
    let possible := fun x => xs.any (fun i => f i x)
    ∀ i ∈ xs, points Q (f i) ≤ points Q possible ∧
      (points Q (f i) = points Q possible ↔
        ∀ x ∈ Q, possible x = true → f i x = true) := by
  intro p i h
  exact pointwiseUpper Q (f i) p (fun x _ hx => List.any_eq_true.mpr ⟨i,h,hx⟩)

theorem coherentBottom (Q : List X) (xs : List I) (f : I → X → Bool) :
    let certain := fun x => xs.all (fun i => f i x)
    ∀ i ∈ xs, points Q certain ≤ points Q (f i) ∧
      (points Q certain = points Q (f i) ↔
        ∀ x ∈ Q, f i x = true → certain x = true) := by
  intro p i h
  exact pointwiseUpper Q p (f i) (fun _ _ hx => List.all_eq_true.mp hx i h)

theorem marginalFails :
    let q := [false,true]
    let f := fun (i x : Bool) => i == x
    points q (fun x => q.any (fun i => f i x)) = 2 ∧
    points q (fun x => q.all (fun i => f i x)) = 0 ∧
    lo q (fun i => points q (f i)) 2 = 1 ∧
    hi q (fun i => points q (f i)) = 1 := by decide
end Score21

#print axioms Score21.leLo
#print axioms Score21.hiLe
#print axioms Score21.endpointWitness
#print axioms Score21.refineBounds
#print axioms Score21.pointwiseUpper
#print axioms Score21.coherentTop
#print axioms Score21.coherentBottom
#print axioms Score21.marginalFails
