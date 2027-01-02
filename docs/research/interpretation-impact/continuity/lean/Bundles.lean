import Core

namespace Safe46
variable {W I V J : Type}
variable (t : Ticket W I V)
def Bad (D : W → Prop) (i : I) := ∃ w, D w ∧ t.old i ≠ t.fresh w i

-- Forgetting whole worlds can be harmless, but not the last counterexample
-- for a releasable component. A table is never used to certify its own scope.
theorem last_witness {L D : W → Prop} (l : Live L) (d : Live D) :
    Correct t D (Need t L) ↔ ∀ i, t.valid i → Bad t D i → Bad t L i := by
  rw [correct_iff]
  constructor
  · intro h i v b
    have n := h i ((counter_or_gate t D i).2 (.inr (.inr b)))
    rcases (counter_or_gate t L i).1 n with e|e|e
    · exact (e l).elim
    · exact (e v).elim
    · exact e
  · intro h i n
    apply (counter_or_gate t L i).2
    rcases (counter_or_gate t D i).1 n with e|e|e
    · exact (e d).elim
    · exact .inr (.inl e)
    · by_cases v : t.valid i
      · exact .inr (.inr (h i v e))
      · exact .inr (.inl v)

theorem exact_reduction {L D : W → Prop} (sub : Sub L D) (l : Live L) :
    (∀ i, Need t D i ↔ Need t L i) ↔ ∀ i, t.valid i → Bad t D i → Bad t L i := by
  obtain ⟨w,hw⟩ := l
  have eq := last_witness t (L := L) (D := D) ⟨w,hw⟩ ⟨w,sub w hw⟩
  exact ⟨fun h => eq.mp ((correct_iff t D _).2 fun i => (h i).1),
    fun h i => ⟨(correct_iff t D _).1 (eq.mpr h) i,
      fun n s => n (subset_clear t sub ⟨w,hw⟩ s)⟩⟩

-- The library can include tasks covering several components at once.
def Hit (serves : J → I → Prop) (jobs : List J) (i : I) :=
  ∃ j ∈ jobs, serves j i

theorem service_iff (D : W → Prop) (serves : J → I → Prop) (jobs : List J) :
    Correct t D (Hit serves jobs) ↔
      ∀ i, Need t D i → ∃ j ∈ jobs, serves j i :=
  correct_iff t D _

theorem impossible (D : W → Prop) (serves : J → I → Prop) {i : I}
    (n : Need t D i) (blocked : ∀ j, ¬ serves j i) :
    ¬ ∃ jobs, Correct t D (Hit serves jobs) := by
  rintro ⟨jobs,c⟩
  obtain ⟨j,_,hj⟩ := (service_iff t D serves jobs).1 c i n
  exact blocked j hj

/- Integer dual certificate for nonnegative additive job prices. No claim
   that the relaxation is tight. The demands can be a lower bound subset. -/
def bill {A : Type} (f : A → Nat) : List A → Nat
  | [] => 0
  | a :: xs => f a + bill f xs

theorem bill_mono {A : Type} {f g : A → Nat} (xs : List A)
    (le : ∀ i ∈ xs, f i ≤ g i) : bill f xs ≤ bill g xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (le _ (by simp)) (ih fun i h => le i (by simp [h]))

theorem one_le {A : Type} (f : A → Nat) (xs : List A) {x : A}
    (hx : x ∈ xs) : f x ≤ bill f xs := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with e|h
    · subst y
      exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

theorem split_bill {A : Type} (xs : List A) (f g : A → Nat) :
    bill (fun x => f x + g x) xs = bill f xs + bill g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [bill,ih];omega

theorem swap_bill (charge : J → I → Nat) (rows : List I) (jobs : List J) :
    bill (fun i => bill (fun j => charge j i) jobs) rows =
    bill (fun j => bill (charge j) rows) jobs := by
  induction jobs with
  | nil =>
    induction rows with
    | nil => rfl
    | cons x xs ih => simpa [bill] using ih
  | cons j js ih =>
    simp only [bill]
    rw [split_bill,ih]

theorem scale_bill (scale : Nat) (price : J → Nat) (jobs : List J) :
    bill (fun j => scale * price j) jobs = scale * bill price jobs := by
  induction jobs with
  | nil => simp [bill]
  | cons j js ih => simp [bill,ih,Nat.mul_add]

structure Lower (must : I → Prop) (serves : J → I → Prop)
    (price : J → Nat) (rows : List I) (weight : I → Nat)
    (charge : J → I → Nat) (scale : Nat) : Prop where
  positive : 0 < scale
  demand : ∀ i ∈ rows, must i
  pays : ∀ j i, serves j i → weight i ≤ charge j i
  capacity : ∀ j, bill (charge j) rows ≤ scale * price j

theorem lower_bill {D : W → Prop} {serves : J → I → Prop} {price : J → Nat}
    {rows : List I} {weight : I → Nat} {charge : J → I → Nat} {scale : Nat}
    (cert : Lower (Need t D) serves price rows weight charge scale)
    (jobs : List J) (safe : Correct t D (Hit serves jobs)) :
    bill weight rows ≤ scale * bill price jobs := by
  have le : ∀ i ∈ rows, weight i ≤ bill (fun j => charge j i) jobs := by
    intro i hi
    obtain ⟨j,hj,s⟩ := (service_iff t D serves jobs).1 safe i (cert.demand i hi)
    exact Nat.le_trans (cert.pays j i s) (one_le (fun k => charge k i) jobs hj)
  have cut := bill_mono (f := weight) (g := fun i => bill (fun j => charge j i) jobs) rows le
  rw [swap_bill] at cut
  rw [← scale_bill]
  exact Nat.le_trans cut (bill_mono jobs fun j _ => cert.capacity j)

-- Costs in the denominator are always integral. Thus even a fractional bound
-- strictly above the preceding integer can establish exact optimality.
theorem rounded_optimum {D : W → Prop} {serves : J → I → Prop} {price : J → Nat}
    {rows : List I} {weight : I → Nat} {charge : J → I → Nat} {scale : Nat}
    (cert : Lower (Need t D) serves price rows weight charge scale)
    (chosen : List J) (valid : Correct t D (Hit serves chosen))
    (tight : scale * bill price chosen < bill weight rows + scale) :
    Correct t D (Hit serves chosen) ∧
      ∀ others, Correct t D (Hit serves others) → bill price chosen ≤ bill price others := by
  refine ⟨valid,?_⟩
  intro others safe
  have lo := lower_bill t cert others safe
  apply Classical.byContradiction
  intro n
  have l : bill price others + 1 ≤ bill price chosen := by omega
  have m := Nat.mul_le_mul_left scale l
  rw [Nat.mul_add,Nat.mul_one] at m
  omega

end Safe46
