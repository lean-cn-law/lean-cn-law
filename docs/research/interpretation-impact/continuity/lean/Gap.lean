import Facts
namespace Nested

-- Full cube of a fixed length. This target is the route, not every possible
-- legal reason or the authority of an external document.
def routeCert (xs : List Bool) (m : Mask) :=
  ∀ ys, agrees xs ys m → depth ys = depth xs

def prefixMask : List Bool → Mask
  | [] => fun _ => false
  | false::_ => put true (fun _ => false)
  | true::xs => put true (prefixMask xs)

theorem prefix_sufficient (xs : List Bool) : routeCert xs (prefixMask xs) := by
  induction xs with
  | nil => intro ys a; cases ys <;> simp_all [agrees]
  | cons x xs ih =>
    intro ys a
    cases ys with
    | nil => simp [agrees] at a
    | cons y ys =>
      obtain ⟨front,other⟩ := a
      cases x with
      | false =>
        have e : false = y := front rfl
        simp [← e,depth]
      | true =>
        have e : true = y := front rfl
        simp [← e,depth,ih ys other]

theorem route_minimum (xs : List Bool) (m : Mask) (ok : routeCert xs m) :
    fee xs (prefixMask xs) ≤ fee xs m := by
  induction xs generalizing m with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have head : m 0 = true := by
      cases h : m 0 with
      | true => rfl
      | false =>
        have e := ok ((!x)::xs) ⟨fun a => by simp [h] at a,self_ok xs _⟩
        cases x <;> simp [depth] at e
    cases x with
    | false =>
      change 1 + fee xs (fun _ => false) ≤ (if m 0 then 1 else 0) + fee xs (tail m)
      simp [free,head]
    | true =>
      have suff : routeCert xs (tail m) := by
        intro ys a
        have e := ok (true::ys) ⟨fun _ => rfl,a⟩
        simpa [depth] using e
      change 1 + fee xs (prefixMask xs) ≤ (if m 0 then 1 else 0) + fee xs (tail m)
      rw [ite_eq_left head]
      exact Nat.add_le_add_left (ih _ suff) 1

theorem prefix_price (xs : List Bool) :
    fee xs (prefixMask xs) = min xs.length (depth xs + 1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | false =>
      change 1 + fee xs (fun _ => false) = min (xs.length + 1) 1
      rw [free]; omega
    | true =>
      change 1 + fee xs (prefixMask xs) = min (xs.length + 1) (depth xs + 1 + 1)
      omega

-- Adding two active guards increases route evidence by two bits but
-- answer evidence by one bit, whichever value the suffix returns.
theorem pair_price (xs : List Bool) :
    fee (true::true::xs) (pick (true::true::xs)) = 1 + fee xs (pick xs) := by
  change (if !judge (true::xs) then 1 else 0) +
    ((if !judge xs then 1 else 0) + fee xs (pick xs)) = _
  cases h : judge xs <;> simp [judge,h]

theorem exact_gap (xs : List Bool) :
    fee xs (pick xs) + depth xs / 2 = fee xs (prefixMask xs) := by
  match xs with
  | [] => rfl
  | false::_ => simp [pick,depth,prefixMask]
  | [true] => rfl
  | true::false::_ => simp [pick,depth,prefixMask,judge]
  | true::true::zs =>
    rw [pair_price]
    have h := exact_gap zs
    change 1 + fee zs (pick zs) + (depth zs + 1 + 1) / 2 =
      1 + (1 + fee zs (prefixMask zs))
    omega

theorem two_targets (xs : List Bool) :
    (∃ m, routeCert xs m ∧ forces xs m ∧ fee xs m = fee xs (pick xs)) ↔
      depth xs < 2 := by
  have g := exact_gap xs
  constructor
  · rintro ⟨m,route,_,cost⟩
    have le := route_minimum xs m route
    omega
  · intro small
    refine ⟨prefixMask xs,prefix_sufficient xs,?_,by omega⟩
    intro ys a
    rw [parity,parity,(prefix_sufficient xs) ys a]

end Nested
