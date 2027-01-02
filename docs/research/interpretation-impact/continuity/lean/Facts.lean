import Chain

namespace Nested

-- Unit cost, independently variable bit positions. The compared value is
-- judge, not the reason. No weighted or adaptive optimality is assumed.
abbrev Mask := Nat → Bool
def tail (m : Mask) : Mask := fun i => m (i+1)
def put (head : Bool) (m : Mask) : Mask
  | 0 => head
  | i+1 => m i

def agrees : List Bool → List Bool → Mask → Prop
  | [], [], _ => True
  | x::xs, y::ys, m => (m 0 = true → x = y) ∧ agrees xs ys (tail m)
  | _, _, _ => False

def fee : List Bool → Mask → Nat
  | [], _ => 0
  | _::xs, m => (if m 0 then 1 else 0) + fee xs (tail m)

def forces (xs : List Bool) (m : Mask) : Prop :=
  ∀ ys, agrees xs ys m → judge ys = judge xs

def pick : List Bool → Mask
  | [] => fun _ => false
  | false::_ => put true (fun _ => false)
  | true::xs => put (!judge xs) (pick xs)

theorem self_ok (xs : List Bool) (m : Mask) : agrees xs xs m := by
  induction xs generalizing m with
  | nil => trivial
  | cons _ xs h => exact ⟨fun _ => rfl,h _⟩

theorem free (xs : List Bool) : fee xs (fun _ => false) = 0 := by
  induction xs with
  | nil => rfl
  | cons _ xs h => simp [fee]; exact h

theorem necessary_head (x : Bool) (xs : List Bool) (m : Mask)
    (ok : forces (x::xs) m) (t : judge xs = false) : m 0 = true := by
  cases h : m 0 with
  | true => rfl
  | false =>
    have same := ok ((!x)::xs) ⟨fun a => by simp [h] at a,self_ok xs _⟩
    cases x <;> simp [judge,t] at same

theorem need_suffix (xs : List Bool) (m : Mask)
    (ok : forces (true::xs) m) : forces xs (tail m) := by
  intro ys a
  have eq := ok (true::ys) ⟨fun _ => rfl,a⟩
  simpa [judge] using eq

theorem positive (xs : List Bool) (m : Mask) (yes : judge xs = true)
    (ok : forces xs m) : 1 ≤ fee xs m := by
  cases xs with
  | nil => simp [judge] at yes
  | cons x ys =>
    have z : judge ys = false := by cases x <;> simp [judge] at yes; exact yes
    simp [fee,necessary_head x ys m ok z]

-- To force a false head with no head observation, the entire tail must
-- force true. This alternative may tie the head's price, never undercut it.
theorem false_choice (xs : List Bool) (m : Mask)
    (ok : forces (false::xs) m) (skip : m 0 = false) :
    judge xs = true ∧ forces xs (tail m) := by
  have h : ∀ ys, agrees xs ys (tail m) → judge ys = true := by
    intro ys a
    have eq := ok (true::ys) ⟨fun c => by simp [skip] at c,a⟩
    simpa [judge] using eq
  have orig := h xs (self_ok xs _)
  exact ⟨orig,fun ys a => (h ys a).trans orig.symm⟩

theorem enough (xs : List Bool) : forces xs (pick xs) := by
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
        simp [judge,← e]
      | true =>
        have b : judge ys = judge xs := ih ys other
        cases h : judge xs with
        | true => simp [judge,b,h]
        | false =>
          have e : true = y := front (by simp [pick,put,h])
          simp [judge,b,e.symm]

theorem least_questions (xs : List Bool) (m : Mask) (ok : forces xs m) :
    fee xs (pick xs) ≤ fee xs m := by
  induction xs generalizing m with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    cases x with
    | false =>
      change 1 + fee xs (fun _ => false) ≤ (if m 0 then 1 else 0) + fee xs (tail m)
      rw [free]
      cases h : m 0 with
      | true => simp
      | false =>
        obtain ⟨yes,p⟩ := false_choice xs m ok h
        simpa using positive xs (tail m) yes p
    | true =>
      apply Nat.add_le_add _ (ih _ (need_suffix xs m ok))
      change (if !judge xs then 1 else 0) ≤ (if m 0 then 1 else 0)
      cases h : judge xs with
      | true => simp
      | false => simp [necessary_head true xs m ok h]

theorem minimum (xs : List Bool) :
    forces xs (pick xs) ∧ ∀ m, forces xs m → fee xs (pick xs) ≤ fee xs m :=
  ⟨enough xs,least_questions xs⟩

theorem answer_not_path :
    agrees [true,true] [false,true] (pick [true,true]) ∧
    judge [true,true] = judge [false,true] ∧ depth [true,true] ≠ depth [false,true] := by
  exact ⟨⟨by decide,⟨fun _ => rfl,trivial⟩⟩,rfl,by decide⟩

theorem correlated :
    fee [false,false] (pick [false,false]) = 1 ∧
    ∀ x : List Bool, x = [false,false] ∨ x = [true,true] →
      judge x = judge [false,false] := by
  refine ⟨rfl,?_⟩
  rintro x (rfl|rfl) <;> rfl
end Nested
