import Std

namespace Bits54

variable {W P O : Type} {k b : Nat}

-- Delete one occupied slot and shift higher slots down by one.
theorem slots {n : Nat} (f : Fin k → Nat) (bounded : ∀ i, f i < n)
    (inj : ∀ i j, f i = f j → i = j) : k ≤ n := by
  induction k generalizing n with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ (bounded 0))
    | succ n =>
      let a := f 0
      let g (i : Fin k) := if f i.succ < a then f i.succ else f i.succ - 1
      have ne (i : Fin k) : f i.succ ≠ a := by
        intro h
        have eq : i.val + 1 = 0 := congrArg Fin.val (inj i.succ 0 h)
        omega
      apply Nat.succ_le_succ
      refine ih g ?_ ?_
      · intro i
        have hi := bounded i.succ
        have ha : a < n + 1 := bounded 0
        have hne := ne i
        unfold g
        split <;> omega
      · intro i j h
        have hi := ne i
        have hj := ne j
        have eq : f i.succ = f j.succ := by
          unfold g at h
          by_cases u : f i.succ < a <;> by_cases v : f j.succ < a <;> simp only [u,v,ite_true,ite_false] at h <;> omega
        exact Fin.ext (Nat.succ.inj (congrArg Fin.val (inj _ _ eq)))

def channel (L : W → P → Prop) (b : Nat) : Prop :=
  ∃ (enc : W → Fin (2^b)) (dec : Fin (2^b) → P → Prop), ∀ w, dec (enc w) = L w

def distinct (L : W → P → Prop) (r : Fin k → W) :=
  ∀ i j, L (r i) = L (r j) → i = j

def covers (L : W → P → Prop) (r : Fin k → W) :=
  ∀ w, ∃ i, L (r i) = L w

theorem lower (L : W → P → Prop) (r : Fin k → W) (sep : distinct L r)
    (h : channel L b) : k ≤ 2^b := by
  obtain ⟨e,d,ok⟩ := h
  refine slots (fun i => (e (r i)).val) (fun i => (e (r i)).isLt) ?_
  intro i j h
  exact sep i j ((ok _).symm.trans ((congrArg d (Fin.ext h)).trans (ok _)))

theorem upper (L : W → P → Prop) (r : Fin k → W) (all : covers L r)
    (h : k ≤ 2^b) : channel L b := by
  let ix (w : W) := Classical.choose (all w)
  let e (w : W) : Fin (2^b) := ⟨(ix w).val, Nat.lt_of_lt_of_le (ix w).isLt h⟩
  let d (m : Fin (2^b)) : P → Prop :=
    if u : m.val < k then L (r ⟨m.val,u⟩) else fun _ => False
  refine ⟨e,d,?_⟩
  intro w
  have t : (e w).val < k := (ix w).isLt
  unfold d
  simp only [t, ↓reduceDIte]
  exact Classical.choose_spec (all w)

theorem capacity (L : W → P → Prop) (r : Fin k → W) (all : covers L r)
    (sep : distinct L r) : channel L b ↔ k ≤ 2^b :=
  ⟨lower L r sep, upper L r all⟩

theorem unbounded (L : W → P → Prop)
    (many : ∀ n : Nat, ∃ r : Fin n → W, distinct L r) : ¬ ∃ m, channel L m := by
  rintro ⟨m,h⟩
  obtain ⟨r,s⟩ := many (2^m + 1)
  exact Nat.not_succ_le_self _ (lower L r s h)

def known (obs : W → O) (L : W → P → Prop) (b : Nat) :=
  ∃ (e : W → Fin (2^b)) (d : O → Fin (2^b) → P → Prop),
    ∀ w, d (obs w) (e w) = L w

abbrev Fiber (obs : W → O) (o : O) := {w : W // obs w = o}

def localTarget (obs : W → O) (L : W → P → Prop) (o : O) (x : Fiber obs o) := L x.val

theorem separate (obs : W → O) (L : W → P → Prop) :
    known obs L b ↔ ∀ o, channel (localTarget obs L o) b := by
  constructor
  · rintro ⟨e,d,h⟩ o
    refine ⟨fun x => e x.val,d o,?_⟩
    rintro ⟨w,rfl⟩
    exact h w
  · intro h
    let enc (o : O) := Classical.choose (h o)
    have ds (o : O) : ∃ d : Fin (2^b) → P → Prop,
        ∀ x : Fiber obs o, d (enc o x) = L x.val := Classical.choose_spec (h o)
    exact ⟨fun w => enc (obs w) ⟨w,rfl⟩,fun o => Classical.choose (ds o),
      fun w => Classical.choose_spec (ds (obs w)) ⟨w,rfl⟩⟩

theorem grouped (obs : W → O) (L : W → P → Prop) (size : O → Nat)
    (r : ∀ o, Fin (size o) → Fiber obs o)
    (all : ∀ o, covers (localTarget obs L o) (r o))
    (sep : ∀ o, distinct (localTarget obs L o) (r o)) :
    known obs L b ↔ ∀ o, size o ≤ 2^b := by
  rw [separate]
  exact forall_congr' fun o => capacity _ (r o) (all o) (sep o)

theorem zeroBits (obs : W → O) (L : W → P → Prop) :
    known obs L 0 ↔ ∀ x y, obs x = obs y → L x = L y := by
  constructor
  · rintro ⟨e,d,h⟩ x y eq
    have same : e x = e y := by
      have hx : (e x).val < 1 := (e x).isLt
      have hy : (e y).val < 1 := (e y).isLt
      apply Fin.ext
      omega
    rw [← h x, ← h y, eq, same]
  · intro h
    refine ⟨fun _ => ⟨0,by decide⟩,fun o _ p => ∃ w, obs w = o ∧ L w p,?_⟩
    intro w
    funext p
    apply propext
    constructor
    · rintro ⟨v,e,a⟩
      exact h v w e ▸ a
    · exact fun a => ⟨w,rfl,a⟩

end Bits54

#print axioms Bits54.slots
#print axioms Bits54.lower
#print axioms Bits54.upper
#print axioms Bits54.capacity
#print axioms Bits54.unbounded
#print axioms Bits54.separate
#print axioms Bits54.grouped
#print axioms Bits54.zeroBits
