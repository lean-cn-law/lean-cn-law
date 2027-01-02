import End

namespace Safe46
variable {W I V J : Type}

-- Two disjoint cost accounts may be rounded separately. The premise for
-- addition is charged cost, not the number of demands or independent sources.
theorem two_cuts (t : Ticket W I V) (D : W → Prop)
    (serves : J → I → Prop) (fee p q : J → Nat)
    (budget : ∀ j, p j + q j ≤ fee j)
    (a b : Nat)
    (one : ∀ js, Correct t D (Hit serves js) → a ≤ bill p js)
    (two : ∀ js, Correct t D (Hit serves js) → b ≤ bill q js)
    (jobs : List J) (c : Correct t D (Hit serves jobs)) :
    a + b ≤ bill fee jobs := by
  have bound : bill (fun j => p j + q j) jobs ≤ bill fee jobs :=
    bill_mono jobs fun j _ => budget j
  rw [split_bill] at bound
  exact Nat.le_trans (Nat.add_le_add (one jobs c) (two jobs c)) bound

-- Preserve the event history, even if a certified old value equals the replay.
inductive Status | replayed | carried | unknown deriving DecidableEq, Repr
structure Record (V : Type) where
  value : V
  status : Status
  currentGrant : Bool

def eligible (r : Record V) : Bool := r.currentGrant && (r.status == .replayed)

theorem projection (a b : Record V) :
    a = b ↔ a.value = b.value ∧ a.status = b.status ∧ a.currentGrant = b.currentGrant := by
  cases a; cases b; simp

theorem dispatch_gap (v : V) :
    let a : Record V := ⟨v,.replayed,true⟩
    let b : Record V := ⟨v,.carried,true⟩
    a.value = b.value ∧ a ≠ b ∧ eligible a ≠ eligible b := by
  simp [eligible]

-- A receipt of execution through the current callback cannot be inferred
-- from a payload alone. This toy receipt never asserts a human approval.
theorem not_from_value [Inhabited V] :
    ¬ ∃ decode : V → Bool, ∀ r : Record V, decode r.value = eligible r := by
  exact blind Record.value eligible
    (x := ⟨default,.replayed,true⟩) (y := ⟨default,.carried,true⟩) rfl (by simp [eligible])

-- A relational certificate transfers across multiple revisions only
-- along the very same middle state. Coverage of the composite must be proved.
theorem chain {X Y Z : Type} (a : X → V) (b : Y → V) (c : Z → V)
    (ab : X → Y → Prop) (bc : Y → Z → Prop) (ac : X → Z → Prop)
    (first : ∀ x y, ab x y → a x = b y)
    (second : ∀ y z, bc y z → b y = c z)
    (factorizes : ∀ x z, ac x z → ∃ y, ab x y ∧ bc y z) :
    ∀ x z, ac x z → a x = c z := by
  intro x z hx
  obtain ⟨y,h,g⟩ := factorizes x z hx
  exact (first x y h).trans (second y z g)

theorem split_middle :
    (∃ y : Bool, false = y) ∧ (∃ y : Bool, y = true) ∧
    ¬ ∃ y : Bool, false = y ∧ y = true := by
  exact ⟨⟨false,rfl⟩,⟨true,rfl⟩, fun ⟨_,h,g⟩ => Bool.noConfusion (h.trans g)⟩

-- A function of two inputs can change without either single-edit probe
-- showing it. The joint edit is not evidence unless it is feasible.
theorem joint_edit :
    let h := fun x y : Bool => x && y
    h false false = h true false ∧ h false false = h false true ∧
      h false false ≠ h true true := by decide
end Safe46
