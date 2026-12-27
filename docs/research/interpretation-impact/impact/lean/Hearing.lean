import Joint
import Dispatch

namespace Hearing
-- Four different observations which must not be collapsed.
inductive Action where | allowed | denied | noHearing | missing
def substantive : Action → Option Bool
  | .allowed => some true
  | .denied => some false
  | .noHearing | .missing => none

def compare (same : Bool) (a b : Action) : Option Bool :=
  if same then do
    let x ← substantive a
    let y ← substantive b
    pure (Signed.bit x y)
  else none

theorem compared_iff (same : Bool) (a b : Action) (d : Bool) :
    compare same a b = some d ↔
      same = true ∧ ∃ x y, substantive a = some x ∧ substantive b = some y ∧
        Signed.bit x y = d := by
  cases same <;> cases a <;> cases b <;> cases d <;> decide

theorem procedural (a : Action) : compare true .noHearing a = none := rfl
theorem otherQuestion (a b : Action) : compare false a b = none := rfl

-- No prior decision is invented: these are completions of an abstract
-- missing BIT, not claims that a hearing produced either outcome.
theorem erased (b : Bool) : ∃ x y, Signed.bit x b ≠ Signed.bit y b := by
  refine ⟨b,!b,?_⟩
  cases b <;> decide

-- A trusted recomputation can certify value agreement but, under this
-- observation model, cannot certify that the sender actually executed.
def payload (old fresh executed : Bool) := if executed then fresh else old

theorem provenance (old fresh : Bool) (same : old = fresh) :
    ¬ ∃ ask, Recheck.Exact (fun _ : Bool => True) (payload old fresh)
      id (fun _ => fresh) ask := by
  apply Recheck.impossible _ _ _ _ false true trivial trivial _ rfl (by decide)
  exact same

theorem stale_detect (old fresh : Bool) :
    payload old fresh false ≠ fresh ↔ old ≠ fresh := Iff.rfl

-- A changed operand may be hidden behind a separate sufficient reason.
theorem alternative (a b r : Bool) :
    ((a || r) ≠ (b || r)) ↔ r = false ∧ a ≠ b := by
  cases a <;> cases b <;> cases r <;> decide

-- A changed conclusion on one index does not invalidate every other index.
theorem partialEffect (p q : Bool → Bool) (x : p true ≠ q true) (y : p false = q false) :
    p ≠ q ∧ (∀ i, p i ≠ q i ↔ i = true) := by
  refine ⟨fun h => x (congrFun h _),?_⟩
  intro i
  cases i
  · simp [y]
  · simp [x]

-- A coarse judgment can remain true even when the amount changes.
theorem amount (a b : Nat) (ha : 0 < a) (hb : 0 < b) (d : a ≠ b) :
    decide (0 < a) = decide (0 < b) ∧ (true,a) ≠ (true,b) := by
  exact ⟨(decide_eq_true ha).trans (decide_eq_true hb).symm,fun h => d (congrArg Prod.snd h)⟩

-- The case names are mnemonic only. Input facts are external readings.
theorem labourThree :
    compare true .allowed .allowed = some false ∧
    compare true .denied .allowed = some true ∧
    compare true .noHearing .denied = none ∧
    compare false .denied .allowed = none :=
  ⟨(compared_iff _ _ _ _).mpr ⟨rfl,true,true,rfl,rfl,rfl⟩,
   (compared_iff _ _ _ _).mpr ⟨rfl,false,true,rfl,rfl,rfl⟩,procedural _,otherQuestion _ _⟩

theorem nonInjective (X Y : Type) (q : X → Y) (t : X → Bool) (a b : X)
    (same : q a = q b) (diff : t a ≠ t b) : ¬ ∃ f : Y → Bool, ∀ x, f (q x) = t x := by
  rintro ⟨f,h⟩
  exact diff ((h a).symm.trans ((congrArg f same).trans (h b)))

theorem twoApproved (t : Bool → Bool) (d : t true ≠ t false) :
    ¬ ∃ f : Bool → Bool, ∀ p, f true = t p :=
  nonInjective _ _ (fun _ => true) t true false rfl d

-- A changed, *available* ground need not be outcome-determining.
theorem correctedGround :
    (true || true) = (false || true) ∧
      ((true,true) : Bool × Bool) ≠ (false,true) :=
  ⟨rfl,fun k => Bool.noConfusion (congrArg Prod.fst k)⟩

theorem twoAmounts :
    decide (0 < (140000 : Nat)) = decide (0 < (1000000 : Nat)) ∧
    (true, (140000 : Nat)) ≠ (true, (1000000 : Nat)) :=
  amount _ _ (by decide) (by decide) (by decide)

end Hearing
