import Native

namespace Live29
open Loop
variable {N W F V : Type} [DecidableEq N]

theorem indexedLoop (all dirty : List N) (cover : ∀ i, i ∈ all)
    {r : Rules N} {t : Safe46.Ticket W N V} {D : Region W}
    {ban : W → Frontier.Mask F} {b : TargetIndex.Index N F}
    (a : TargetIndex.Conservative t D ban b)
    (s : Frontier.Mask F) (live : Safe46.Live (TargetIndex.Fibre D ban s))
    (old p : N → Bool) (rank : N → Nat) (v : ∀ i, p i = true → t.valid i)
    (leaf : ∀ i, [] ∈ r i → TargetIndex.Skip b (fun j => p j = true) s i)
    (edge : ∀ w, TargetIndex.Fibre D ban s w → ∀ i ds, ds ∈ r i → ds ≠ [] →
      (∀ j ∈ ds, same t w j) → same t w i) :
    Safe46.Correct t (TargetIndex.Fibre D ban s)
      (fun i => reopen all dirty r old rank p i = true) :=
  closeLoop all dirty cover (fromIndex a v s leaf edge) live old p rank v

-- For a fixed snapshot pair, an exact semantic gate makes the computational
-- “reopen” plan smallest within the copy-or-reopen contract.
theorem pointOpt (all dirty : List N) (cover : ∀ i, i ∈ all)
    {r : Rules N} {t : Safe46.Ticket Unit N V}
    (proof : ∀ i, grounded r i ↔ same t () i)
    (old p : N → Bool) (rank : N → Nat) (v : ∀ i, p i = true ↔ t.valid i)
    (q : Region N) :
    Safe46.Correct t (fun _ => True) q ↔
      Loop.Sub (fun i => reopen all dirty r old rank p i = true) q := by
  have inv (i : N) : reopen all dirty r old rank p i = true ↔
      Safe46.Need t (fun _ => True) i := by
    have chk : Safe46.Clear t (fun _ => True) i ↔ t.valid i ∧ same t () i :=
      ⟨fun h => ⟨h.2.1,h.2.2 () trivial⟩,
       fun h => ⟨⟨(),trivial⟩,h.1,fun w _ => by cases w; exact h.2⟩⟩
    rw [Safe46.Need,chk,← proof,← v,← fullAgreement all dirty cover r old rank i]
    unfold reopen
    cases p i <;> cases decideFlags all dirty r old rank i <;> decide
  rw [Safe46.correct_iff]
  simp only [Loop.Sub,inv]

def flat (gate : N → Bool) : Rules N := fun i => if gate i then [[]] else []

omit [DecidableEq N] in
theorem atLeaf (gate : N → Bool) (i : N) :
    grounded (flat gate) i ↔ gate i = true := by
  rw [← unroll]
  simp [step,flat]
  <;> cases h : gate i <;> simp

theorem single (left right : V) (gate : Bool) (eq : gate = true ↔ left = right)
    (old permit : Bool) (dirty : List Unit) (q : Region Unit) :
    Safe46.Correct (⟨fun _ => left,fun _ _ => right,fun _ => permit = true⟩ :
      Safe46.Ticket Unit Unit V) (fun _ => True) q ↔
    Loop.Sub (fun i => reopen [()] dirty (flat (fun _ => gate)) (fun _ => old)
      (fun _ => 0) (fun _ => permit) i = true) q :=
  pointOpt _ _ (by simp) (fun i => (atLeaf _ i).trans eq) _ _ _ (fun _ => Iff.rfl) _

end Live29

namespace Native29
open CnLaw CnLaw.Organization
open CnLaw.Findings.NationalAudit
open Live29

inductive Slot where
 | day | expense | pair
 deriving DecidableEq, Repr
def ids := [Slot.day, .expense, .pair]
theorem cover : ∀ i, i ∈ ids := by intro i; cases i <;> simp [ids]

def data (de : FactStatus × FactStatus) : Slot → FactStatus × FactStatus
 | .day => (de.1,.negated)
 | .expense => (.negated,de.2)
 | .pair => de

def pairRules (d e : FactStatus) : Rules Slot
 | .day => [[]]
 | .expense => if code e ≤ code d then [[]] else []
 | .pair => [[.day,.expense]]

def pairTicket (d : FactStatus) (n : Nat) (e : FactStatus) (p : Slot → Bool) :
    Safe46.Ticket Unit Slot (FactStatus × FactStatus) :=
  ⟨data (old30 d n e),fun _ => data (new30 d n e),fun i => p i = true⟩

theorem pairGround (d e : FactStatus) (i : Slot) :
    grounded (pairRules d e) i ↔ (i = .day ∨ code e ≤ code d) := by
  let r := pairRules d e
  have u : grounded r .day := (unroll _ _).mp ⟨[],by simp [r,pairRules],by simp⟩
  have v : grounded r .expense ↔ code e ≤ code d := by
    rw [← unroll]
    by_cases h : code e ≤ code d <;> simp [r,step,pairRules,h]
  cases i with
  | day => exact iff_of_true u (Or.inl rfl)
  | expense => simpa using v
  | pair =>
    change grounded r Slot.pair ↔ _
    rw [← unroll]
    simpa [step,show r .pair = [[.day,.expense]] from rfl,u] using v

theorem exactCells (d : FactStatus) (n : Nat) (e : FactStatus) (p : Slot → Bool) (i : Slot) :
    grounded (pairRules d e) i ↔ same (pairTicket d n e p) () i := by
  rw [pairGround]
  cases i with
  | day => simp [same,pairTicket,data,dayGate]
  | expense => simpa [same,pairTicket,data] using expenseGate d n e
  | pair => simpa only [same,pairTicket,data,reduceCtorEq,false_or] using jointGate d n e

theorem pairOptimum (d : FactStatus) (n : Nat) (e : FactStatus)
    (old p : Slot → Bool) (dirty : List Slot) (rank : Slot → Nat) (q : Slot → Prop) :
    Safe46.Correct (pairTicket d n e p) (fun _ => True) q ↔
      Loop.Sub (fun i => reopen ids dirty (pairRules d e) old rank p i = true) q :=
  pointOpt ids dirty cover (exactCells d n e p) old p rank (fun _ => Iff.rfl) q

-- Here the integration may supply any old flag vector and any guessed dirty set.
theorem pairOutput (d : FactStatus) (n : Nat) (e : FactStatus)
    (old p : Slot → Bool) (dirty : List Slot) (rank : Slot → Nat) :
    Safe46.Correct (pairTicket d n e p) (fun _ => True)
      (fun i => reopen ids dirty (pairRules d e) old rank p i = true) :=
  (pairOptimum d n e old p dirty rank _).mpr (fun _ x => x)

def ticket (a b : Prop) (p : Bool) : Safe46.Ticket Unit Unit Prop :=
  ⟨fun _ => a,fun _ _ => b,fun _ => p = true⟩

theorem labourOptimum (h m : Nat) (old p : Bool) (dirty : List Unit) (q : Unit → Prop) :
    Safe46.Correct (ticket (Social.inArt82DoubleWageWindow h m)
      (SocialTight.inArt82DoubleWageWindow h m) p) (fun _ => True) q ↔
      Loop.Sub (fun i => reopen [()] dirty (flat (fun _ => decide (m ≠ h+1))) (fun _ => old)
        (fun _ => 0) (fun _ => p) i = true) q := by
  apply single
  rw [decide_eq_true_eq, windowGate]
  exact ⟨propext,fun eq => eq ▸ Iff.rfl⟩

open CnLaw.Semantics.CriminalApplicability ImpactAge
theorem ageOptimum (y : Nat) (f : AgeFacts) (g h old p : Bool) (dirty : List Unit)
    (q : Unit → Prop) :
    Safe46.Correct (⟨fun _ => via19 g (before y f),fun _ _ => direct19 y f h,
      fun _ => p = true⟩ : Safe46.Ticket Unit Unit Bool) (fun _ => True) q ↔
      Loop.Sub (fun i => reopen [()] dirty
        (flat (fun _ => Precheck.ageSame (before y f) (Precheck.window y f) g h))
          (fun _ => old) (fun _ => 0) (fun _ => p) i = true) q :=
  single _ _ _ (Precheck.age_gate _ _ _ _) _ _ _ _

theorem foodOptimum (n a b k x old p : Bool) (dirty : List Unit) (q : Unit → Prop) :
    Safe46.Correct (⟨fun _ => Precheck.branches n a k x,fun _ _ => Precheck.branches n b k x,
      fun _ => p = true⟩ : Safe46.Ticket Unit Unit (Bool × Bool)) (fun _ => True) q ↔
      Loop.Sub (fun i => reopen [()] dirty
        (flat (fun _ => Precheck.foodSame true n a b k x))
          (fun _ => old) (fun _ => 0) (fun _ => p) i = true) q :=
  single _ _ _ (Precheck.role_joint _ _ _ _ _) _ _ _ _

end Native29
