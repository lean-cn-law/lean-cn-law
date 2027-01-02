import Revocation

/- Mathematical counterpart of the final inclusion test in the workbench
   experiment. Earlier authentication and scope checks are separate inputs. -/
namespace Region
open Safe46
variable {W I V : Type}

abbrev Holds (m i : Nat) := m.testBit i = true
def takeOld (ok : Bool) (m g : Nat) := ok && (m != 0) && ((m &&& g) == m)

theorem nonzero (m : Nat) : m ≠ 0 ↔ ∃ i, Holds m i := by
  constructor
  · intro neq
    apply Classical.byContradiction
    intro k
    apply neq
    apply Nat.eq_of_testBit_eq
    intro i
    have h : m.testBit i ≠ true := fun e => k ⟨i,e⟩
    simpa using h
  · rintro ⟨i,h⟩ rfl
    simp [Holds] at h

theorem included (m g : Nat) : m &&& g = m ↔ ∀ i, Holds m i → Holds g i := by
  constructor
  · intro e i
    have t := congrArg (fun z : Nat => z.testBit i) e
    simpa only [Nat.testBit_and,Bool.and_eq_left_iff_imp,Holds] using t
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,Bool.and_eq_left_iff_imp]
    exact h i

theorem decode (ok : Bool) (m g : Nat) :
    takeOld ok m g = true ↔ ok = true ∧ (∃ i, Holds m i) ∧ ∀ i, Holds m i → Holds g i := by
  simp only [takeOld,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,nonzero,included,and_assoc]

theorem singleton (j g : Nat) :
    takeOld true (2^j) g = true ↔ Holds g j := by
  rw [decode]
  simp only [Holds,Nat.testBit_two_pow,decide_eq_true_eq]
  exact ⟨fun h => h.2.2 _ rfl,fun x => ⟨trivial,⟨j,rfl⟩,fun i e => e ▸ x⟩⟩

theorem singletons (g h : Nat) :
    (∀ m, takeOld true m g = true → takeOld true m h = true) ↔
    (∀ j, takeOld true (2^j) g = true → takeOld true (2^j) h = true) := by
  constructor
  · exact fun a j => a _
  · intro test m keep
    obtain ⟨v,l,d⟩ := (decode _ _ _).mp keep
    exact (decode _ _ _).mpr ⟨v,l,fun j x =>
      (singleton _ _).mp (test j ((singleton _ _).mpr (d j x)))⟩

structure Coverage (D : W → Prop) (key : W → Nat) (m : Nat) : Prop where
  contain : ∀ w, D w → Holds m (key w)
  witness : ∀ j, Holds m j → ∃ w, D w ∧ key w = j

-- A bucket may represent many completions. A single favourable row is not enough.
variable (t : Ticket W I V) (D : W → Prop) (key : W → Nat) (m : Nat)
def Registered (i : I) (g : Nat) :=
  ∀ w, D w → (Holds g (key w) ↔ t.old i = t.fresh w i)

theorem conservative (i : I) (g : Nat) (ok : Bool)
    (live : Live D) (cover : ∀ w, D w → Holds m (key w))
    (safe : ∀ w, D w → Holds g (key w) → t.old i = t.fresh w i)
    (lic : ok = true → t.valid i) (h : takeOld ok m g = true) :
    Clear t D i := by
  have b := (decode _ _ _).mp h
  exact ⟨live,lic b.1,fun w d => safe w d (b.2.2 _ (cover w d))⟩

theorem exactBit (cov : Coverage D key m) (i : I) (g : Nat) (ok : Bool)
    (reg : Registered t D key i g) (lic : ok = true ↔ t.valid i) :
    takeOld ok m g = true ↔ Clear t D i := by
  constructor
  · intro h
    obtain ⟨j,l⟩ := ((decode _ _ _).mp h).2.1
    obtain ⟨w,d,_⟩ := cov.witness j l
    exact conservative t D key m i g ok ⟨w,d⟩ cov.contain (fun w e => (reg w e).mp) lic.mp h
  · rintro ⟨⟨w,h⟩,p,e⟩
    apply (decode _ _ _).mpr
    refine ⟨lic.mpr p,⟨_,cov.contain w h⟩,?_⟩
    intro j l
    obtain ⟨v,a,rfl⟩ := cov.witness j l
    exact (reg v a).mpr (e v a)

theorem policy (cov : Coverage D key m) (g : I → Nat) (ok : I → Bool)
    (reg : ∀ i, Registered t D key i (g i)) (lic : ∀ i, ok i = true ↔ t.valid i) :
    let q := fun i => ¬ takeOld (ok i) m (g i) = true
    Correct t D q ∧ ∀ p, Correct t D p → ∀ i, q i → p i := by
  intro q
  have e : q = Need t D := by
    funext i
    exact propext (not_congr (exactBit t D key m cov i _ _ (reg i) (lic i)))
  rw [e]
  exact Safe46.least t D

theorem key_obligation (i : I) (g : Nat) (reg : Registered t D key i g) :
    ∀ x y, D x → D y → key x = key y →
      (t.fresh x i = t.old i ↔ t.fresh y i = t.old i) :=
  (Preimage.at_iff D key (fun w => t.fresh w i) (t.old i)).mp
    ⟨Holds g,fun w h => (reg w h).trans eq_comm⟩

-- Table order shared with engineering. Type-based guards bind the return value.
open Precheck
def bit (b : Bool) : Nat := if b then 1 else 0
def ageSlot (external gate : Bool) := 2*bit external + bit gate
def ageRegion (old : Bool) : Nat := if old then 8 else 7
theorem age (old ext gate : Bool) :
    Holds (ageRegion old) (ageSlot ext gate) ↔ old = (ext && gate) := by
  cases old <;> cases ext <;> cases gate <;> decide

def foodSlot (n p k x : Bool) := 8*bit n + 4*bit p + 2*bit k + bit x
def scalarRegion (old : Bool) : Nat := if old then 21504 else 44031
def jointRegion (old : Bool × Bool) : Nat :=
  match old with
  | (false,false) => 44031
  | (false,true) => 1024
  | (true,false) => 20480
  | (true,true) => 0
theorem scalar (old n p k x : Bool) :
    Holds (scalarRegion old) (foodSlot n p k x) ↔ old = fires n p k x := by
  cases old <;> cases n <;> cases p <;> cases k <;> cases x <;> decide
theorem joint (old : Bool × Bool) (n p k x : Bool) :
    Holds (jointRegion old) (foodSlot n p k x) ↔ old = branches n p k x := by
  rcases old with ⟨a,b⟩
  cases a <;> cases b <;> cases n <;> cases p <;> cases k <;> cases x <;> decide

-- This is a whole target proof on any covered set of F2 states, not just
-- singleton observations. No result licensing follows from a zero mask.
structure FoodState where
  n : Bool
  p : Bool
  k : Bool
  x : Bool
def addr (s : FoodState) := foodSlot s.n s.p s.k s.x
def ticket (old : Bool × Bool) (perm : Prop) : Ticket FoodState Unit (Bool × Bool) :=
  ⟨fun _ => old,fun s _ => branches s.n s.p s.k s.x,fun _ => perm⟩
theorem joint_reuse (old : Bool × Bool) (ok : Bool) (perm : Prop)
    (worlds : FoodState → Prop) (bits : Nat) (cov : Coverage worlds addr bits)
    (lic : ok = true ↔ perm) :
    takeOld ok bits (jointRegion old) = true ↔ Clear (ticket old perm) worlds () :=
  exactBit _ worlds addr bits cov () _ ok (fun w _ => joint old w.n w.p w.k w.x) lic

theorem common_omission :
    takeOld true 1024 (jointRegion (false,true)) = true ∧
    takeOld true 17408 (jointRegion (false,true)) = false ∧
    branches true false true false ≠ branches true true true false ∧
    takeOld false 1024 (jointRegion (false,true)) = false ∧
    takeOld true 0 (jointRegion (false,true)) = false := by decide
end Region
