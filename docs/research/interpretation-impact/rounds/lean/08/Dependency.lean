namespace Dependency
open External
def needs (u : Chart) (i : Item) (s : Risk) := u i s = true
def available (d : Susp Risk) (s : Risk) := d s = false
theorem bridge (u : Chart) (d : Susp Risk) (i : Item) :
    External.live (snapshot u d) i ↔ Realizable.live (needs u) (available d) i := by
  constructor
  · intro h s hs
    have e := h s
    unfold needs at hs
    simpa [snapshot,hs,available] using e
  · intro h s
    cases e : u i s with
    | false => simp [snapshot,e]
    | true => simpa [snapshot,e,available] using h s e

def check (u : Chart) (d : Susp Risk) (i : Item) : Bool :=
  decide (∀ s : Risk, snapshot u d i s = false)
theorem checkExact (u : Chart) (d : Susp Risk) (i : Item) :
    check u d i = true ↔ Realizable.live (needs u) (available d) i := by
  rw [← bridge]
  simp [check,External.live]

def paused (k : Nat) : Susp Risk := fun s => k.testBit s.val
def pack (p : Item → Bool) : Nat := (p 0).toNat + 2*(p 1).toNat + 4*(p 2).toNat
def signature (u : Chart) (k : Nat) := pack (check u (paused k))
def possible (u : Chart) (n : Nat) : Prop := ∃ k : Fin 16, signature u k.val = n
instance (u : Chart) (n : Nat) : Decidable (possible u n) := by unfold possible; infer_instance

theorem overlapEqual : ∀ i j, overlap star i j = overlap triangle i j := by decide
theorem starAll : ∀ n : Fin 8, possible star n.val := by decide
theorem triangleOnly : ∀ n : Fin 8, possible triangle n.val ↔
    n.val ∈ [0,1,2,4,7] := by decide

theorem privateStar :
    ∀ yes : Item → Prop, ∃ a, ∀ i, Realizable.live (needs star) a i ↔ yes i := by
  apply (Realizable.freedom _).mpr
  change ∀ i, ∃ s, star i s = true ∧ ∀ j, j ≠ i → ¬ star j s = true
  decide

theorem linked (d : Susp Risk) (a b c : Item) (ne : a ≠ b) :
    check triangle d a = true → check triangle d b = true → check triangle d c = true := by
  have dep : ∀ i j k : Item, i ≠ j → ∀ s, triangle k s = true →
      triangle i s = true ∨ triangle j s = true := by decide
  rw [checkExact,checkExact,checkExact]
  intro ha hb s hs
  rcases dep a b c ne s hs with h|h
  · exact ha s h
  · exact hb s h

def two (u : Chart) (k : Nat) := check u (paused k) 0 && check u (paused k) 1
def three (u : Chart) (k : Nat) := two u k && check u (paused k) 2

theorem noDifference (k : Nat) : two triangle k = three triangle k := by
  unfold three
  cases h : two triangle k with
  | false => rfl
  | true =>
    have p := Bool.and_eq_true_iff.mp h
    rw [linked _ 0 1 2 (by decide) p.1 p.2]
    rfl

theorem divergence :
    signature star 8 = 3 ∧ two star 8 = true ∧ three star 8 = false ∧
    ¬possible triangle 3 ∧ two triangle 8 = true ∧ three triangle 8 = true := by decide

-- All sources are known here. A mixed assertion is positive for 'yes',
-- negative for 'no', and unconstrained elsewhere.
def matchesSpec (u : Chart) (yes no : Nat) (k : Fin 16) : Prop :=
  ∀ i : Item, (yes.testBit i.val = true → check u (paused k.val) i = true) ∧
    (no.testBit i.val = true → check u (paused k.val) i = false)
instance (u : Chart) (yes no : Nat) (k : Fin 16) : Decidable (matchesSpec u yes no k) := by
  unfold matchesSpec; infer_instance
def minSource (u : Chart) (yes : Nat) (s : Risk) : Bool :=
  decide (∃ i : Item, yes.testBit i.val = true ∧ u i s = true)
def canonical (u : Chart) (yes : Nat) : Susp Risk := fun s => !(minSource u yes s)
theorem enough (u : Chart) (yes : Nat) (i : Item) (h : yes.testBit i.val = true) :
    check u (canonical u yes) i = true := by
  rw [checkExact]
  intro s hs
  have e : minSource u yes s = true := decide_eq_true ⟨i,h,hs⟩
  simp [available,canonical,e]

theorem least (u : Chart) (yes : Nat) (d : Susp Risk)
    (ok : ∀ i : Item, yes.testBit i.val = true → check u d i = true) :
    ∀ s, available (canonical u yes) s → available d s := by
  intro s hs
  have e : minSource u yes s = true := by simpa [available,canonical] using hs
  obtain ⟨i,pos,req⟩ := of_decide_eq_true e
  exact (checkExact _ _ _).mp (ok i pos) s req

theorem partialExact (u : Chart) (yes no : Nat) :
    (∃ d : Susp Risk, ∀ i : Item, (yes.testBit i.val = true → check u d i = true) ∧
        (no.testBit i.val = true → check u d i = false)) ↔
      ∀ i : Item, no.testBit i.val = true → check u (canonical u yes) i = false := by
  constructor
  · rintro ⟨d,h⟩ i neg
    cases e : check u (canonical u yes) i with
    | false => rfl
    | true =>
      have all := least u yes d (fun j => (h j).1)
      have good := (checkExact _ d i).mpr (fun s hs => all s ((checkExact _ _ _).mp e s hs))
      exact good.symm.trans ((h i).2 neg)
  · exact fun h => ⟨canonical u yes,fun i => ⟨enough u yes i,h i⟩⟩
end Dependency

#print axioms Dependency.bridge
#print axioms Dependency.checkExact
#print axioms Dependency.overlapEqual
#print axioms Dependency.starAll
#print axioms Dependency.triangleOnly
#print axioms Dependency.privateStar
#print axioms Dependency.linked
#print axioms Dependency.noDifference
#print axioms Dependency.divergence
#print axioms Dependency.enough
#print axioms Dependency.least
#print axioms Dependency.partialExact
