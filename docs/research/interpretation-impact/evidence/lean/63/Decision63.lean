import Cuts63
/-!
The deletion criterion of Cuts63 is not a general decision algorithm.
We need no axiom about computability. For any table of bounded tests, no
row of the same table can positively recognise the good indices. A complete
enumeration of recognition programs yields the usual conditional reading.
-/
namespace Decision63
open Cuts63
abbrev Stage := Nat → Nat → Nat → Bool
def allReadings (_ : Bool) : Prop := True
def probe (m : Stage) (e : Nat) : Nat → Bool → Bool
  | 0, _ => false
  | n+1, r => r && m e e n
def Good (m : Stage) (e : Nat) := detects allReadings (probe m e) (· = 0)
def accepts (m : Stage) (program input : Nat) := ∃ n, m program input n = true

theorem certificate (m : Stage) (e n : Nat) (h : m e e n = true) :
    ∃ a : Pool63.Pool allReadings, pass a (probe m e) 0 ∧ ¬pass a (probe m e) (n+1) := by
  let a : Pool63.Pool allReadings := ⟨fun r => r = false,⟨false,rfl⟩,fun _ _ => trivial⟩
  refine ⟨a,?_,?_⟩
  · rintro y ⟨r,_,rfl⟩
    exact ⟨false,rfl,trivial,rfl⟩
  · intro p
    obtain ⟨r,b,_,v⟩ := p true ⟨true,trivial,by simp [probe,h]⟩
    change r = false at b
    subst r
    simp [probe] at v

theorem reduction (m : Stage) (e : Nat) :
    Good m e ↔ ¬accepts m e e := by
  constructor
  · rintro d ⟨n,h⟩
    obtain ⟨s,a,b⟩ := certificate m e n h
    exact b (d s (fun t ht => ht.symm ▸ a) (n+1))
  · intro no s _ x
    have nf (n) : m e e n = false :=
      Bool.eq_false_iff.mpr (fun h => no ⟨n,h⟩)
    obtain ⟨r,hr⟩ := s.property.1
    rintro y ⟨w,_,rfl⟩
    refine ⟨r,hr,trivial,?_⟩
    cases x <;> simp [probe,nf]

theorem no_recognizer (m : Stage) :
    ¬ ∃ p, ∀ e, accepts m p e ↔ Good m e := by
  rintro ⟨p,h⟩
  have r := (h p).trans (reduction m p)
  exact (fun a => (r.mp a) a) (r.mpr (fun a => (r.mp a) a))

/-- The extra premise needed for the algorithmic reading is explicit:
the allowed classifiers can be indexed in this table. -/
theorem no_decider (m : Stage) (permitted : (Nat → Bool) → Prop)
    (enumerated : ∀ d, permitted d → ∃ p, ∀ e, accepts m p e ↔ d e = true) :
    ¬ ∃ d, permitted d ∧ ∀ e, d e = true ↔ Good m e := by
  rintro ⟨d,a,h⟩
  obtain ⟨p,b⟩ := enumerated d a
  exact no_recognizer m ⟨p,fun e => (b e).trans (h e)⟩

def clear (m : Stage) (e b : Nat) : Bool :=
  (List.range b).all fun i => !(m e e i)
def bound (m : Stage) (e b : Nat) : Prop :=
  accepts m e e → ∃ i, i < b ∧ m e e i = true

theorem evidence (m : Stage) (e b : Nat) :
    clear m e b = true ↔ ¬ ∃ i, i < b ∧ m e e i = true := by
  simp [clear,List.all_eq_true]

theorem prefixes (m : Stage) (e : Nat) :
    Good m e ↔ ∀ b, clear m e b = true := by
  rw [reduction]
  constructor
  · intro h b
    exact (evidence m e b).mpr (fun ⟨i,_,v⟩ => h ⟨i,v⟩)
  · rintro h ⟨i,v⟩
    exact (evidence m e (i+1)).mp (h _) ⟨i,Nat.lt_succ_self i,v⟩

/-- An explicit finite decision procedure is exact iff any eventual
counterexample already appears below the chosen bound. -/
theorem cutoff (m : Stage) (e b : Nat) :
    (clear m e b = true ↔ Good m e) ↔ bound m e b := by
  rw [evidence,reduction]
  constructor
  · intro h a
    exact Classical.byContradiction fun n => h.mp n a
  · intro h
    exact ⟨fun n a => n (h a),fun n ⟨i,_,v⟩ => n ⟨i,v⟩⟩

/-- Pointwise finite bounds exist classically, even with no uniform
algorithm for choosing checked bounds. -/
theorem some_bound (m : Stage) (e : Nat) : ∃ b, bound m e b := by
  by_cases a : accepts m e e
  · obtain ⟨i,v⟩ := a
    exact ⟨i+1,fun _ => ⟨i,Nat.lt_succ_self i,v⟩⟩
  · exact ⟨0,fun h => False.elim (a h)⟩

theorem no_bound_finder (m : Stage) (permitted : (Nat → Nat) → Prop)
    (enumerated : ∀ b, permitted b → ∃ p, ∀ e, accepts m p e ↔ clear m e (b e) = true) :
    ¬ ∃ b, permitted b ∧ ∀ e, bound m e (b e) := by
  rintro ⟨b,a,v⟩
  obtain ⟨p,h⟩ := enumerated b a
  exact no_recognizer m ⟨p,fun e => (h e).trans ((cutoff m e _).mpr (v e))⟩

def late (b : Nat) : Stage := fun _ _ i => decide (i = b)
theorem hidden_at_cut (b e : Nat) :
    clear (late b) e b = true ∧ ¬ Good (late b) e := by
  constructor
  · apply (evidence ..).mpr
    rintro ⟨i,h,v⟩
    exact Nat.ne_of_lt h (of_decide_eq_true v)
  · exact fun g => (reduction _ _).mp g ⟨b,by simp [late]⟩
end Decision63
