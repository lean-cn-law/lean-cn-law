import Menu

/- Is testing only local mutations enough? Exactly if the legal moves
   connect every residual observation cell, for all possible targets.
   This criterion concerns the graph actually tested, never the number
   of named factors. No decidable equality or finite response alphabet
   is needed for the graph characterization. -/
namespace S4Walk
open S4Menu
variable {W Q R A : Type} (read : W → Q → R) (xs : List W)
    (s : List Q) (step : W → W → Prop)

def edge (x y : W) :=
  x ∈ xs ∧ y ∈ xs ∧ sameOn read s x y ∧ (step x y ∨ step y x)
inductive Reach (e : W → W → Prop) (x : W) : W → Prop where
  | start : Reach e x x
  | next {u v} : Reach e x u → e u v → Reach e x v
def linked := ∀ x ∈ xs, ∀ y ∈ xs, sameOn read s x y → Reach (edge read xs s step) x y
def localOK (out : W → A) := ∀ x y, edge read xs s step x y → out x = out y

theorem flip (x y : W) (h : edge read xs s step x y) : edge read xs s step y x :=
  ⟨h.2.1,h.1,fun i m => (h.2.2.1 i m).symm,Or.symm h.2.2.2⟩

theorem through (out : W → A) (h : localOK read xs s step out) (x y : W)
    (r : Reach (edge read xs s step) x y) : out x = out y := by
  induction r with
  | start => rfl
  | next _ c ih => exact ih.trans (h _ _ c)

theorem transport (conn : linked read xs s step) (out : W → A) :
    localOK read xs s step out ↔ batch read out xs s := by
  rw [all_iff]
  exact ⟨fun h x m y n same => through _ _ _ _ out h x y (conn x m y n same),
    fun h x y e => h x e.1 y e.2.1 e.2.2.1⟩

theorem exact :
    (∀ out : W → Bool, localOK read xs s step out → batch read out xs s) ↔
      linked read xs s step := by
  classical
  constructor
  · intro test x mx y my same
    let colour := fun a => decide (Reach (edge read xs s step) x a)
    have ok : localOK read xs s step colour := by
      intro a b e
      apply Bool.eq_iff_iff.mpr
      exact ⟨fun h => decide_eq_true (.next (of_decide_eq_true h) e),
        fun h => decide_eq_true (.next (of_decide_eq_true h) (flip _ _ _ _ _ _ e))⟩
    have e := test colour ok x mx rfl y my same
    exact of_decide_eq_true (show colour y = true from e.symm.trans (decide_eq_true .start))
  · exact fun h out => (transport _ _ _ _ h out).mp

-- On disconnected cells, one representative comparison per component
-- is enough if the local edges have already been checked.
theorem representatives (out : W → A) (rep : W → W)
    (reach : ∀ x ∈ xs, Reach (edge read xs s step) x (rep x))
    (ok : localOK read xs s step out) :
    batch read out xs s ↔
    ∀ x ∈ xs, ∀ y ∈ xs, sameOn read s x y → out (rep x) = out (rep y) := by
  rw [all_iff]
  have h := fun x mx => through _ _ _ _ out ok x (rep x) (reach x mx)
  constructor
  · exact fun f x m y n k => (h x m).symm.trans ((f x m y n k).trans (h y n))
  · exact fun f x m y n k => (h x m).trans ((f x m y n k).trans (h y n).symm)

-- WH control: two admissible statuses move together. Infeasible
-- single changes cannot witness the difference between the two rows.
def pair : List (Bool × Bool) := [(false,false),(true,true)]
def single (x y : Bool × Bool) := x.1 = y.1 ∨ x.2 = y.2
def file (x : Bool × Bool) (q : Bool) := if q then x.2 else x.1
def enough (x : Bool × Bool) := x.1 || x.2

theorem falsePass :
    localOK file pair [] single enough ∧ ¬batch file enough pair [] ∧
      batch file enough pair [false] ∧ batch file enough pair [true] := by
  have tied (x : Bool × Bool) (h : x ∈ pair) : x.1 = x.2 := by
    simp [pair] at h
    rcases h with rfl|rfl <;> rfl
  have once (q : Bool) : batch file enough pair [q] := by
    intro x m _ y n e
    have v := e q List.mem_cons_self
    cases q <;> simp [file,enough,tied x m,tied y n] at v ⊢ <;> exact v
  refine ⟨?_,?_,once false,once true⟩
  · rintro x y ⟨a,b,_,same⟩
    simp [single,tied x a,tied y b] at same
    simp only [enough,tied x a,tied y b]
    rcases same with eq|eq <;> simp [eq]
  · intro ok
    have h := ok (false,false) (by simp [pair]) rfl (true,true)
      (by simp [pair]) (fun _ m => (List.not_mem_nil m).elim)
    cases h

end S4Walk
