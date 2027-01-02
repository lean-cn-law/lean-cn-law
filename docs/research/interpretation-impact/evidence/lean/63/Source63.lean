import Margins63
import Kernel61

/-! Addressed evidence from a finite source. Lexical coverage and authority
of the cards are separate from existence of a finite expansion.
A missing site is failure to compile. It never sets an atom to false. -/
namespace Source63
open Margins63
variable {D N K : Type}

structure Mark (D : Type) where
  doc : D
  atPos : Nat
  phrase : List Char

abbrev Corpus (D : Type) := D → List Char
def Fits (src : Corpus D) (m : Mark D) :=
  m.phrase ≠ [] ∧ ∃ before after : List Char,
    before.length = m.atPos ∧ src m.doc = before ++ m.phrase ++ after
def checkAt (src : Corpus D) (m : Mark D) : Bool :=
  decide (m.phrase ≠ []) &&
    (src m.doc |>.drop m.atPos |>.take m.phrase.length) == m.phrase

theorem at_iff {src : Corpus D} {m : Mark D} :
    checkAt src m = true ↔ Fits src m := by
  simp only [checkAt,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨ne,h⟩
    have le : m.atPos ≤ (src m.doc).length := by
      apply Nat.le_of_not_gt
      intro e
      rw [List.drop_eq_nil_of_le (Nat.le_of_lt e),List.take_nil] at h
      exact ne h.symm
    refine ⟨ne,(src m.doc).take m.atPos,
      ((src m.doc).drop m.atPos).drop m.phrase.length,by simp [le],?_⟩
    rw [List.append_assoc,← show
      ((src m.doc).drop m.atPos) = m.phrase ++
      ((src m.doc).drop m.atPos).drop m.phrase.length from by
        simpa only [h] using
          (List.take_append_drop m.phrase.length ((src m.doc).drop m.atPos)).symm]
    exact (List.take_append_drop _ _).symm
  · rintro ⟨ne,a,b,e,h⟩
    exact ⟨ne,by rw [h,← e,List.append_assoc]; simp⟩

inductive Form (K : Type) where
  | atom (k : K)
  | both (a b : Form K)
  | either (a b : Form K)
  | deny (a : Form K)
  deriving DecidableEq

inductive Code (D N K : Type) where
  | atom (k : K)
  | both (a b : Code D N K)
  | either (a b : Code D N K)
  | deny (a : Code D N K)
  | check (m : Mark D) (a : Code D N K)
  | ref (n : N)

abbrev Cards (D N K : Type) := N → Option (Code D N K)
variable (src : Corpus D) (book : Cards D N K)

inductive Reads : Code D N K → Form K → Prop where
  | atom (k) : Reads (.atom k) (.atom k)
  | both {x y a b} : Reads x a → Reads y b → Reads (.both x y) (.both a b)
  | either {x y a b} : Reads x a → Reads y b → Reads (.either x y) (.either a b)
  | deny {x a} : Reads x a → Reads (.deny x) (.deny a)
  | check {m x a} : Fits src m → Reads x a → Reads (.check m x) a
  | ref {n x a} : book n = some x → Reads x a → Reads (.ref n) a

def resolve : Nat → Code D N K → Option (Form K)
  | 0, _ => none
  | _+1,.atom k => some (.atom k)
  | n+1,.both x y => do
    let a ← resolve n x
    let b ← resolve n y
    pure (.both a b)
  | n+1,.either x y => do
    let a ← resolve n x
    let b ← resolve n y
    pure (.either a b)
  | n+1,.deny x => (resolve n x).map Form.deny
  | n+1,.check m x => if checkAt src m then resolve n x else none
  | n+1,.ref j => (book j).bind (resolve n)

variable {src book} {c : Code D N K} {f : Form K}

theorem sound {fuel : Nat} (h : resolve src book fuel c = some f) : Reads src book c f := by
  induction fuel generalizing c f with
  | zero => simp [resolve] at h
  | succ n ih =>
    cases c with
    | atom k =>
      simp [resolve] at h
      subst f
      exact .atom k
    | both x y =>
      cases hx : resolve src book n x <;> cases hy : resolve src book n y <;>
        simp [resolve,hx,hy] at h
      subst f
      exact .both (ih hx) (ih hy)
    | either x y =>
      cases hx : resolve src book n x <;> cases hy : resolve src book n y <;>
        simp [resolve,hx,hy] at h
      subst f
      exact .either (ih hx) (ih hy)
    | deny x =>
      cases hx : resolve src book n x <;> simp [resolve,hx] at h
      subst f
      exact .deny (ih hx)
    | check m x =>
      cases hm : checkAt src m <;> simp [resolve,hm] at h
      exact .check (at_iff.mp hm) (ih h)
    | ref i =>
      cases hi : book i <;> simp [resolve,hi] at h
      exact .ref hi (ih h)

theorem eventual (h : Reads src book c f) :
    ∃ n, ∀ k ≥ n, resolve src book k c = some f := by
  induction h with
  | atom k =>
    refine ⟨1,?_⟩
    rintro (_|m) e
    · omega
    · rfl
  | both _ _ a b =>
    obtain ⟨i,u⟩ := a
    obtain ⟨j,v⟩ := b
    refine ⟨max i j + 1,?_⟩
    rintro (_|m) e
    · omega
    · simp [resolve,u m (by omega),v m (by omega)]
  | either _ _ a b =>
    obtain ⟨i,u⟩ := a
    obtain ⟨j,v⟩ := b
    refine ⟨max i j + 1,?_⟩
    rintro (_|m) e
    · omega
    · simp [resolve,u m (by omega),v m (by omega)]
  | deny _ a =>
    obtain ⟨i,u⟩ := a
    refine ⟨i+1,?_⟩
    rintro (_|m) e
    · omega
    · simp [resolve,u m (by omega)]
  | check hm _ a =>
    obtain ⟨i,u⟩ := a
    refine ⟨i+1,?_⟩
    rintro (_|m) e
    · omega
    · simp [resolve,at_iff.mpr hm,u m (by omega)]
  | ref hj _ a =>
    obtain ⟨i,u⟩ := a
    refine ⟨i+1,?_⟩
    rintro (_|m) e
    · omega
    · simp [resolve,hj,u m (by omega)]

theorem extraction : Reads src book c f ↔ ∃ n, resolve src book n c = some f := by
  constructor
  · intro h
    obtain ⟨i,u⟩ := eventual h
    exact ⟨i,u i (Nat.le_refl i)⟩
  · rintro ⟨_,h⟩
    exact sound h

theorem unique {g} (h : Reads src book c f) (s : Reads src book c g) : f = g := by
  obtain ⟨i,u⟩ := eventual h
  obtain ⟨j,v⟩ := eventual s
  exact Option.some.inj ((u (i+j) (by omega)).symm.trans (v (i+j) (by omega)))

/-- No finite expansion follows from a self-reference alone. -/
theorem self {k : N} (h : book k = some (.ref k)) : ¬ Reads src book (.ref k) f := by
  have never (n : Nat) : resolve src book n (.ref k) = none := by
    induction n with
    | zero => rfl
    | succ n ih => simp [resolve,h,ih]
  intro a
  obtain ⟨n,e⟩ := extraction.mp a
  rw [never] at e
  contradiction
end Source63
