namespace Change16
open Observation
variable {X I V Y : Type}
def same (r : X → I → V) (x y : X) (s : I → Prop) := ∀ i, s i → r x i = r y i
-- Keep the old fields only where their new values have been established.
theorem repair (p : X → Prop) (read : X → I → V) (now : X → Y) (x : X)
    (keep extra : I → Prop) :
    Cert p read now x (fun i => keep i ∨ extra i) ↔
    Hits (fun y => p y ∧ same read x y keep) read now x extra := by
  rw [← certIff]
  constructor
  · intro c y h e
    exact c y h.1 (fun i v => v.elim (h.2 i) (e i))
  · intro c y h e
    exact c y ⟨h,fun i v => e i (.inl v)⟩ (fun i v => e i (.inr v))

-- New worlds AND rule changes inside old worlds. This tests the old answer itself.
theorem reuse (old new : X → Prop) (read : X → I → V)
    (a b : X → Y) (x : X) (s : I → Prop) (prev : Cert old read a x s) :
    (∀ y, new y → same read x y s → a x = b y) ↔
    (∀ y, new y → old y → same read x y s → a y = b y) ∧
    (∀ y, new y → ¬old y → same read x y s → a x = b y) := by
  constructor
  · intro h
    exact ⟨fun y n o t => (prev y o t).symm.trans (h y n t),fun y n _ t => h y n t⟩
  · rintro ⟨e,u⟩ y n t
    by_cases o : old y
    · exact (prev y o t).trans (e y n o t)
    · exact u y n o t

def Supported (p : X → Prop) (read : X → I → V) (x : X) (s : I → Prop) :=
  ∃ y, p y ∧ same read x y s

-- Projection onto a conclusion cannot carry a reason across all future updates.
def process : PriorMachine.Machine (Bool × Bool) Bool Bool Unit :=
  ⟨fun x => x.1,fun x challenge => .ok (if challenge then (!x.2,x.2) else x)⟩
theorem hiddenReason :
    process.read (true,true) = process.read (true,false) ∧
    ¬∃ m, PriorMachine.Exact process m Prod.fst := by
  refine ⟨rfl,?_⟩
  rintro ⟨m,e⟩
  have v := congrFun (PriorMachine.no_merge e (x:=(true,true)) (y:=(true,false)) rfl) [true]
  have z : (Except.ok false : Except Unit Bool) = Except.ok true := v
  cases z

-- An exact per-input answer union can hide a lost joint reading.
def original (i x : Bool) := if i then x else !x
def diagonal (_x : Bool) := true
theorem pairwiseNotEnough :
    (∀ i j : Bool, i ≠ j → ∃ x, original i x ≠ original j x) ∧
    (∀ x, ∃ i, original i x = diagonal x) ∧
    ¬(∃ i, ∀ x, original i x = diagonal x) := by
  constructor
  · intro i j h
    exact ⟨true,by cases i <;> cases j <;> simp_all [original]⟩
  constructor
  · intro x; exact ⟨x,by cases x <;> rfl⟩
  · rintro ⟨i,h⟩
    have e := h (!i)
    cases i <;> simp [original,diagonal] at e

-- Only a cessation event is being projected. None means no known event.
def listedAt (stop : Option Nat) (day : Nat) : Bool :=
  match stop with
  | none => true
  | some d => decide (day < d)
theorem crosses (d t u : Nat) (h : t ≤ u) :
    listedAt (some d) t ≠ listedAt (some d) u ↔ t < d ∧ d ≤ u := by
  simp only [listedAt]; by_cases a : t < d <;> by_cases b : u < d <;> simp [a,b] <;> omega
def row (stop : Option Nat) (atDay : Nat) (judgment : Bool) :=
  (listedAt stop atDay, judgment)
theorem separable (s : Option Nat) (t u : Nat) (j : Bool) :
    (row s t j).2 = (row s u j).2 ∧
    (row s t j = row s u j ↔ listedAt s t = listedAt s u) := by simp [row]

-- A missing factual finding is not an implicit authorization to choose either outcome.
inductive Basis where | unknownProof | lawfulChoice deriving DecidableEq
def surface (_ : Basis) (_ : Bool) := True
def update : Basis → Bool → Bool → Prop
  | .unknownProof,e,y => e = y
  | .lawfulChoice,_,_ => True
theorem unresolvedOrPermitted :
    surface .unknownProof = surface .lawfulChoice ∧
    ¬ update .unknownProof true false ∧ update .lawfulChoice true false := by
  exact ⟨rfl,(by intro e; cases e),trivial⟩
end Change16

#print axioms Change16.repair
#print axioms Change16.reuse
#print axioms Change16.hiddenReason
#print axioms Change16.pairwiseNotEnough
#print axioms Change16.crosses
#print axioms Change16.separable
#print axioms Change16.unresolvedOrPermitted
