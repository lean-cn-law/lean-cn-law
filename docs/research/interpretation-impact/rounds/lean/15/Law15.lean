namespace Scope15
open Observation Minimum
variable {I X V Y : Type}
def Least (read : X → I → V) (out : X → Y) (x : X) (s : Scope I) :=
  Cert (fun _ => True) read out x s ∧
  ∀ t, Cert (fun _ => True) read out x t → ∀ i, s i → t i
theorem leastOptimal (read : X → I → V) (out : X → Y) (x : X) (s : Scope I)
    (h : Least read out x s) (cost : Scope I → Nat)
    (mono : ∀ a b, (∀ i, a i → b i) → cost a ≤ cost b) :
    Opt (fun _ => True) read out x (fun _ => True) cost s :=
  ⟨trivial,⟨trivial,h.1⟩,fun t _ ht => mono _ _ (h.2 t ht.2)⟩
theorem need (read : X → I → V) (out : X → Y) (x : X) (s : Scope I)
    (h : Cert (fun _ => True) read out x s) (i : I) (y : X)
    (diff : out x ≠ out y) (same : ∀ j, j ≠ i → read x j = read y j) : s i := by
  obtain ⟨j,p,n⟩ := (certIff _ _ _ _ _).mp h y trivial diff
  by_cases k : j = i
  · exact k ▸ p
  · exact False.elim (n (same j k))

namespace B
open CnLaw.Semantics.BridePriceRules
inductive F where
  | registered | lives | divorced | hardship | short | high
  deriving DecidableEq
abbrev Facts := F → Bool
def eval (x : Facts) : ReturnDisposition :=
  decideReturn ⟨.customBridePrice,x .registered,x .lives,x .divorced,x .hardship,x .short,x .high⟩
def pair : Scope F := fun i => i = .registered ∨ i = .lives
def ex : Facts := fun i => decide (i = .lives ∨ i = .divorced)
theorem pairEnough (x : Facts) (a : x .registered = false) :
    Cert (fun _ => True) (fun v => v) eval x pair := by
  intro y _ h
  have r := h .registered (.inl rfl)
  have l := h .lives (.inr rfl)
  simp [eval,decideReturn,a,←r,←l]
theorem pairLeast : Least (fun v => v) eval ex pair := by
  refine ⟨pairEnough ex rfl,?_⟩
  intro t ct i p
  rcases p with rfl|rfl
  · exact need _ _ _ _ ct .registered (fun j => if j = .registered then true else ex j)
      (by decide) (by intro j e; simp [e])
  · exact need _ _ _ _ ct .lives (fun j => if j = .lives then false else ex j)
      (by decide) (by intro j e; simp [e])
theorem twoOutputs : eval ex = .discretionaryWhetherAndProportion ∧
    eval (fun _ => false) = .returnSupported := by decide
end B

namespace N
open CnLaw.Semantics.LaborNoncompete
inductive F where
  | knewTrade | sawTrade | knewIP | sawIP | request | requestPart | excess
  deriving DecidableEq
abbrev Facts := F → Bool
def eval (months : Nat) (x : Facts) : Support :=
  support ⟨months,⟨x .knewTrade,x .sawTrade⟩,⟨x .knewIP,x .sawIP⟩⟩
    ⟨x .request,x .requestPart⟩ (x .excess)
def yes (m : Nat) (x : Facts) := eval m x = Support.nonEffect
abbrev inputs : Scope F := fun i => i ≠ .requestPart ∧ i ≠ .excess
def ex : Facts := fun i => decide (i = .request)
theorem five (m : Nat) (x : Facts) :
    yes m x ↔ x .knewTrade = false ∧ x .sawTrade = false ∧ x .knewIP = false ∧
      x .sawIP = false ∧ x .request = true := by
  simp [yes,eval,support,Clause.exposed,Exposure.any] <;> grind
theorem fiveLeast (m : Nat) (x : Facts) (ok : yes m x) :
    Least (fun v => v) (yes m) x inputs := by
  constructor
  · intro y _ h
    apply propext
    change ∀ i, inputs i → x i = y i at h
    rw [five,five,h .knewTrade (by decide),h .sawTrade (by decide),
      h .knewIP (by decide),h .sawIP (by decide),h .request (by decide)]
  · intro t ct i hi
    let y : Facts := fun j => if j = i then !(x j) else x j
    apply need _ _ _ _ ct i y
    · intro e
      have hy : yes m y := e ▸ ok
      rw [five] at ok hy
      cases i <;> simp [inputs,y] at hi hy <;> grind
    · intro j ne
      simp [y,ne]
theorem witness (m : Nat) : yes m ex := (five _ _).mpr (by decide)
theorem askOne (m : Nat) (x : Facts) (no : x .request = false) :
    Cert (fun _ => True) (fun v => v) (yes m) x (fun i => i = .request) := by
  intro y _ e
  have p := e .request rfl
  apply propext
  simp [five,no,←p]
end N

namespace F
open CnLaw.Semantics.CriminalInchoate
inductive Field where | stage | cause | harm
  deriving DecidableEq
structure Data where
  stage : Stage
  cause : Cause
  harm : Option Bool
abbrev Value := Sum Stage (Sum Cause (Option Bool))
def read (x : Data) : Field → Value
  | .stage => .inl x.stage
  | .cause => .inr (.inl x.cause)
  | .harm => .inr (.inr x.harm)
def form (x : Data) := classify x.stage x.cause
def penalty (x : Data) := rule x.stage x.cause x.harm
def ex (s : Stage) (h : Option Bool) : Data := ⟨s,.voluntaryAbandonment,h⟩
theorem formOne (s : Stage) (h : Option Bool) :
    Least read form (ex s h) (fun i => i = .cause) := by
  constructor
  · intro y _ e
    have hc := e .cause rfl
    simp [read,ex] at hc
    simp [form,ex,←hc,classify]
  · intro t ct i hi
    subst i
    exact need _ _ _ _ ct .cause ⟨s,.unresolved,h⟩ (by simp [form,classify,ex])
      (by intro j ne; cases j <;> simp_all [read,ex])
theorem ruleTwo (s : Stage) :
    Least read penalty (ex s (some false)) (fun i => i = .cause ∨ i = .harm) := by
  constructor
  · intro y _ e
    have hc := e .cause (.inl rfl)
    have hh := e .harm (.inr rfl)
    simp [read,ex] at hc hh
    simp [penalty,ex,←hc,←hh,rule,classify]
  · intro t ct i hi
    rcases hi with rfl|rfl
    · exact need _ _ _ _ ct .cause ⟨s,.unresolved,some false⟩ (by simp [penalty,rule,classify,ex])
        (by intro j ne; cases j <;> simp_all [read,ex])
    · exact need _ _ _ _ ct .harm (ex s (some true)) (by simp [penalty,rule,classify,ex])
        (by intro j ne; cases j <;> simp_all [read,ex])
theorem external (x : Data) (ext : x.cause = .external) :
    Cert (fun _ => True) read form x (fun i => i = .stage ∨ i = .cause) := by
  intro y _ e
  have hs := e .stage (.inl rfl)
  have hc := e .cause (.inr rfl)
  simp [read] at hs hc
  simp [form,←hs,←hc,ext]
end F
end Scope15

#print axioms Scope15.leastOptimal
#print axioms Scope15.need
#print axioms Scope15.B.pairEnough
#print axioms Scope15.B.pairLeast
#print axioms Scope15.B.twoOutputs
#print axioms Scope15.N.five
#print axioms Scope15.N.fiveLeast
#print axioms Scope15.N.witness
#print axioms Scope15.N.askOne
#print axioms Scope15.F.formOne
#print axioms Scope15.F.ruleTwo
#print axioms Scope15.F.external
