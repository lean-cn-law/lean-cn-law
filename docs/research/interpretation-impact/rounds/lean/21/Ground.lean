namespace Ground21
open Forest21 Parse20 Compile20
open CnLaw.Semantics.PropertyOvercharge
open CnLaw.Semantics.TortLiabilityBoundaries
open CnLaw.Examples.GuidingCases
open AdjustmentReading

-- Variables here carry their own typed roles. A slot in a different type cannot substitute.
inductive FeeAtom where | vote | implementation

def authority : Forest Unit FeeAtom :=
  .pick () (.leaf .vote) (.pair .alt (.leaf .vote) (.leaf .implementation))

def yes (v : Evidence) := decide (v = .yes)
def observes (p : Evidence × Evidence) : FeeAtom → Bool
  | .vote => yes p.1
  | .implementation => yes p.2
def reading (s : Unit → Bool) := if s () then strict else existingTerm

theorem feeBinding (s : Unit → Bool) (x y : Evidence) :
    trace authority s observes (x,y) =
      yes (adjustmentAuthority (reading s) {Fee.witness with
        collectiveDecision := x, existingTermImplementation := y}) := by
  unfold trace authority reading
  rw [resolve]
  cases s () <;> cases x <;> cases y <;> rfl

theorem projectedLoss :
    yes Evidence.unknown = yes Evidence.no ∧ Evidence.unknown ≠ Evidence.no := by decide

-- Textual alternatives encode both possible grouping and deliberate misattachment controls.
inductive Term where | harmed | intent | grossOwn | grossOther
def exceptOwn : Forest Unit Term :=
  .pair .exceptIf (.leaf .harmed) (.pair .alt (.leaf .intent) (.leaf .grossOwn))
def wrongReferent : Forest Unit Term :=
  .pair .exceptIf (.leaf .harmed) (.pair .alt (.leaf .intent) (.leaf .grossOther))
def wrongScope : Forest Unit Term :=
  .pair .alt (.pair .exceptIf (.leaf .harmed) (.leaf .intent)) (.leaf .grossOwn)
def context (h i g k : Bool) (_ : Unit) : Term → Bool
  | .harmed => h
  | .intent => i
  | .grossOwn => g
  | .grossOther => k
def check (a : Forest Unit Term) (h i g k : Bool) :=
  trace a (fun _ => false) (context h i g k) ()

theorem original (h i g k : Bool) :
    check exceptOwn h i g k =
      decide (selfRiskParticipantOutcome true true h i g = .noLiability) := by
  cases h <;> cases i <;> cases g <;> rfl

theorem referenceGap (h i g k : Bool) :
    check exceptOwn h i g k ≠ check wrongReferent h i g k ↔
      h = true ∧ i = false ∧ g ≠ k := by
  cases h <;> cases i <;> cases g <;> cases k <;> decide

theorem scopeGap (h i g k : Bool) :
    check exceptOwn h i g k ≠ check wrongScope h i g k ↔ g = true := by
  cases h <;> cases i <;> cases g <;> cases k <;> decide

-- The word "signal" carries an ordered source and destination.
def ask (s : Bool → Bool → Bool) (p d : Bool) := stopDuty ⟨.waiting,s p d⟩
theorem swap90 (s : Bool → Bool → Bool) (p d : Bool) :
    ask s p d = ask s d p ↔ s p d = s d p := by
  simp [ask,stopDuty]

def stream (s : Bool → Bool → Bool) (p c : Bool) :=
  route189 {sample189 with consent := some (s p c)}
theorem change189 (s : Bool → Bool → Bool) (p c q d : Bool) :
    stream s p c = stream s q d ↔ s p c = s q d := by
  unfold stream
  cases s p c <;> cases s q d <;> decide
end Ground21

#print axioms Ground21.feeBinding
#print axioms Ground21.projectedLoss
#print axioms Ground21.original
#print axioms Ground21.referenceGap
#print axioms Ground21.scopeGap
#print axioms Ground21.swap90
#print axioms Ground21.change189
