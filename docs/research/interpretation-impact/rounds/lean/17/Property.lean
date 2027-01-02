namespace Anchor17
open Ground17 Space17 CnLaw.Semantics.PropertyOvercharge

-- Each coordinate records the reading carried into one observation of the same model.
inductive Ticket where
  | reg | unified | left (a : AdjustmentReading) | right (a : AdjustmentReading)
  deriving DecidableEq,Repr
open Ticket AdjustmentReading
def slot : Ticket → Option Bool
  | .left _ => some false
  | .right _ => some true
  | _ => none
def table : List (Rule Ticket) :=
  [⟨1,[],reg⟩,⟨2,[reg],unified⟩,
   ⟨3,[reg],left strict⟩,⟨4,[reg],right strict⟩,
   ⟨5,[reg],left existingTerm⟩,⟨6,[reg],right existingTerm⟩]
def lock : List (Veto Ticket) :=
  [⟨unified,[left strict,right existingTerm]⟩,
   ⟨unified,[left existingTerm,right strict]⟩]
def panels := generate slot [false,true] lock table
def loose := generate slot [false,true] [] table
def u : ChargeFacts := { Fee.witness with collectiveDecision := .unknown }
def view (a b : AdjustmentReading) :=
  (illegalCharge a Fee.witness, illegalCharge b u)
theorem two : panels = [[left strict,right strict],[left existingTerm,right existingTerm]] := by decide
theorem four : loose.length = 4 := by decide
theorem agree (a b : AdjustmentReading) : [left a,right b] ∈ panels ↔ a = b := by
  cases a <;> cases b <;> decide
theorem proper (xs : List Ticket) :
    xs ∈ panels ↔ ∃ a : AdjustmentReading, xs = [left a,right a] := by
  rw [two]
  constructor
  · intro h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    exact h.elim (fun a => ⟨strict,a⟩) (fun a => ⟨existingTerm,a⟩)
  · rintro ⟨a,rfl⟩
    cases a <;> decide
theorem independentDomain : Fee.D Fee.witness ∧ Fee.D u := ⟨rfl,rfl⟩
theorem difference :
    view strict strict = (.yes,.unknown) ∧ view existingTerm existingTerm = (.no,.no) ∧
    view existingTerm strict = (.no,.unknown) ∧
    [left existingTerm,right strict] ∈ loose ∧
    [left existingTerm,right strict] ∉ panels := by decide
theorem noSwap (a b : AdjustmentReading) (h : [left a,right b] ∈ panels) :
    view a b ≠ (.no,.unknown) := by
  obtain rfl := (agree a b).mp h
  cases a <;> decide
theorem noMarginalAlarm (a b : AdjustmentReading) :
    (∃ i : AdjustmentReading, [left i,right i] ∈ panels ∧ (view i i).1 = (view a b).1) ∧
    (∃ i : AdjustmentReading, [left i,right i] ∈ panels ∧ (view i i).2 = (view a b).2) :=
  ⟨⟨a,(agree _ _).mpr rfl,rfl⟩,⟨b,(agree _ _).mpr rfl,rfl⟩⟩
-- Attaching one gate to only one of the opposite swaps is insufficient.
theorem dropOne :
    (generate slot [false,true] lock.tail table).length = 3 ∧
    [left strict,right existingTerm] ∈ generate slot [false,true] lock.tail table := by decide
theorem stalePermit :
    (generate slot [false,true] lock (table.filter (fun r => r.src != 1))) = [] ∧
    (generate slot [false,true] lock (table.filter (fun r => r.src != 2))).length = 4 := by decide
end Anchor17

#print axioms Anchor17.two
#print axioms Anchor17.four
#print axioms Anchor17.agree
#print axioms Anchor17.proper
#print axioms Anchor17.independentDomain
#print axioms Anchor17.difference
#print axioms Anchor17.noSwap
#print axioms Anchor17.noMarginalAlarm
#print axioms Anchor17.dropOne
#print axioms Anchor17.stalePermit
