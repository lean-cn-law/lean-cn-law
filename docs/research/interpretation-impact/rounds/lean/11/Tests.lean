namespace Tests
open Priority Change
abbrev Item := Bool × Nat
abbrev Entry := Block Unit Item
def one : Entry := fun _ => some (true,1)
def two : Entry := fun _ => some (true,2)
def three : Entry := fun _ => some (false,3)
def gate : Entry := fun _ => some (false,0)

theorem splitReuse :
    view Prod.fst [] [one,two] [] () = view Prod.fst [] [two,one] [] () ∧
    view Prod.snd [] [one,two] [] () ≠ view Prod.snd [] [two,one] [] () := by decide
theorem shield :
    view id [gate] [one,three] [] () = view id [gate] [three,one] [] () ∧
    view id [] [one,three] [] () ≠ view id [] [three,one] [] () := by decide
theorem oneOrderNotAll :
    view Prod.fst [] [one,two,three] [] () = view Prod.fst [] [two,one,three] [] () ∧
    view Prod.fst [] [one,two,three] [] () ≠ view Prod.fst [] [three,two,one] [] () := by decide

def every (_ : Unit) (_ : Bool) := True
def old (_ : Unit) (i : Bool) := i
def changed (_ : Unit) (i : Bool) := !i
theorem identityLoss :
    (∀ y, answers every old () y ↔ answers every changed () y) ∧
    ¬carry every every old changed id () := by
  constructor
  · intro y
    exact ⟨fun _ => ⟨!y,trivial,Bool.not_not y⟩,fun _ => ⟨y,trivial,rfl⟩⟩
  · intro h
    exact Bool.false_ne_true (h false trivial).2

theorem singleDirection :
    covered (fun _ i => i = true) every old old () ∧
    ¬covered every (fun _ i => i = true) old old () := by
  constructor
  · exact fun i _ => ⟨i,trivial,rfl⟩
  · intro h
    obtain ⟨i,hi,e⟩ := h false trivial
    exact Bool.false_ne_true (e.symm.trans hi)

theorem phantomSafety :
    clean (fun _ : Bool => False) id Bool.not ∧ ¬ clean (fun _ => True) id Bool.not := by
  exact ⟨fun _ h => False.elim h,fun a => Bool.false_ne_true (a false trivial)⟩

-- A generic policy change with partial evidence bounds, not a calendar.
open CnLaw.Semantics.LaborArbitrationLimitation
def cal : Calendar := ⟨fun n => some (n+365),fun n => some n⟩
theorem labourCases :
    assess cal (.ordinary 0) 500 none [] = some .expired ∧
    assess cal (.wagesWhileEmployed 0) 500 none [] = some .notLimitedWhileEmployed ∧
    assess cal (.wagesAfterTermination 0 400) 500 none [] = some .withinPeriod ∧
    assess cal (.ordinary 0) 365 none [] = none := by decide

open CnLaw.Semantics.CriminalRecidivism
def pair (age : Nat) : Pair :=
  ⟨⟨age,true,none⟩,⟨21,true,none⟩,.fixed,.fixed⟩
theorem recidivismCases :
    general (pair 17) (.completed 1) 0 = false ∧
    Law.dropAge (pair 17) (.completed 1) 0 = true ∧
    general (pair 18) (.completed 1) 0 = true ∧
    Law.dropAge (pair 17) (.completed 6) 0 = false := by decide
end Tests

#print axioms Tests.splitReuse
#print axioms Tests.shield
#print axioms Tests.oneOrderNotAll
#print axioms Tests.identityLoss
#print axioms Tests.singleDirection
#print axioms Tests.phantomSafety
#print axioms Tests.labourCases
#print axioms Tests.recidivismCases
