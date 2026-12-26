import LinkRaw59
import Front60
namespace Signed60
open Surface59 LinkRaw59
def attach (speaker : Txt) (positive : Bool) : Txt :=
  if positive then speaker else speaker ++ ['未']
def choices (names : List Txt) (stem : Txt) (sign : Bool) :=
  names.filter (fun n => decide (stem = attach n sign))
def flags (names : List Txt) (stem : Txt) :=
  (!(choices names stem true).isEmpty,!(choices names stem false).isEmpty)
def select (names : List Txt) (stem : Txt) :=
  (flags names stem).1 && !(flags names stem).2

theorem choiceIff (names : List Txt) (stem s : Txt) (sign : Bool) :
    s ∈ choices names stem sign ↔ s ∈ names ∧ stem = attach s sign := by
  simp [choices]
theorem found (names : List Txt) (stem : Txt) (sign : Bool) :
    (!(choices names stem sign).isEmpty) = true ↔ ∃ s ∈ names, stem = attach s sign := by
  have h : (!(choices names stem sign).isEmpty) = true ↔ ∃ s, s ∈ choices names stem sign := by
    cases choices names stem sign <;> simp
  simp only [h,choiceIff]
theorem guardIff (names : List Txt) (stem : Txt) :
    select names stem = true ↔ stem ∈ names ∧ ¬∃ n ∈ names, stem = n ++ ['未'] := by
  unfold select flags
  simp only [Bool.and_eq_true]
  have yes := found names stem true
  have no := found names stem false
  simp only [attach,ite_true,Bool.false_eq_true,ite_false] at yes no
  rw [← no]
  rw [yes]
  simp
theorem neverPositive (names : List Txt) (s : Txt) (m : s ∈ names) :
    select names (s ++ ['未']) = false := by
  cases h : select names (s ++ ['未']) with
  | false => rfl
  | true => exact False.elim (((guardIff _ _).mp h).2 ⟨s,m,rfl⟩)
def filterPositive (names : List Txt) (l r : Txt) : List Frame :=
  if Front60.risk (l ++ r) Front60.quotes then []
  else (generate l r).filter (fun x => select names x.2.2.before)
theorem gate (names : List Txt) (l r : Txt) (f : Frame) :
    f ∈ filterPositive names l r ↔
      Front60.risk (l ++ r) Front60.quotes = false ∧ desc l r f ∧
        f.2.2.before ∈ names ∧ ¬∃ n ∈ names, f.2.2.before = n ++ ['未'] := by
  unfold filterPositive
  cases h : Front60.risk (l ++ r) Front60.quotes <;> simp [guardIff,exactPairs]

theorem lexicalAmbiguity :
    flags ["庚".toList,"庚未".toList] "庚未".toList = (true,true) ∧
    select ["未成年人".toList] "未成年人".toList = true ∧
    select ["庚未".toList] "庚未".toList = true := by decide
end Signed60

#print axioms Signed60.choiceIff
#print axioms Signed60.found
#print axioms Signed60.guardIff
#print axioms Signed60.neverPositive
#print axioms Signed60.gate
#print axioms Signed60.lexicalAmbiguity
