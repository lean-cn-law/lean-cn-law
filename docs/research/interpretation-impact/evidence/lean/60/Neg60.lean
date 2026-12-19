import Forest60
import Front60
namespace Neg60
open Forest60 Scope60
-- A minimal diagnostic for shared negation. "a" and "b" are positive perceptions.
def a : Tree := .atom 0
def b : Tree := .atom 1
def narrow : Tree := .disj (.neg a) b
def wide : Tree := .neg (.disj a b)
def shared : Tree := .disj (.neg a) (.neg b)
def printed : Word := [.neg,.var 0,.op .disj,.var 1]
def expanded : Word := [.neg,.var 0,.op .disj,.neg,.var 1]
def cited := "没有注意或者理解".toList
def readings (s : Surface59.Txt) : List Tree :=
  if Front60.part cited s then [wide,shared] else []
def value (n u : Bool) (i : Nat) := if i=0 then n else u

-- For these literal unparenthesized tokens the generic recognizer can only rebracket.
theorem raw : parse printed = [wide,narrow] := by rfl
theorem ellipsis : shared ∈ parse expanded ∧ shared ∉ parse printed := by
  rw [allParses,allParses]
  exact ⟨rfl,by decide⟩
theorem rawMiss (n u : Bool) :
    eval (value n u) shared ∉ outputs printed (value n u) ↔ n = true ∧ u = false := by
  simp only [outputs,raw,List.map_cons,List.map_nil,compile_exact,signed,
    List.mem_cons,List.not_mem_nil]
  cases n <;> cases u <;> decide
theorem pairGap (n u : Bool) :
    eval (value n u) wide ≠ eval (value n u) shared ↔ n ≠ u := by
  cases n <;> cases u <;> decide
theorem spurious :
    true ∈ outputs printed (value true true) ∧
    eval (value true true) shared = false ∧ eval (value true true) wide = false := by
  refine ⟨(answers _ _ _).mpr ⟨narrow,rfl,rfl⟩,rfl,rfl⟩
theorem external (s : Surface59.Txt) (l r : Surface59.Txt)
    (h : s = l ++ (cited ++ r)) (t : Tree) :
    t ∈ readings s ↔ t = wide ∨ t = shared := by
  have act := (Front60.partIff cited s).mpr ⟨by decide,l,r,h⟩
  simp [readings,act]
theorem disjoint (s : Surface59.Txt) (l r : Surface59.Txt)
    (h : s = l ++ (cited ++ r)) :
    shared ∈ readings s ∧ shared ∉ parse printed := by
  exact ⟨(external _ _ _ h _).mpr (.inr rfl),ellipsis.2⟩
end Neg60

#print axioms Neg60.raw
#print axioms Neg60.ellipsis
#print axioms Neg60.rawMiss
#print axioms Neg60.pairGap
#print axioms Neg60.spurious
#print axioms Neg60.external
#print axioms Neg60.disjoint
