import Spectrum58
namespace Stress58
open Local58 Spectrum58
def candidates : List Nat := [0,1,2]
def env (b : Bool) : Env Unit := fun _ => b
def bits (k : Nat) (u : Env Unit) : Bool :=
  if k = 0 then false else if k = 1 then u () else !(u ())
def loc (_ : Nat) : List Unit := [()]
def labelled (k : Nat) (u : Env Unit) := (k,bits k u)

-- Stable on the minimal set and on the maximal set. The family in
-- between still contains a state where changing a fact changes the set.
theorem extremes :
    Blocks58.same [0] [] bits (env false) (env true) = true ∧
    Blocks58.same candidates [[0],[1],[2]] bits (env false) (env true) = true ∧
    Blocks58.same candidates [[0]] bits (env false) (env true) = false ∧
    Blocks58.same [0,1] [[0],[1]] bits (env false) (env true) = false := by
  decide

theorem distinctTargets :
    compute candidates [[0]] bits loc = some [()] ∧
    compute candidates [[0],[1],[2]] bits loc = some [] ∧
    compute candidates [[0],[1],[2]] labelled loc = some [()] ∧
    compute candidates [[1,2]] bits loc = some [()] ∧
    compute candidates [[3]] bits loc = none ∧
    compute [] [] bits loc = none := by
  decide

-- The answer can be determined at one fact but the set of admitted
-- readings can stay undetermined. Conversely a constant fact signature
-- can leave every outcome unresolved across fitting families.
theorem twoQuestions :
    Blocks58.known candidates [[1],[2]] bits (env false) = true ∧
    Blocks58.known candidates [[0]] bits (env false) = false ∧
    Blocks58.known [1,2] [] (fun k (_ : Env Unit) => k) (env false) = false ∧
    compute [1,2] [] (fun k (_ : Env Unit) => k) loc = some [] := by
  decide

-- A complete licensed explanation can contain alternative reasons. Merely
-- preserving the two marginals of a joint answer can hide every change.
def pairs (k : Bool) (u : Env Unit) := (k,xor k (u ()))
def both : List Bool := [false,true]
def req : List (List Bool) := [[true],[false]]
theorem marginals :
    compute both req (fun k w => (pairs k w).1) (fun _ => [()]) = some [] ∧
    compute both req (fun k w => (pairs k w).2) (fun _ => [()]) = some [] ∧
    compute both req pairs (fun _ => [()]) = some [()] := by
  decide

-- A real parse can be ambiguous yet admit a safe field set. Locations
-- distinguish effects. No reading is selected as the sole legal one.
def dict : List (Scope58.Word Char String String) :=
  [⟨['p'],.gate "K" true⟩,⟨['p'],.gate "K" false⟩,⟨['q'],.give "respond"⟩]
def a : Parsed String String := [((1,2,"respond"),[("K",true)])]
def b : Parsed String String := [((1,2,"respond"),[("K",false)])]
theorem ambiguous :
    ScopeKey58.infer dict ['p','q'] = none ∧
    fromText dict ['p','q'] [] = some ["K"] ∧
    fromText dict ['p','q'] [[a,b]] = some ["K"] ∧
    fromText dict ['p','q'] [[a],[b]] = some [] ∧
    fromText dict ['p','q'] [[]] = none ∧
    fromText dict ['q','z'] [] = none := by
  decide
end Stress58
#print axioms Stress58.extremes
#print axioms Stress58.distinctTargets
#print axioms Stress58.twoQuestions
#print axioms Stress58.marginals
#print axioms Stress58.ambiguous
