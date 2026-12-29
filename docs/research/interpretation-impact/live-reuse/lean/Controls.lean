import Receipt

namespace Controls29
open Live29 Review29

def both := [false,true]
def on (_ : Bool) := true
def off (_ : Bool) := false
def order (i : Bool) := if i then 1 else 0
def cycle : Rules Bool | false => [[true]] | true => [[false]]
def seeded : Rules Bool | false => [[],[true]] | true => [[false]]
def parallel : Rules Bool | false => [] | true => [[],[false]]
def staleCheck (r : Rules Bool) (x : Bool → Bool) :=
  both.all fun i => testRow r x i == x i

-- A cycle left over from a canceled seed is still a fixed point locally.
theorem staleCycle :
    (both.map (recalc seeded 2) = [true,true]) ∧
    staleCheck cycle on = true ∧ check both [] cycle on order = false ∧
    both.map (decideFlags both [] cycle on order) = [false,false] ∧
    both.map (decideFlags both both cycle on order) = [false,false] := by decide

-- Same subset of changed names. Only the presence of the second support differs.
theorem alternative :
    check both [false] parallel on order = true ∧
    both.map (update [false] parallel on 1) = [false,true] ∧
    check both [false] cycle on order = false ∧
    both.map (update [false] cycle on 1) = [true,true] ∧
    both.map (decideFlags both [false] cycle on order) = [false,false] := by decide

-- Without the universal blocker the stale negative would also escape.
theorem missedPositive :
    check both [false] seeded off order = false ∧
    both.map (update [false] seeded off 1) = [true,false] ∧
    both.map (decideFlags both [false] seeded off order) = [true,true] := by decide

-- One missed dependency changes the least set even with the same observed output.
def either : Rules Bool | false => [[]] | true => [[false]]
def independent : Rules Bool | false => [[]] | true => [[]]

theorem sameNowDifferentImpact :
    both.map (recalc either 2) = both.map (recalc independent 2) ∧
    fenceAt both either (!·) on true = false ∧
    fenceAt both independent (!·) on true = true ∧
    recalc (change either (!·) false) 2 true = false ∧
    recalc (change independent (!·) false) 2 true = true := by decide

-- Uniform interval over arbitrary row replacement is wider than some real domains.
-- Only simultaneous substitutions "false has a seed" OR "true has a seed" are legal.
def linked (b : Bool) : Rules Bool
  | false => if b then [[]] else []
  | true => if b then [[false]] else [[]]

theorem correlated :
    (∀ b, recalc (linked b) 2 true = true) ∧
    fenceAt both (linked true) on on true = false := by
  constructor
  · intro b; cases b <;> decide
  · decide

-- Equality of an output does not imply equality of the source of that output.
theorem split :
    assessor .negated .negated true true = .copy ∧
    assessor .negated .undetermined true true = .call ∧
    assessor .negated .negated true false = .call ∧
    assessor .negated .negated false true = .hold ∧
    month 24000 24001 true true = .call ∧ month 24000 24002 true true = .copy ∧
    evaluate .copy 0 0 1 ≠ full true 0 0 := by decide

end Controls29
