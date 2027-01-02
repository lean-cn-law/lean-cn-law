namespace Delete22
open Raw22 Lex22
def cut (xs : List Nat) (i : Nat) := xs.take i ++ xs.drop (i+1)
def altered := generate dict663 (cut doc663 65) (fun ts => [ts])
def mask : List String := ["someReason","severe","self","or","kin","rights","duty",
  "nonperformance","contract","from","actual","or","constructive","year"]
def beforeAndAfter (x : List String) : Bool :=
  x.contains "duty" && x.contains "and" && x.contains "nonperformance"

theorem affectedChar : doc663[65]? = some 32780 := by decide
theorem survives : altered = [mask] := by decide
theorem check : labels663.all beforeAndAfter = true ∧ altered.all beforeAndAfter = false := by
  rw [raw663,survives]
  decide

-- A common erroneous dictionary for the same normalized source.
def collapse (x : String) := if x = "kin" then "self" else x
def confused := generate dict663 doc663 (fun ts => [ts.map collapse])

theorem lexicalAgreement :
    confused.length = labels663.length ∧ labels663.any (fun t => t.contains "kin") = true ∧
    confused.any (fun t => t.contains "kin") = false := by
  rw [raw663]
  decide
end Delete22

#print axioms Delete22.affectedChar
#print axioms Delete22.survives
#print axioms Delete22.check
#print axioms Delete22.lexicalAgreement
