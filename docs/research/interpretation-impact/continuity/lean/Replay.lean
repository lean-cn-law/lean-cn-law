import Use

namespace Nested
-- Restricted comparison questions. External legal interpretation is not
-- produced by the truth-table identities.
theorem use_formula (useInScope lawful price : Bool) :
    judge [useInScope, lawful, !price] = (useInScope && !(lawful && price)) := by
  cases useInScope <;> cases lawful <;> cases price <;> decide

theorem defence_formula (defensive special ordinary : Bool) :
    judge [defensive, !special, ordinary] = (defensive && (special || ordinary)) := by
  cases defensive <;> cases special <;> cases ordinary <;> decide

theorem process_formula (violation minorCandidate harm : Bool) :
    judge [violation, minorCandidate, harm] =
      (violation && !(minorCandidate && !harm)) := by
  cases violation <;> cases minorCandidate <;> cases harm <;> decide

theorem unneeded_middle (b : Bool) :
    judge [true,b,true] = true ∧ depth [true,b,true] = (if b then 3 else 1) := by
  cases b <;> decide

theorem missing_last :
    judge [true,true,false] ≠ judge [true,true,true] := by decide

def parse (s : String) := if s == "-" then [] else s.toList.map (· == '1')
def bit (x : Bool) := if x then "1" else "0"
def render (x : List Bool) := if x.isEmpty then "-" else String.join (x.map bit)

def rowInfo (s : String) : String :=
  let w := parse s
  let m := pick w
  String.intercalate ";" [bit (judge w),toString (depth w),render ((List.range w.length).map m),
    toString (fee w m)]

def tableInfo (s : String) : String :=
  let xs := if s == "_" then [] else (s.splitOn ",").map parse
  let rs := reps xs
  let flags := fun ok => bit (check xs false ok odd) ++ bit (check xs true ok odd)
  String.intercalate ";" [String.intercalate "," (rs.map render),flags true,flags false]

def decision (o before after trust s : String) : String :=
  let xs := (s.splitOn ",").map parse
  let d := depth (parse o)
  let grant := fun (i : Nat) => trust.toList[i]? == some '1'
  let a := check xs (odd d) (grant 0) odd
  let b := check xs d (grant 1) id
  let c := check xs (before.toList[d]?) (grant 2) (fun k => after.toList[k]?)
  bit a ++ bit b ++ bit c
end Nested

-- The offline harness validates lengths and characters. No permissions,
-- question identities or domain claims are obtained from this input parser.
def main : IO Unit := do
  let fd ← IO.getStdin
  repeat
    let l ← fd.getLine
    if l.isEmpty then break
    match l.trimAscii.toString.splitOn ":" with
    | ["R",s] => IO.println (Nested.rowInfo s)
    | ["T",s] => IO.println (Nested.tableInfo s)
    | ["B",o,a,b,g,s] => IO.println (Nested.decision o a b g s)
    | _ => throw (IO.userError "invalid internal request")
