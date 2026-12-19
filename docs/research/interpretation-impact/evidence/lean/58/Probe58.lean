import Joint58
import Bounds58
namespace Probe58
open Windows58 Segment58 Cover58 Tree58 Forest58

def atoms (ws : List String) : List (List Char) := ws.map String.toList
def mark (u : Window Char) : String := toString u.1 ++ ":" ++ String.ofList u.2
def showSeg (words : List String) (s : String) : String :=
  let g := lex s.toList (atoms words)
  let live := (may g 0).eraseDups
  let must := live.filter fun z => unavoidable g 0 (fun y => y == z)
  let tag := fun z : Window Char => z.1 == 0
  String.intercalate "\t" [toString (decide (0 ∈ productive g)), String.intercalate "," (live.map mark),
    String.intercalate "," (must.map mark), toString (unavoidable g 0 tag)]

def pair (p : Cut) : String := toString p.1 ++ ":" ++ toString p.2
def row (words : List String) (s : String) (id : String) : IO Unit := do
  let t := s.toList
  let n := t.length
  let hits := Scan58.scan t (atoms words)
  IO.println (String.intercalate "\t" ["r",id,toString n,toString (windows t).length,
    toString (lanes n).length, String.intercalate "," (hits.map mark)])
  for z in lanes n do
    IO.println (String.intercalate "\t" ["c",id,pair z, String.intercalate "," ((plan n z).map pair)])

def testGrammar : Grammar Nat String := [
  ⟨0,[1],["a"]⟩, ⟨0,[2],["b"]⟩, ⟨0,[3,4],["dead"]⟩, ⟨1,[0],["again"]⟩,
  ⟨1,[],["always"]⟩, ⟨2,[],["always"]⟩, ⟨3,[3],["cycle"]⟩, ⟨4,[],["stranded"]⟩]

theorem checkBranches :
    0 ∈ productive testGrammar ∧ 3 ∉ productive testGrammar ∧ 4 ∈ productive testGrammar ∧
    "dead" ∉ may testGrammar 0 ∧ "stranded" ∉ may testGrammar 0 ∧
    "again" ∈ may testGrammar 0 ∧
    unavoidable testGrammar 0 (fun a => a == "always") = true ∧
    unavoidable testGrammar 0 (fun a => a == "a") = false ∧
    unavoidable testGrammar 0 (fun a => a == "b") = false ∧
    unavoidable testGrammar 0 (fun a => a == "a" || a == "b") = true ∧
    unavoidable testGrammar 3 (fun _ => true) = false := by
  decide

end Probe58
#print axioms Probe58.checkBranches

def main (args : List String) : IO Unit := do
  let input ← IO.FS.readFile (args.headD "in58.tsv")
  let mut words : List String := []
  for line in input.splitOn "\n" do
    match line.splitOn "\t" with
    | "d"::d => words := d
    | ["r",name,s] => Probe58.row words s name
    | "p"::name::s::d => IO.println ("p\t" ++ name ++ "\t" ++ Probe58.showSeg d s)
    | [""] => pure ()
    | _ => throw (IO.userError "Malformed input")
