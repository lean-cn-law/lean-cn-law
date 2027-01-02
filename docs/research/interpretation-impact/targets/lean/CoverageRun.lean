import Verdict
import Examples

def tag : Verdict.Status → String
  | .empty => "empty"
  | .inconsistent => "inconsistent"
  | .forced => "forced"
  | .mixed => "mixed"
  | .safe => "safe"

def tri := List.finRange 3

def mask (s : Option (List (Fin 3))) : Nat :=
  match s with
  | none => 0
  | some xs => (xs.map (fun x => 2 ^ x.val)).sum

def main : IO Unit := do
  let ks : List (Fin 3 → Nat) :=
    [fun _ => 0, fun x => if x = 2 then 1 else 0,
     fun x => if x = 1 then 1 else 0, fun x => if x = 0 then 0 else 1, fun x => x.val]
  let emptyStatus := Verdict.classify (fun x : Fin 0 => x.val)
    (fun (_ : Fin 0) (_ : Fin 3) => false) [] tri
  IO.println s!"empty-test {tag emptyStatus}"
  for (j,key) in ks.zipIdx |>.map (fun p => (p.2,p.1)) do
    for m in List.range 512 do
      let r := fun x a : Fin 3 => m.testBit (3*x.val+a.val)
      let t := Verdict.classify key r tri tri
      let c := fun i => mask (Audit.least key r tri tri i)
      IO.println s!"{j} {m} {tag t} {c 0} {c 1} {c 2}"
