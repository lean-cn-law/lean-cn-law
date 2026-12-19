import Connect59
open Connect59 CnLaw.Organization
def study (n idx : Nat) : Partial59.Evidence Nat := fun i =>
  match idx / (3 ^ (i.getD n)) % 3 with
  | 0 => some false
  | 1 => some true
  | _ => none

def key : FactStatus → String
  | .undetermined => "01"
  | .negated => "00"
  | .established => "11"

def group (n : Nat) (pol : Bool) : String :=
  String.join ((List.range (3 ^ (n + 1))).map fun i =>
    key (target (study n i) pol (List.range n)))

#eval show IO Unit from do
  for (n,p) in [(5,true),(4,true),(2,false)] do
    IO.println ("rows|" ++ toString n ++ "|" ++ toString p ++ "|" ++ group n p)
  let vals : List FactStatus := [.negated,.established,.undetermined]
  for x in vals do
    for y in vals do
      IO.println ("pair|" ++ key x ++ "|" ++ key y ++ "|" ++
        key (x.or y).not ++ "|" ++ key (x.and y).not)
  for q in vals do
    let counts := vals.flatMap fun x => vals.map fun y =>
      ((q.and (x.or y).not) != (q.and (x.and y).not))
    IO.println ("gate|" ++ key q ++ "|" ++ toString (counts.count true))
