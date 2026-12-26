-- Append to the fourth-round base, Complete.lean and Missing.lean.
namespace Diagnostic
open Ground Complete Missing CnLaw.Organization
def facts := [FactStatus.negated,.undetermined,.established]
def code (x : FactStatus) : Nat := match x with
  | .negated => 0
  | .undetermined => 1
  | .established => 2
def mask (s : Marks 5) : Nat :=
  (List.finRange 5).foldl (fun k i => if has s i then k + 2^i.val else k) 0
#eval show IO Unit from do
  for m in [false,true] do
    for v in facts do
      let g := network m v
      let status := match readBack (label g 3) with
        | some x => code x
        | none => 9
      let allIn := (Cached.family g).map (fun x => toString (mask x))
      IO.println s!"U {m} {code v} {status} {String.intercalate "," allIn}"
  for a in facts do
    for b in facts do
      for c in facts do
        for d in facts do
          IO.println s!"F {code a}{code b}{code c}{code d} {code (first a b c d)} {code (second a b c d)}"
end Diagnostic
