import Scan62
import Lean
/-! Full finite cross test of the executable gates. Not used in any proof. -/
namespace Probe62
open Scan62 Lean
abbrev W := Fin 3
abbrev G := Fin 2
def worlds := List.finRange 3
def goals := List.finRange 2
def selected (m : Nat) := worlds.filter (fun w => m.testBit w.val)
def grant (k w : W) : Bool := k != w
def group (m : Nat) (_ : Unit) (w : W) := m.testBit w.val
def result (m : Nat) (g : G) (w : W) := m.testBit (2*w.val + g.val)
def reported (m : Nat) (g : G) := m.testBit g.val

def runOne (l f q s : Nat) : Nat :=
  (List.range 4).foldl (fun c y =>
    let a := before (selected l) worlds [()] (group f) grant (selected s) goals (result q) (reported y)
    let b := after (selected l) worlds [()] (group f) grant (selected s) goals (result q) (reported y)
    c + (a.toNat + 2*b.toNat)*4^y) 0

def series : List Nat :=
  (List.range 8).flatMap fun l =>
  (List.range 7).flatMap fun f =>
  (List.range 64).flatMap fun q =>
  (List.range 8).map (fun s => runOne l (f+1) q s)
#eval IO.println (toJson series).compress
end Probe62
