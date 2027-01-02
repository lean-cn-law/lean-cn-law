import Machine62
import Lean
/-! Full answer tables on a preset stratified list of admissible families.
No proof depends on #eval. The larger Python census is separately counted. -/
namespace ProofGrid62
open Machine62 Lean
abbrev W := Fin 3
abbrev G := Fin 2
def worlds := List.finRange 3
def goals := List.finRange 2
def selected (m : Nat) := worlds.filter (fun w => m.testBit w.val)
def pools (m : Nat) := ((List.range 8).filter (fun k => m.testBit k)).map selected
def tests (m : Nat) (k w : W) := m.testBit (3*w.val+k.val)
def ans (m : Nat) (g : G) (w : W) := m.testBit (2*w.val + g.val)
def wants (m : Nat) (g : G) := m.testBit g.val
def pack (p : W → Bool) := worlds.foldl
  (fun m w => m + (p w).toNat * 2^w.val) (0 : Nat)
def eval (a m q o : Nat) :=
  let ps := pools a
  let c := pack (iter ps worlds (tests m) goals (ans q) (wants o) 3)
  let d := pack (robust ps worlds (tests m) goals (ans q) (wants o))
  c + 8*d
def census :=
  [1,2,3,6,9,10,12,16,24,26,34,41,72,81,128,255].flatMap fun a =>
  [0,72,273,17,200,137].flatMap fun m =>
  (List.range 64).flatMap fun q =>
  (List.range 4).map fun o => eval a m q o
#eval IO.println (toJson census).compress
end ProofGrid62
