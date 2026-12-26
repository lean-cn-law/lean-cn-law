import Revoke59
open Binder59 Binder59.K
namespace ProbeRevoke
def row (x : Nat) : Row := Revoke59.bind (x.testBit 0) (x.testBit 1) (x.testBit 2)
  (x.testBit 3) (x.testBit 4) (x.testBit 5) (x.testBit 6)
def fields : List K := [source,tagL,excA,excB,actor,tagR,purpose]
def accepts (t : Nat) (r : Row) : Bool :=
  fields.zipIdx.all fun (k,i) => let v := (t/3^i)%3; v == 2 || v == (r k).toNat
def coded (r : Row) : Nat := 2*(out r).1.toNat + (out r).2.toNat
def linked (r : Row) (t : Nat) (k : Bool) : Bool :=
  let z := Revoke59.bind (r source) k (r excA) (r excB) (r actor) k (r purpose)
  accepts t z && out z == out r
def collect (xs : List Row) : Nat := xs.foldl (fun m r => m ||| (1 <<< coded r)) 0
def check (t : Nat) : String :=
  let free := ((List.range 128).map row).filter (accepts t)
  let tied := free.filter fun z => z tagL == z tagR
  let every := free.all fun z => linked z t false || linked z t true
  s!"{t}|{collect tied}|{collect free}|{every}"
#eval (List.range 2187).forM fun i => IO.println (check i)
end ProbeRevoke
