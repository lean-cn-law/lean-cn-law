import Together
import Four
import Permission
import Availability

/- Replay on finite tables. Only the fact vector is used by the target.
   Asking a question exposes exactly one document value. The answer
   vector from outside Lean is checked later, never encoded in the input. -/
namespace S4Run
open S4Proc S4Menu S4Loss Pool52
structure Row where
  tag : String
  fact : List Nat
  raw : List Nat
  deriving DecidableEq
structure Panel where
  tag : String
  goal : String
  price : List Nat
  groups : List Nat
  rows : List Row
def bit (w : Row) (i : Nat) := w.fact[i]? == some 1
def num (v : Bool) : Nat := if v then 1 else 0
def read (w : Row) (q : Nat) := w.raw[q]?.getD 1000000
def fee (p : Panel) (q : Nat) := p.price[q]?.getD 1000000
def menu (p : Panel) := List.range p.price.length
def target (p : Panel) (w : Row) : List Nat :=
  let a := bit w 0
  let x := bit w 1
  let y := bit w 2
  let t := num (replaceFlag (th a x y))
  let j := firstID a x y
  match p.goal with
  | "other_lot_has_eligible_replacement" => [t]
  | "blocked2_and_replacement" => [num a,t]
  | "other_lot_has_eligible_replacement_with_inputs" => t :: w.fact
  | "threshold_and_replacement" => [num (replaceFlag (wh a x))]
  | "some_replacement" => [num (nominee a x y).isSome]
  | "first_eligible_id_or_0" => [j]
  | "first_eligible_id_or_0_with_inputs" => j :: w.fact
  | "retain_restart_reselect" => [fjCode (fj a x y)]
  | "original_result_invalidated" =>
    [num (decide ((S3Docket.decode (fj a x y)).1 = .voidAward))]
  | "named_result_complaint_replacement" =>
    [num (replaceFlag (S3Raw.recalc S4Four.port (fun i => bit w (i-1))))]
  | "one_complete_pair" => [num ((a && x) || (y && bit w 3))]
  | "same_joint_answer" => [0,1]
  | "both_required" => [num (a && x)]
  | "x" | "read_bit" | "recover_bit_despite_one_unmarked_group_flip" => [num a]
  | "GZ_qualified" => [num (S4GZ.both (a,x))]
  | "GZ_bonus" => [num (S4GZ.one (a,x))]
  | "GZ_joint" => [num (S4GZ.both (a,x)),num (S4GZ.one (a,x))]
  | _ => []
def csv (v : List Nat) := String.intercalate "," (v.map toString)
def showPlan (p : Panel) (s : Option (List Nat)) :=
  match s with
  | none => ["-","-"]
  | some qs => [toString (total (fee p) qs),csv qs]
def groupID (p : Panel) (q : Nat) := p.groups[q]?.getD 1000000
def dep (p : Panel) (i q : Nat) := decide (i = groupID p q)
def masks (p : Panel) := [] :: (((menu p).map (groupID p)).eraseDups.map (fun i => [i]))
def lossPlan (p : Panel) :=
  select (masked read (dep p)) (fun w => target p w.1) (fee p) (menu p)
    (expand p.rows (masks p)) (fun _ => true)
theorem allGroups (p : Panel) : covers (dep p) (masks p) (menu p) 1 :=
  S4History.byGroups (groupID p) (menu p)
theorem robustPlan (p : Panel) (s : List Nat) (ok : lossPlan p = some s) :
    s ⊆ menu p ∧ stable read (target p) (dep p) p.rows (masks p) s ∧
    ∀ t : List Nat, t ⊆ menu p → stable read (target p) (dep p) p.rows (masks p) t →
       total (fee p) s ≤ total (fee p) t :=
  S4Loss.minimum read (target p) (dep p) p.rows (masks p) _ _ ok
def tab (ss : List String) := IO.println (String.intercalate "\t" ss)
def runOne (p : Panel) : IO Unit := do
  for w in p.rows do
    if w.raw.length != p.price.length || (target p w).isEmpty then
      throw (IO.userError ("bad row: " ++ p.tag ++ " " ++ w.tag))
  let result := S4Core.report read (target p) (fee p) (menu p) [] p.rows
  let loss := showPlan p (if p.rows.isEmpty then none else lossPlan p)
  match result with
  | .empty => tab (["P",p.tag,"empty","-","-","-"] ++ loss)
  | .collision => tab (["P",p.tag,"impossible","-","-","-"] ++ loss)
  | .ready s n _ => tab (["P",p.tag,"ok"] ++ showPlan p (some s) ++ [toString n] ++ loss)
  for w in p.rows do
    let pt := select read (target p) (fee p) (menu p) p.rows (atRow w)
    let line := ["R",p.tag,w.tag,csv (target p w)] ++ showPlan p pt
    match result with
    | .ready _ _ t =>
      if S4Reuse.accept read p.rows t (read w) != some (target p w) then
        throw (IO.userError ("wrong leaf: " ++ p.tag))
      tab (line ++ [csv (S4Tree.path read w t)])
    | _ => tab (line ++ ["-"])
def replay (panels : List Panel) : IO Unit := panels.forM runOne

end S4Run
