import Batch
import Probe
import Dates

namespace Trace29
open Probe29 Review29 Batch29 Native29 Live29
open CnLaw CnLaw.Organization

inductive Scenario where
 | issued | missing | withdrawn | renewed | replay | tail | wrongKey | swapped
 | badOld | foreignVersion | sourceReplaced | noIdentity | empty
 deriving DecidableEq, Repr

def cases13 : List (Scenario × String) :=
  [(.issued,"issued"), (.missing,"missing"), (.withdrawn,"withdrawn"),
   (.renewed,"renewed"), (.replay,"replay"), (.tail,"tail"),
   (.wrongKey,"wrong_key"), (.swapped,"swapped"), (.badOld,"bad_old"),
   (.foreignVersion,"foreign_version"), (.sourceReplaced,"source_replaced"),
   (.noIdentity,"no_identity"), (.empty,"empty")]

def scope (s : Scenario) (i : Nat) : Admission Nat :=
  let a : Event Nat := ⟨i,1,true⟩
  let b : Event Nat := ⟨i,2,false⟩
  let c : Event Nat := ⟨i,3,true⟩
  let early := (s == .issued || s == .missing)
  let seq := if early then [a] else if s == .withdrawn then [a,b] else [a,b,c]
  let tip := if early then a else if s == .withdrawn then b else c
  let reported := if s == .tail then [a,b] else seq
  let claim := if s == .missing then none else
    if early || s == .replay || s == .withdrawn then some a else some c
  -- The expected mismatch positions come from the specified perturbations.
  -- This is a technical model of the binding comparison, not a byte parser.
  let ok := if s == .wrongKey || s == .badOld || s == .sourceReplaced then i != 0
    else if s == .swapped then i != 0 && i != 1
    else if s == .foreignVersion then i != 40 else true
  ⟨s != .noIdentity,s != .empty,seq,reported,tip,claim,ok⟩

theorem expired (q : Query) (i : Nat) :
    plan q (scope .replay i) = .call ∧ plan q (scope .withdrawn i) = .call ∧
    plan q (scope .tail i) = .call ∧ plan q (scope .missing i) = .call := by
  simp [plan,choose,addressed,scope,valid,eligible]

theorem blocked (q : Query) (i : Nat) :
    plan q (scope .empty i) = .hold ∧ plan q (scope .noIdentity i) = .hold := by
  constructor <;> rfl

theorem renewal (q : Query) (i : Nat) :
    plan q (scope .renewed i) = plan q (scope .issued i) ∧
    (scope .renewed i).ticket ≠ (scope .issued i).ticket := by
  simp [plan,choose,addressed,scope,valid,eligible]

def roster : List Query :=
  (alphabet.flatMap fun d => [0,1,7].flatMap fun n =>
    alphabet.map fun e => Query.allowance d n e) ++
  (List.range 14).map (fun i => .interval 24000 (24000+i))

def eventOut : IO Unit := do
  for (s,label) in cases13 do
    for (q,i) in roster.zipIdx do
      let g := scope s i
      IO.println s!"T|{label}|{i}|{(addressed g).toNat}|{(valid g).toNat}|{(invariant q).toNat}|{actionCode (plan q g)}"

#eval eventOut
end Trace29
