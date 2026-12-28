import WorkPolicy
import Updates
/- The lists of conduct and harm use the same order as the pinned impact/Emit.
   run phases in separate processes: plan, incremental, reference. -/
namespace Trial
open CnLaw.Semantics.CriminalApplicability ImpactAge Precheck
def bits := [false,true]
def opts : List (Option Bool) := [none,some false,some true]
def acts : List Conduct :=
 [.intentionalHomicide,.intentionalInjury,.rape,.robbery,.drugTrafficking,
  .arson,.explosion,.dangerousSubstances,.other]
def outcomes : List Harm :=
 [.death,.seriousInjury false false,.seriousInjury false true,
  .seriousInjury true false,.seriousInjury true true,.other]
def bit (b : Bool) := if b then 1 else 0
def joint (a : Bool × Bool) := 2 * bit a.1 + bit a.2

-- The reference phase invokes the full evaluator. The plan phase never
-- demands the thunk. The incremental phase follows the checked branch.
def emit (phase group : String) (i j old : Nat) (copy : Bool) (fresh : Unit → Nat) : IO Unit := do
  let pre := s!"{group}\t{i}\t{j}\t"
  if phase == "plan" then
    IO.println (pre ++ s!"{old}\t{bit copy}")
  else if phase == "ref" then
    IO.println (pre ++ toString (fresh ()))
  else
    let r := Selector.execute copy old fresh
    IO.println (pre ++ s!"{r.1}\t{r.2}")

def age (phase : String) : IO Unit := do
  let mut i := 0
  for y in [11:17] do
    for act in acts do
      for o in outcomes do
        for e in bits do
          for a in bits do
            let f : AgeFacts := ⟨act,o,e,a⟩
            i := i+1
            let x := before y f
            for g in bits do
              for h in bits do
                emit phase "A" i (bit g * 2 + bit h) (bit (via19 g x))
                  (ageSame x (window y f) g h) (fun _ => bit (direct19 y f h))

def foodGrid (phase : String) : IO Unit := do
  for n in bits do
    for p in bits do
      for k in bits do
        for x in bits do
          let i := 8 * bit n + 4 * bit p + 2 * bit k + bit x
          for q in bits do
            emit phase "F" i (bit q) (bit (fires n p k x)) (foodSame false n p q k x)
              (fun _ => bit (fires n q k x))
            emit phase "J" i (bit q) (joint (branches n p k x)) (foodSame true n p q k x)
              (fun _ => joint (branches n q k x))
  let bases := [0,1,220,2800,9999,10000,10001,10120,20000,51600,900000,2209700]
  for a in bases do
    for b in bases do
      emit phase "P" a b ((amount a).getD 0) (decide (a=b ∨ (a ≤ 10000 ∧ b ≤ 10000)))
        (fun _ => (amount b).getD 0)

open CnLaw.Semantics.AdministrativePenaltyCapacity
def ab : List Ability := [.absent,.impaired,.intact]
def states : List State := [.outsideArt31,.lucidInterval] ++
  (ab.flatMap fun r => ab.map fun c => .covered r c)
def acode : Effect → Nat
 | .noPenalty => 0
 | .mustLessen => 1
 | .mayLessen => 2
 | .mustPenalize => 3
 | .noRule => 4

def adminGrid (phase : String) : IO Unit := do
  let ages := [0,9,11,13,14,17,18,19,70]
  let people := ages.flatMap fun y => states.map fun s => (y,s)
  for ((x,s),i) in people.zipIdx do
    for ((y,t),j) in people.zipIdx do
      emit phase "D" i j (acode (assess x s))
        (ManyValues.admin x y s t) (fun _ => acode (assess y t))

open CnLaw.Semantics.ThirdPartyWorkInjury
def items : List BenefitItem := [.nonmedical,.medical 1 none,.medical 1 (some 0),
  .medical 1 (some 1),.medical 1 (some 2),.medical 2 (some 1),.medical 2 (some 2)]
def files : List WorkPolicy.File := bits.flatMap fun c => bits.flatMap fun r =>
  opts.flatMap fun s => opts.flatMap fun z => items.map fun it => ⟨c,r,s,z,it⟩
-- The mixed radix is injective on the above two-fen grid only.
def wcode : PaymentRefusalReview → Nat
  | .outsideParagraph => 0
  | .rejectsSuitGround => 1
  | .contradictedSuitGround => 2
  | .needsSuitEvidence => 3
  | .needsPaymentEvidence => 4
  | .medical p r => 5 + 3*p + r

def workGrid (phase : String) : IO Unit := do
  for (x,i) in files.zipIdx do
    for (y,j) in files.zipIdx do
      emit phase "W" i j (wcode (WorkPolicy.answer x))
        (WorkPolicy.keep x y) (fun _ => wcode (WorkPolicy.answer y))

end Trial
