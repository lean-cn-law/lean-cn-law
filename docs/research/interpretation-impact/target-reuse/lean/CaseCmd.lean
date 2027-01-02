import CaseBridge
import Trial

/- Data-only replay. No case names, expectations, old decisions or citations. -/
namespace CaseCmd
open CnLaw.Semantics.FoodSafetyTenfold CnLaw.Semantics.AdministrativePenaltyCapacity
open CnLaw.Semantics.ThirdPartyWorkInjury

def fee : Option Nat → String | none => "_" | some n => toString n
def act : RecognitionGroundReview → String
  | .legallyInsufficient => "insufficient"
  | .contradictedByEvidence => "contradicted"
  | .needsCivilEvidence => "missing"
  | .outsideParagraph => "outside"

def pay : PaymentRefusalReview → String
  | .outsideParagraph => "outside"
  | .rejectsSuitGround => "reject"
  | .contradictedSuitGround => "contradicted"
  | .needsSuitEvidence => "suit?"
  | .needsPaymentEvidence => "receipt?"
  | .medical p r => s!"{p}+{r}"

def solve (fields : List String) : Option String := do
  match fields with
  | ["F",actor,k,count,price] =>
    let n ← count.toNat?
    let p ← price.toNat?
    guard (n > 0 && (["S","P"].contains actor) && (["0","1"].contains k))
    let a := actor == "P"
    let known := k == "1"
    let j := Trial.joint (Precheck.branches true a known false)
    let byUnit := CaseBridge.separate a known n p
    let byLot := CaseBridge.extra a known (n*p)
    return s!"{j},{fee byUnit},{fee byLot}"
  | ["D","established",age] =>
    let n ← age.toNat?
    return String.intercalate "," (Trial.states.map fun s => toString (Trial.acode (assess n s)))
  | ["D","unproved","_"] => return "no-input"
  | ["R",g] =>
    let gr ← match g with
      | "comp" => some RecognitionGround.compensationReceived
      | "other" => some RecognitionGround.other
      | _ => none
    return String.intercalate "," (Trial.opts.map fun v => act (reviewRecognitionGround true gr ⟨none,v⟩))
  | ["W","other"] =>
    return String.intercalate "," (Trial.bits.flatMap fun b =>
      Trial.opts.map fun u => pay (reviewPaymentRefusal b false ⟨u,none⟩ .nonmedical))
  | ["W","suit",x,y] =>
    let n ← x.toNat?
    let p ← if y == "_" then some none else y.toNat?.map some
    return pay (reviewPaymentRefusal true true ⟨some true,none⟩ (.medical n p))
  | _ => none
end CaseCmd

def main (args : List String) : IO Unit := do
  for s in args do
    let some r := CaseCmd.solve (s.splitOn ",") | throw (IO.userError "unknown projection")
    IO.println r
