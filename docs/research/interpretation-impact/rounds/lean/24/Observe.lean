namespace Observe24
open CnLaw.Semantics.PropertyOvercharge CnLaw.Examples.GuidingCases
open CnLaw.Interpretation.NodeObservation
def bit (p : Bool) := if p then "1" else "0"
def tr : Evidence → Option Bool
  | .unknown => none
  | .yes => some true
  | .no => some false
def cmp (a b : Evidence) : String :=
  match compareKnown (tr a) (tr b) with
  | .distinguished => "D"
  | .sameHere => "S"
  | .unresolved => "U"
def ev : List Evidence := [.no,.unknown,.yes]
def forms (n : Nat) : List (List Evidence) :=
  match n with
  | 0 => [[]]
  | k+1 => ev.flatMap fun x => (forms k).map (x :: ·)
def all : List ChargeFacts :=
  ([.scopeExpansion,.rateIncrease,.duplicate,.ordinary,.unknown] : List ChargeKind).flatMap fun k =>
    (forms 7).filterMap fun xs => match xs with
      | [a,b,c,d,e,f,g] => some ⟨k,a,b,c,d,e,f,g⟩
      | _ => none
def change (q : AdjustmentReading → ChargeFacts → Evidence) (x : ChargeFacts) :=
  let a := q .strict x
  let b := q .existingTerm x
  bit (decide (a ≠ b)) ++ cmp a b
def observe (x : ChargeFacts) := change adjustmentAuthority x ++ change illegalCharge x
def observed := String.join (all.map observe)
def road : List Encounter :=
  ([.walking,.haltedByCar,.waiting] : List Motion).flatMap fun m =>
    [false,true].map fun b => ⟨m,b⟩
def enc : Route189 → String
  | .missing => "0"
  | .outside => "1"
  | .breachOnly => "2"
  | .benefitEvidenceNeeded => "3"
  | .mayConsiderBenefit => "4"
def vals : List (Option Bool) := [none,some false,some true]
def routes := vals.flatMap fun a => vals.flatMap fun b => vals.flatMap fun c =>
  vals.flatMap fun d => vals.flatMap fun e => vals.map fun f => Stream189.mk a b c d e f
def stream (r : Stream189) :=
  enc (route189 r) ++ enc (Law24.routed r) ++
    enc (route189 {r with benefitEstablished := some (r.benefitEstablished.getD false)}) ++
    enc (route189 {r with benefitEstablished := some (r.benefitEstablished.getD true)})
#eval "road:" ++ String.join (road.map fun x => bit (stopDuty x) ++ bit (moving x && !x.signal))
#eval "stream:" ++ String.join (routes.map stream)
#eval "fee:" ++ observed
end Observe24
