namespace CnLaw.Semantics.LiquidatedDamagesAdjustment
inductive AdjustmentRequest where
  | none : AdjustmentRequest
  | increase : AdjustmentRequest
  | decrease : AdjustmentRequest
  deriving Repr, DecidableEq
structure LdAdjustmentInput where
  agreedLdFen : Option Nat
  actualLossFen : Nat
  request : AdjustmentRequest
  noAdjustmentClause : Bool
  maliciousBreach : Bool
  /-- Amount fixed by the court or arbitral body, in fen, when adjustment was requested. -/
  awardFen : Option Nat
  deriving Repr, DecidableEq
/-- Art. 585(2). The adjudicated award is an external input. Check the
    direction against the request; the unadjusted amount can be upheld.
    With no request the agreed amount stands. Missing disputed outcomes
    remain unknown. Art. 64(3) bars relying solely on an exclusion clause. -/
def adjustedLdReferenceFen (inp : LdAdjustmentInput) : Option Nat := do
  let agreed ← inp.agreedLdFen
  match inp.request with
  | .none => return agreed
  | .increase =>
    let award ← inp.awardFen
    if agreed ≤ award then some award else none
  | .decrease =>
    let award ← inp.awardFen
    if award ≤ agreed then some award else none
end CnLaw.Semantics.LiquidatedDamagesAdjustment
