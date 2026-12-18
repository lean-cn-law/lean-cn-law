namespace CnLaw.Semantics.LiquidatedDamagesAdjustment
/-- The malicious-breach circumstance in Art. 65(3) indicates the ordinary
    response to a reduction request. It does not fix the adjudicated award. -/
def ordinarilyDenyReduction (inp : LdAdjustmentInput) : Bool :=
  inp.request == .decrease && inp.maliciousBreach
end CnLaw.Semantics.LiquidatedDamagesAdjustment
