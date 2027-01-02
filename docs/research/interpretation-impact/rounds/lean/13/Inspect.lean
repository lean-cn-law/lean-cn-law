namespace Inspect13
open Lean
theorem priorEvidence : True := True.intro
theorem proofOnly : True := priorEvidence
theorem statementHook :
    CnLaw.Semantics.WorkInjuryDisabilityGrant.grantFifths .ten 100 100 = 3500 := by decide
def probe (ci : ConstantInfo) : Array Name := Id.run do
    let value := ci.value? (allowOpaque := !ci.isTheorem)
    let mut refs := ci.type.getUsedConstants
    if let some v := value then refs := refs ++ v.getUsedConstants
    return refs

run_cmd do
  let env ← getEnv
  let tests : List (Name × Name × Bool) :=
    [(``CnLaw.Semantics.WorkInjuryDisabilityGrant.grantFifths,
      ``CnLaw.Semantics.WorkInjuryDisabilityGrant.baseFifths,true),
     (``CnLaw.Semantics.WorkInjuryDisabilityGrant.grantFifths,
      ``CnLaw.Semantics.WorkInjuryDisabilityGrant.Grade.months,true),
     (``CnLaw.Semantics.CriminalProbation.assess,
      ``CnLaw.Semantics.CriminalProbation.inside,true),
     (``CnLaw.Semantics.SpousalJointDebt.assess,
      ``CnLaw.Semantics.SpousalJointDebt.CreditorProof.jointBusiness,true),
     (``statementHook,``CnLaw.Semantics.WorkInjuryDisabilityGrant.grantFifths,true),
     (``proofOnly,``priorEvidence,false)]
  for (n,dep,expected) in tests do
    let some ci := env.find? n | throwError "absent declaration"
    let refs := probe ci
    let full := ci.type.getUsedConstants ++
      ((ci.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]
    let seen := refs.contains dep
    let any := full.contains dep
    logInfo m!"EDGE {n} => {dep} | declared={seen} | withProof={any}"
    unless (seen == expected && any) do throwError "unexpected reference"
end Inspect13

#print axioms Inspect13.priorEvidence
#print axioms Inspect13.proofOnly
#print axioms Inspect13.statementHook
