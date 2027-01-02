import Lean
import Screen

open Lean
run_cmd do
  let env ← getEnv
  let roots : List Name := [`CnLaw.Semantics.Criminal.Sentencing.FixedTermCombination,`CnLaw.Semantics.Criminal.GeneralProvisions.Applicability,`Proof,`Core,`CnLaw.Impact.Scope,`CnLaw.Impact.Rule,`CnLaw.Impact.C19External,`CnLaw.Impact.C38External,`CnLaw.Impact.C19Direct,`CnLaw.Impact.C38Direct,`Emit,`Signed,`Routing,`Channels,`AgeBridge,`Certificate,`AgeCert,`Registered,`Dispatch,`PartialGate,`Order,`Joint,`Hearing,`Screen]
  let keep := fun name => match env.getModuleIdxFor? name with
    | none => false
    | some i => roots.contains (env.header.moduleNames[i.toNat]!)
  for mod in roots do
    let some idx := env.getModuleIdx? mod | throwError "absent {mod}"
    for ci in env.header.moduleData[idx.toNat]!.constants do
      let some val := ci.value? (allowOpaque := true) | continue
      let refs := (val.getUsedConstants.filter keep).map (·.toString)
      let typ := (ci.type.getUsedConstants.filter keep).map (·.toString)
      IO.println s!"EDGE|{mod}|{ci.name}|{ci.isTheorem}|{String.intercalate "," refs.toList}|{String.intercalate "," typ.toList}"
