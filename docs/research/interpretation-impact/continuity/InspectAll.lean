import Lean
import Trust
import SwitchTrace
import Demo
import GapTrace
open Lean
run_cmd do
  let env ← getEnv
  let roots : List Name := [`Kernel,`PeerA63,`Proof,`Core,`Bundles,`Paths,`Chain,`Facts,`Use,`Plan,`Solve,`Limit,`Dynamic,`Choices,`Session,`Carry,`JointRows,`ViewAudit,`ReleaseAudit,`Fault,`Observation,`Obs,`Minimum,`Cover,`Bases47,`Origin47,`Separate47,`Prior48,`Source48,`Groups48,`JointSource,`Chronicle,`Supports,`Noisy,`MasterTrace,`FastTrace,`Hidden,`Trial,`Demo,`GapTrace,`SwitchTrace,`Provenance,`Window,`Origin,`Receipt,`Bulletin,`Alignment,`Trust]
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
