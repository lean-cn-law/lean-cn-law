import Lean
open Lean
def main (files : List String) : IO Unit := do
  for f in files do
    let (d,_) ← readModuleData f
    IO.println <| "M" ++ (Json.compress (toJson #[toJson f,toJson (d.imports.map (fun x => x.module.toString)),toJson (d.constNames.map Name.toString),toJson (d.extraConstNames.map Name.toString)]))
    for ci in d.constants do
      let v := ci.value? (allowOpaque := true)
      let vs := (v.map Expr.getUsedConstants).getD #[]
      let ty := ci.type.getUsedConstants
      let k := match ci with
        | .thmInfo _ => "thm"
        | .opaqueInfo _ => "opaque"
        | .defnInfo _ => "def"
        | .inductInfo _ => "ind"
        | .ctorInfo _ => "ctor"
        | .axiomInfo _ => "ax"
        | .recInfo _ => "rec"
        | .quotInfo _ => "quot"
      let aux := match ci with
        | .inductInfo i => i.ctors.toArray
        | _ => #[]
      IO.println <| "D" ++ (Json.compress (toJson #[toJson ci.name.toString,toJson k,toJson v.isSome,toJson (ty.map Name.toString),toJson (vs.map Name.toString),toJson (aux.map Name.toString)]))
