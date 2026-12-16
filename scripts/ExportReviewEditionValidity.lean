import Lean
import CnLaw.Semantics.Constitution.Editions
import CnLaw.Semantics.Constitutional.EthnicUnity.Editions
import CnLaw.Semantics.Constitutional.Legislation.Editions
import CnLaw.Semantics.Social.LaborContract.Editions

open Lean CnLaw.Edition

private def reasonKey : EndReason → String
  | .superseded => "superseded"
  | .repealed => "repealed"
  | .expired => "expired"

private def exportFamily [DecidableEq α] (family : Family α) (source : String) :
    List Json :=
  family.registered.filterMap fun (edition, named) => do
    let v ← family.pinnedText edition
    return Json.mkObj [
      ("law", toJson named.reference.instrument),
      ("edition", toJson named.reference.key),
      ("firstDay", toJson v.firstDay),
      ("endDay", toJson (v.ending.map Prod.fst)),
      ("endReason", toJson (v.ending.map (reasonKey ∘ Prod.snd))),
      ("source", toJson source)]

#eval IO.println <| Json.compress <| toJson <|
  exportFamily CnLaw.Semantics.Constitution.constitutionFamily
    "CnLaw/Semantics/Constitution/Editions.lean" ++
  exportFamily CnLaw.Semantics.Constitutional.EthnicUnity.Editions.ethnicUnityFamily
    "CnLaw/Semantics/Constitutional/EthnicUnity/Editions.lean" ++
  exportFamily CnLaw.Semantics.Constitutional.Legislation.Editions.legislationFamily
    "CnLaw/Semantics/Constitutional/Legislation/Editions.lean" ++
  exportFamily CnLaw.Semantics.Social.LaborContract.Editions.laborContractFamily
    "CnLaw/Semantics/Social/LaborContract/Editions.lean"
