import CnLawNormVerify.Discovery
import CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionStateNature

open Lean CnLaw CnLaw.Syntax CnLaw.LegalModel
open CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionStateNature

namespace CheckedKnownReaderFixture

namespace forged
-- Merely using the approved suffix must not make a value a checked reader.
def modelAt := CnLaw.Semantics.Constitution.GeneralPrinciple.stateNature.modelAt
def modelAtKnown (_ : CnLaw.Semantics.Constitution.Edition) := nature
end forged

def rejected := forged.modelAtKnown .amended2018

run_cmd do
  Lean.Elab.Command.liftTermElabM do
    let row ← discoverCheckedReader ``nature
    unless (row.getObjVal? "reader").toOption == some (Json.str
        "CnLaw.Semantics.Constitution.GeneralPrinciple.stateNature") &&
        (row.getObjVal? "edition").toOption == some (Json.str nature.provision.edition) &&
        (row.getObjVal? "quotation").toOption == some (Json.str nature.quotation) do
      throwError "Wrong owner or printed reading in checked reader: {row.compress}"
    let rejected ← try
      discard <| discoverCheckedReader ``rejected
      pure false
    catch ex => pure ((← ex.toMessageData.toString).contains "Unsupported checked reader")
    unless rejected do throwError "A forged checked reader was not rejected at the source-reader gate"

end CheckedKnownReaderFixture
