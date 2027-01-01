import CnLawNormVerify.ReviewCompetitionSelection
import CnLawNormVerify.ReviewPacketSelection

/-! Optional command adapter for a caller-authenticated static packet. The
packet receipt is verified by the host command before invoking this reader. -/
namespace CnLawNormVerify.SelectedReviewCommand
open CnLaw CnLaw.Syntax.Static CnLaw.Semantics.Constitution

/-- Select one explicit edition reference and stable logical provision. These
are separate identities; no date parsing, current-edition fallback or history
replay is performed. -/
def emit (file : String) (owners : Nat) (editionKey : String) (provisionKey : Option String) : IO Unit := do
  let articles ← ReviewPacketSelection.read file owners
  ReviewCompetitionSelection.emit CnLaw.Generated.Corpus.Constitution.archive
    articlePreparedWindows.referenceFor?
    (articlePreparedWindows.windowIndex CnLaw.Generated.Corpus.Constitution.archive.editions)
    articles editionKey provisionKey

end CnLawNormVerify.SelectedReviewCommand

def main (args : List String) : IO Unit := do
  let [file, count, edition, provision] := args | throw (IO.userError "expected packet owner-count edition provision-key")
  let some owners := count.toNat? | throw (IO.userError "invalid owner count")
  CnLawNormVerify.SelectedReviewCommand.emit file owners edition
    (if provision == "--all-provisions" then none else some provision)
