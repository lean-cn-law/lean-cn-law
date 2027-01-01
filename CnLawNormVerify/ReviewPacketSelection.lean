import CnLaw.Kernel.Syntax.Artifact.Codec
import CnLaw.Generated.Corpus.Constitution

/-! The existing elected packet adapter. Its caller must authenticate bytes
and owner roster before invoking this read-only decoder. -/
namespace CnLawNormVerify.ReviewPacketSelection
open CnLaw CnLaw.Syntax.Static CnLaw.Semantics.Constitution

def read (file : String) (owners : Nat) : IO (List (Article Edition Label Bindings)) := do
  let cap := 64 * 1024 * 1024
  let wire ← Artifact.readBounded cap file
  let .ok packet := Artifact.decode cap wire | throw (IO.userError "invalid packet")
  let .ok articles := packet.toArticles articlePreparedWindows.family.instrument articleOrdinals
      articlePreparedWindows.referenceFor? | throw (IO.userError "wrong instrument or edition domain")
  unless articles.length == owners do throw (IO.userError "wrong accepted article roster")
  return articles

end CnLawNormVerify.ReviewPacketSelection
