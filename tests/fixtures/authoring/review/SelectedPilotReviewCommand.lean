import CnLawNormVerify.ReviewCompetitionSelection
import CnLaw.Semantics.CivilCommercial.CivilCode.«3-Contracts».«965-Brokerage»
import CnLaw.Semantics.CivilCommercial.CivilCode.«6-Succession».«1124-LegacyAcceptance»
import CnLaw.Semantics.Administrative.FixedFines.WaterOutlet.Article67
import CnLaw.Generated.Corpus.National.cn_03_001
import CnLaw.Generated.Corpus.National.cn_07_007

/-! The three supported native pilot sources only. Import the actual author
declarations and independently compiled legal archives. Do not claim other
paragraphs or later versions, and never substitute a Constitution packet. -/
namespace CnLawNormVerify.SelectedPilotReviewCommand

open CnLaw

def emit (law edition : String) : IO Unit :=
  match law with
  | "cn_03_001" =>
    ReviewCompetitionSelection.emit CnLaw.Generated.Corpus.National.cn_03_001.archive
      CnLaw.Semantics.CivilCommercial.CivilCode.editionFamily.reference?
      (CnLaw.Semantics.CivilCommercial.CivilCode.articlePreparedWindows.windowIndex CnLaw.Generated.Corpus.National.cn_03_001.archive.editions)
      [CnLaw.Semantics.CivilCommercial.CivilCode.Brokerage.article965,
       CnLaw.Semantics.CivilCommercial.CivilCode.LegacyAcceptance.article1124] edition none
  | "cn_07_007" =>
    ReviewCompetitionSelection.emit CnLaw.Generated.Corpus.National.cn_07_007.archive
      CnLaw.Semantics.FixedFine.WaterOutlet.editionFamily.reference?
      (CnLaw.Semantics.FixedFine.WaterOutlet.articlePreparedWindows.windowIndex CnLaw.Generated.Corpus.National.cn_07_007.archive.editions)
      [CnLaw.Semantics.FixedFine.WaterOutlet.article67] edition none
  | _ => throw (IO.userError "unsupported registered pilot instrument")

end CnLawNormVerify.SelectedPilotReviewCommand

def main (args : List String) : IO Unit := do
  let [law, edition] := args | throw (IO.userError "expected pilot law and edition")
  CnLawNormVerify.SelectedPilotReviewCommand.emit law edition
