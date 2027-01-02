import CnLawNormVerify.ReviewSyntaxFacts
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»

open CnLaw.Semantics.Constitution.Tests.Sources

/-! Real Constitution source, not a generated interpretation or synthetic case.
Run by the registered authoring audit. The selected-review command's packet
adapter additionally verifies receipt/edition/identity before calling this reader. -/
namespace SelectedReviewFacts
open Lean CnLaw CnLaw.Syntax.Static CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLawNormVerify.ReviewSyntaxFacts

private def strField (row : Json) (field : String) : Option String :=
  (row.getObjValAs? String field).toOption

private def sourceCheck (row : Json) (key : ProvisionId) (ref : CnLaw.Edition.Reference) : Bool := Id.run do
  let .ok src := row.getObjVal? "source" | return false
  let .ok grammar := row.getObjVal? "grammarReview" | return false
  return strField src "identity" == some key.key && strField src "edition" == some ref.key &&
    strField src "registration" == some "registered" &&
    (grammar.getObjValAs? Nat "schema").toOption == some 2 &&
    strField src "quotation" == strField grammar "quotation"

private def kinds (row : Json) : Option (Array String) := do
  let grammar ← (row.getObjVal? "grammarReview").toOption
  let facts ← (grammar.getObjVal? "facts").toOption
  let arr ← facts.getArr?.toOption
  arr.mapM fun x => strField x "kind"

private def verify : IO Unit := do
  let .ok db := HistoricalCorpus.registryFor [article1] | throw (IO.userError "real source registry failed")
  let some old := articlePreparedWindows.referenceFor? .enacted1982 | throw (IO.userError "missing old ref")
  let some now := articlePreparedWindows.referenceFor? .amended2018 | throw (IO.userError "missing new ref")
  let key := article1.key `stateNature
  let .ok before := reviewAt db key (.unique .enacted1982 old) | throw (IO.userError "old selected review missing")
  let .ok after := reviewAt db key (.unique .amended2018 now) | throw (IO.userError "new selected review missing")
  unless sourceCheck before key old && sourceCheck after key now do throw (IO.userError "wrong source identity")
  let some beforeKinds := kinds before | throw (IO.userError "missing old facts")
  let some afterKinds := kinds after | throw (IO.userError "missing new facts")
  unless beforeKinds.contains "predicate" && afterKinds.contains "predicate" do throw (IO.userError "missing selected predicate")
  unless [beforeKinds,afterKinds].all (fun ks => ks.contains "declaredBinding" && ks.contains "declaredMeaning") do
    throw (IO.userError "missing actual typed source display")
  unless [beforeKinds,afterKinds].all (fun ks => !ks.any (fun k => ["membership","participation","exclusionDecision"].contains k)) do
    throw (IO.userError "review fabricated legal case evidence")
  unless !(reviewAt db key (.unique .amended2018 old)).isOk &&
      !(reviewAt db key .conflictingVersions).isOk && !(reviewAt db key .incompleteEvidence).isOk &&
      !(reviewAt db key .outsideRecordedPeriods).isOk &&
      !(reviewAt db (article1.key `partyLeadership) (.unique .enacted1982 old)).isOk do
    throw (IO.userError "review admitted wrong source or edition")
  let .ok fundamental := reviewAt db (article1.key `fundamentalSystem) (.unique .amended2018 now) | throw (IO.userError "missing second actual source")
  let some termKinds := kinds fundamental | throw (IO.userError "missing term facts")
  unless termKinds.contains "termReuse" do throw (IO.userError "actual source term reuse omitted")

#eval verify

end SelectedReviewFacts
