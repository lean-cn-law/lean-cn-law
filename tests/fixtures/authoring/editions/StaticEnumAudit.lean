import tests.fixtures.authoring.editions.StaticEnumInput
import CnLawNormVerify.RetainedConstructorEvidence
open CnLaw CnLaw.LawSource StaticEnum
#eval show Lean.MetaM Unit from do
  let sec : Sec := { id := "fixture-enum#art1", lawId := "fixture-enum", articleNo := 1, status := .inForce, subs := [("1",.inForce)] }
  for (e, expected) in [(StaticEnum.Edition.enacted2000,``Act.old),(StaticEnum.Edition.amended2001,``Act.current)] do
    let some ref := editionFamily.reference? e | throwError "missing family"
    let statute : Statute := {(default : Statute) with id := "fixture-enum", sections := [sec], effectiveDate := ref.key}
    let outline : NormSemanticsPilot.SourceStructure := ⟨ref,statute,ref.key,"pin","pin"⟩
    let check := fun digest word => CnLawNormVerify.checkedRetainedConstructors
      (.ofList ["tests.fixtures.authoring.editions.StaticEnumInput"]) [{outline with actualDigest := digest}]
      [⟨SourceText.inEdition ref 1 "1" word,["1"],[]⟩]
    let ok ← check "pin" "甲"
    unless ok.toList == [expected] do throwError "wrong constructor evidence: {ok.toList}"
    unless (← check "wrong" "甲").isEmpty && (← check "pin" "乙").isEmpty do
      throwError "accepted incorrect independent evidence"

private def checkPowers : Bool := Id.run do
  let some ref := editionFamily.reference? .amended2001 | return false
  let key := sample.key `authority
  let source := SourceText.inEdition ref 1 "2" "甲乙丙"
  let sec : Sec := { id := "fixture-enum#art1", lawId := "fixture-enum", articleNo := 1,
                     status := .inForce, subs := [("1",.inForce),("2",.inForce)], childPaths := [[2,1]] }
  let statute : Statute := {(default : Statute) with id := "fixture-enum", sections := [sec], effectiveDate := ref.key}
  let outline : NormSemanticsPilot.SourceStructure := ⟨ref,statute,ref.key,"pin","pin"⟩
  let full : NormSemanticsPilot.CompleteSourceEvidence := ⟨source,["1","2"],[[2,1]]⟩
  let site : CnLaw.Syntax.Static.Site := ⟨key,⟨"fixture","archive-pin",1,[2,1]⟩,.paragraph "2",source⟩
  let .ok db := CnLaw.Syntax.Static.registry editionFamily.reference? (fun _ _ => some site)
    (fun _ _ => some site) [sample] | return false
  let .ok s := CnLaw.Syntax.Static.select db key (.unique .amended2001 ref) | return false
  let .ok list := CnLaw.Syntax.Static.query s `authority.items | return false
  let check := CnLawNormVerify.checkedNumberedItems? list.cursor
  let some [item] := check [outline] [full] | return false
  let .ok _ := item.action `authority.action | return false
  let .ok issuer := CnLaw.Syntax.Static.query s `authority.issuer | return false
  return (check [{outline with actualDigest := "bad"}] [full]).isNone &&
    (check [{outline with expectedDigest := "other"}] [full]).isNone &&
    (check [outline] [{full with childPaths := [[2,2]]}]).isNone &&
    (check [outline] [{full with full := {source with quotation := "甲乙丙丁"}}]).isNone &&
    (CnLawNormVerify.checkedNumberedItems? issuer.cursor [outline] [full]).isNone

#guard checkPowers
