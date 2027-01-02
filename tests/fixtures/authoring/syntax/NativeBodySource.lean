import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry
import CnLaw.Kernel.Syntax.Compiler.Address
import CnLaw.Kernel.Syntax.Tree.Predication

/-! Synthetic unnumbered body controls. The body is the existing ArticleId.body
source identity, not a new numbered article or a special semantic model. -/
namespace NativeBodySource
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static Lean

run_cmd do
  let env ← Lean.getEnv
  let read (text : String) : Except String ArticleId := do
    let stx ← Lean.Parser.runParserCategory env `articleSourceNumber text
    articleIdValue ⟨stx⟩
  match read "body", read "7" with
  | .ok bodyId, .ok numberId =>
    unless bodyId == ArticleId.body && numberId == ArticleId.ordinary 7 do
      throwError "body marker did not preserve the existing typed numbering identity"
  | .error err, _ => throwError "body marker rejected: {err}"
  | _, .error err => throwError "number marker rejected: {err}"
  if (read "body7").isOk then throwError "unexpected body-number mixture"

edition_family for registered "synthetic-native-body" titled "Fixture" where
  enacted ("2020-01-01", 20200101)

formalized_article nativeBody retained_from .enacted2020 source body where
  | S passage source "1[1]"
    | NOUN "序言"
    | PUNCT "。"

formalized_article numbered retained_from .enacted2020 source 7 where
  | S passage source "1[1]"
    | NOUN "条文"
    | PUNCT "。"

#guard nativeBody.sentences.any fun s => s.numbers.any (fun n => n.2 == ArticleId.body)
#guard numbered.sentences.any fun s => s.numbers.any (fun n => n.2 == ArticleId.ordinary 7)
#guard ArticleId.body != ArticleId.ordinary 7

/-- expected exactly one source numbering declaration -/
#guard_msgs (error, substring := true) in
formalized_article wrongNumber retained_from .enacted2020 source body where
  | S passage source 7 "1[1]"
    | NOUN "序言"
    | PUNCT "。"

/-- expected exactly one source numbering declaration -/
#guard_msgs (error, substring := true) in
formalized_article wrongBody retained_from .enacted2020 source 7 where
  | S passage source body "1[1]"
    | NOUN "条文"
    | PUNCT "。"

end NativeBodySource

namespace IndependentDiscourseTime
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static
edition_family for registered "fixture.discourse-time" titled "Synthetic discourse time" where
  enacted ("first",20260101)
  amended ("second",20280101)

-- Noninitial sentence numbers, ordinary numbered article, and arbitrary
-- owner names; the earlier sentence is not the immediately preceding one.
formalized_article sample retained_from .enactedfirst source 27 where
  | S far source "9[2]"
    | NOUN "Rain" .nsubj
    | VERB "fell"
    | PUNCT "."
  | S before source "9[3]"
    | NOUN "The sun" .nsubj
    | VERB "rose" through .enactedfirst
    | VERB "shone" retained_from .amendedsecond
    | PUNCT "."
  | S after source "9[4]"
    | NOUN "Thereafter" .obl =>
        model relation : Tense.Connective.Relation := .since =>
          model antecedent : ReferentConstraint := .precedingSentence
    | PUNCT ","
    | NOUN "birds" .nsubj
    | VERB "sang" => model event : CnLaw.Objects.ObjectId := ⟨"fixture.singing"⟩
    | PUNCT "."

private def editions := [Edition.enactedfirst,.amendedsecond]
private def pin (k : ProvisionId) (e : Edition) : Option Site := do
  let ref ← editionFamily.reference? e
  let (n,text) ← if k == sample.key `far then some (2,"Rainfell.")
    else if k == sample.key `before then some (3,if e == .enactedfirst then "The sunrose." else "The sunshone.")
    else if k == sample.key `after then some (4,"Thereafter,birdssang.")
    else none
  let address := LawSource.ArticlePosition.sentence "9" n
  return ⟨k,⟨"independent-fixture","fixture-digest",27,[9,n]⟩,address,
    LawSource.SourceText.inEdition ref 27 address.key text⟩

private def dbFor := (registry editionFamily.reference? (fun k r => do
  let e ← editions.find? (fun e => editionFamily.reference? e == some r)
  pin k e) pin [sample]).toOption

private def check : Bool := (show Option Bool from do
  let db ← dbFor
  let before := sample.key `before
  let after := sample.key `after
  for e in editions do
    let current ← (db.atEdition after e).toOption
    let previous ← (db.atEdition before e).toOption
    let event ← (query current `after.event).toOption
    let frame ← (event.cursor.predicateContentFor none).toOption
    let [time] ← frame.relativeEventTimes.toOption | none
    let some ⟨owner,actual⟩ := time.preceding | none
    guard (owner == before && actual.record.site == previous.record.site &&
      actual.ref == current.ref && time.relation == .since &&
      time.referencePredicates.isEmpty && frame.modal.isNone)
    -- No nearest-name heuristic or fallback to a wrong earlier sentence.
    for owners in [[],[before,before],[sample.key `far],[after]] do
      let changed : Registry Edition := {db with sourceOwners := fun _ _ => .ok owners}
      let selected ← (changed.atEdition after e).toOption
      let hit ← (query selected `after.event).toOption
      let p ← (hit.cursor.predicateContentFor none).toOption
      guard p.relativeEventTimes.toOption.isNone
    let other ← (db.atEdition before (if e == .enactedfirst then .amendedsecond else .enactedfirst)).toOption
    let changed : Registry Edition := {
      db with
      record := fun k e' => if k == before && e' == e then .ok other.record else db.record k e' }
    let selected ← (changed.atEdition after e).toOption
    guard selected.precedingSentence.toOption.isNone
  return true).getD false

#guard check
end IndependentDiscourseTime
