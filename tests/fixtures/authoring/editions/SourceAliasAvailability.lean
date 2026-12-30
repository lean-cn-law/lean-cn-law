import CnLaw.Kernel.Syntax.Article
import CnLawNormVerify.ReviewSyntaxFacts
import CnLaw.Kernel.Syntax.Tree.Static
import CnLaw.Kernel.Syntax.Source.EditionRegistry

open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.LegalModel CnLaw.Objects

edition_family for registered "fixture.alias-availability" titled "Alias availability" where
  enacted ("initial", 20000101)
  amended ("middle", 20010101)
  amended ("current", 20020101)

formalized_article exampleLaw retained_from .enactedinitial where
  | S later source 7 "1" retained_from .amendedmiddle
    | NOUN "later" export_term sharedTerm => model termValue : ObjectId := ⟨"shared"⟩ =>
      { explanation := "A later term.", value := .term termValue }
    | PUNCT "."
  | S earlier source 7 "2"
    | NOUN "earlier" => use_term later.sharedTerm => model aliasValue := later.termValue =>
      { explanation := "Original wording remains in force.", value := .term aliasValue }
    | PUNCT "."

-- A separate explicitly synthetic legal identity is retired before the
-- last edition. Its shared model definition remains available, but the
-- retired printed source is not recast as a current legal citation.
formalized_article retiredFixture retained_from .enactedinitial where
  | S old source 8 "1" retained_from .enactedinitial through .amendedmiddle
    | NOUN "office" => model former : ObjectId := ⟨"fixture.retired.office"⟩
    | PUNCT "."
  | S useOld source 8 "2"
    | NOUN "office" => model sharedOffice := old.former
    | PUNCT "."

private def editions := [Edition.enactedinitial,.amendedmiddle,.amendedcurrent]
private def shared : ObjectId := ⟨"shared"⟩

private def pin (key : ProvisionId) (e : Edition) : Option Site := do
  let ref ← editionFamily.reference? e
  let located : Option (ArticleId × String × Nat × String) :=
    if key == exampleLaw.key `earlier then some (7,"2",2,"earlier.")
    else if key == exampleLaw.key `later && e != .enactedinitial then some (7,"1",1,"later.")
    else if key == retiredFixture.key `old && e != .amendedcurrent then some (8,"1",1,"office.")
    else if key == retiredFixture.key `useOld then some (8,"2",2,"office.")
    else none
  let (article,p,n,text) ← located
  return ⟨key,⟨"fixture","alias-availability-digest",article,[n]⟩,.paragraph p,
    LawSource.SourceText.inEdition ref article p text⟩

private def database := (registry editionFamily.reference? (fun key ref => do
  let e ← editions.find? (fun e => editionFamily.reference? e == some ref)
  pin key e) pin [exampleLaw,retiredFixture]).toOption

-- A shared static model definition is not a source citation. The earlier
-- local alias remains typed even when its later printed origin is absent.
#guard (show Option Bool from do
  let db ← database
  let s ← (db.atEdition (exampleLaw.key `earlier) .enactedinitial).toOption
  let hit ← (query s `earlier.aliasValue).toOption
  let value ← hit.cursor.bound.toOption
  return value.identity == some shared && s.record.site.source.quotation == "earlier." &&
    (hit.cursor.resolve `later.sharedTerm).toOption.isNone).getD false

#guard database.any fun db =>
  (db.atEdition (exampleLaw.key `later) .enactedinitial).toOption.isNone

-- In both subsequent editions the citation identifies the genuine selected
-- origin, independently of the fact that its model identity is shared.
#guard [Edition.amendedmiddle,.amendedcurrent].all fun e => (show Option Bool from do
  let db ← database
  let earlier ← (db.atEdition (exampleLaw.key `earlier) e).toOption
  let later ← (db.atEdition (exampleLaw.key `later) e).toOption
  let hit ← (query earlier `earlier.aliasValue).toOption
  let target ← (query later `later.termValue).toOption
  let origin ← (hit.cursor.resolve `later.sharedTerm).toOption
  return earlier.record.site.source.quotation == "earlier." &&
    origin.targetKey == exampleLaw.key `later &&
    origin.target.record.site == later.record.site &&
    origin.origin.id == target.id &&
    (← hit.cursor.bound.toOption).identity == some shared &&
    (← origin.origin.bound.toOption).identity == (← target.cursor.bound.toOption).identity &&
    (← target.cursor.bound.toOption).identity == some shared).getD false

-- Future/retired source declarations and same-spelling citing nodes are
-- distinct from active citation evidence. Ordinary model values are equal
-- with and without the optional provenance on every selected edition.
#guard editions.all fun e => (show Option Bool from do
  let db ← database
  let s ← (db.atEdition (retiredFixture.key `useOld) e).toOption
  let hit ← (query s `useOld.sharedOffice).toOption
  let [withOrigin] ← hit.cursor.semanticPayloadsWithOrigin.toOption | none
  let [ordinary] ← hit.cursor.semanticPayloads.toOption | none
  guard (withOrigin.value == ordinary && ordinary.identity == some ⟨"fixture.retired.office"⟩)
  let [aliasStep,atom] := withOrigin.steps | none
  guard (aliasStep.owner == retiredFixture.key `useOld && aliasStep.kind == .unchangedAlias &&
    aliasStep.targetOwner == some (retiredFixture.key `old) && atom.owner == retiredFixture.key `old &&
    atom.kind == .atom && aliasStep.evidence.isNone)
  if e == .amendedcurrent then
    guard (atom.evidence.isNone && (db.atEdition (retiredFixture.key `old) e).toOption.isNone)
  else
    let origin ← (db.atEdition (retiredFixture.key `old) e).toOption
    let source ← (query origin `old.former).toOption
    guard (atom.evidence == some (evidence source) && atom.evidence.map (·.site.identity) != some s.record.site.identity)
  let reader ← db.modelWithOrigin
  guard ((reader (retiredFixture.key `useOld) e `missingAlias).toOption.isNone)
  return true).getD false

#guard editions.all fun e => (show Option Bool from do
  let db ← database
  let s ← (db.atEdition (exampleLaw.key `earlier) e).toOption
  let hit ← (query s `earlier.aliasValue).toOption
  let [resolved] ← hit.cursor.semanticPayloadsWithOrigin.toOption | none
  let [ordinary] ← hit.cursor.semanticPayloads.toOption | none
  guard (resolved.value == ordinary)
  let [_,atom] := resolved.steps | none
  guard (atom.owner == exampleLaw.key `later)
  if e == .enactedinitial then guard atom.evidence.isNone
  else
    let t ← (db.atEdition (exampleLaw.key `later) e).toOption
    let cited ← (query t `later.termValue).toOption
    guard (atom.evidence == some (evidence cited))
  return true).getD false

-- A reviewed retired definition has logical provenance but no invented
-- current target position. A wrong owner cannot be inferred from spelling.
#guard (show Option Bool from do
  let db ← database
  let s ← (db.atEdition (retiredFixture.key `useOld) .amendedcurrent).toOption
  let hit ← (query s `useOld.sharedOffice).toOption
  let row ← (CnLawNormVerify.ReviewSyntaxFacts.reviewRow s).toOption
  let bundle ← (row.getObjVal? "grammarReview").toOption
  let facts ← (bundle.getObjVal? "facts").toOption
  let rows ← facts.getArr?.toOption
  let [origin] := rows.toList.filter (fun f => (f.getObjValAs? String "kind").toOption == some "definitionOrigin" && (f.getObjValAs? Nat "nodeId").toOption == some hit.id) | none
  let steps ← (origin.getObjVal? "definitionTrace").toOption
  let rows ← steps.getArr?.toOption
  let [_,atom] := rows.toList | none
  return (atom.getObjValAs? String "owner").toOption == some (retiredFixture.key `old).key &&
    (atom.getObjVal? "selectedEvidence").toOption == some Lean.Json.null).getD false
