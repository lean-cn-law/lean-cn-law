import CnLaw.Kernel.Syntax.Article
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

private def editions := [Edition.enactedinitial,.amendedmiddle,.amendedcurrent]
private def shared : ObjectId := ⟨"shared"⟩

private def pin (key : ProvisionId) (e : Edition) : Option Site := do
  let ref ← editionFamily.reference? e
  let (p,n,text) ←
    if key == exampleLaw.key `earlier then some ("2",2,"earlier.")
    else if key == exampleLaw.key `later && e != .enactedinitial then some ("1",1,"later.")
    else none
  return ⟨key,⟨"fixture","alias-availability-digest",7,[n]⟩,.paragraph p,
    LawSource.SourceText.inEdition ref 7 p text⟩

private def database := (registry editionFamily.reference? (fun key ref => do
  let e ← editions.find? (fun e => editionFamily.reference? e == some ref)
  pin key e) pin [exampleLaw]).toOption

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
