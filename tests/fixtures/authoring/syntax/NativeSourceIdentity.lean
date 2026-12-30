import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry
import CnLaw.Kernel.Syntax.Tree.Static

/-! Synthetic same-wording sources. The independent pins distinguish their
provision addresses; both references are explicit source edges. -/
namespace NativeSourceIdentity
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects

edition_family for registered "native-source-identity" titled "Same wording, distinct actual provisions" where
  enacted ("initial",20260101)

formalized_article fixture retained_from .enactedinitial where
  | S earlier source 1 "1"
    | NOUN "person" .nsubj => model actor1 : ObjectId := ⟨"fixture.firstPerson"⟩ => { explanation := "First actual participant." }
    | VERB as firstAnchor export_term firstActionTerm use_term later.secondActionTerm
      | VERB "acts" => model act1 : ObjectId := ⟨"fixture.act"⟩ => { explanation := "First actual occurrence." }
      , { description := "First source, actual first paragraph." }
  | S later source 1 "2"
    | NOUN "person" .nsubj => model actor2 : ObjectId := ⟨"fixture.secondPerson"⟩ => { explanation := "Second actual participant." }
    | VERB as secondAnchor export_term secondActionTerm use_term earlier.firstActionTerm
      | VERB "acts" => model act2 : ObjectId := ⟨"fixture.act"⟩ => { explanation := "Second actual occurrence." }
      , { description := "Second source, actual second paragraph." }

private def firstKey := fixture.key `earlier
private def secondKey := fixture.key `later

private def pin (key : ProvisionId) (e : Edition) : Option Site := do
  let ref ← editionFamily.reference? e
  let paragraph : Nat ← if key == firstKey then some 1 else if key == secondKey then some 2 else none
  return ⟨key,⟨"fixture","fixture-digest",1,[paragraph]⟩,.paragraph (toString paragraph),
    LawSource.SourceText.inEdition ref 1 (toString paragraph) "personacts"⟩

private def registry? : Option (Registry Edition) :=
  (registry editionFamily.reference? (fun key r =>
    if editionFamily.reference? .enactedinitial == some r then pin key .enactedinitial else none)
    pin [fixture]).toOption

private def rejected (result : Except Failure α) (why : Failure) : Bool :=
  match result with
  | .error actual => actual == why
  | .ok _ => false

-- Native selection validates the independent full provision/site/program; a
-- query is indexed by that selection. Misbound data is rejected before a
-- query can be evaluated (the retired query called this invalidScope).
#guard (show Option Bool from do
  let db ← registry?
  let first ← (db.atEdition firstKey .enactedinitial).toOption
  let second ← (db.atEdition secondKey .enactedinitial).toOption
  let a ← (query first `earlier.act1).toOption
  let b ← (query second `later.act2).toOption
  let firstActor ← (query first `earlier.actor1).toOption
  let secondActor ← (query second `later.actor2).toOption
  let ev1 ← (read first `earlier.act1 .source).toOption
  let ev2 ← (read second `later.act2 .source).toOption
  let wrongFirst : Registry Edition := {db with record := fun key e =>
    if key == firstKey then (Except.ok second.record) else db.record key e}
  let wrongSecond : Registry Edition := {db with record := fun key e =>
    if key == secondKey then (Except.ok first.record) else db.record key e}
  return first.record.site.source.quotation == second.record.site.source.quotation &&
    first.record.site.source.provision != second.record.site.source.provision &&
    ev1.site == first.record.site && ev2.site == second.record.site &&
    ev1 == evidence a && ev2 == evidence b &&
    a.cursor.identity == some ⟨"fixture.act"⟩ &&
    b.cursor.identity == a.cursor.identity &&
    firstActor.cursor.identity == some ⟨"fixture.firstPerson"⟩ &&
    secondActor.cursor.identity == some ⟨"fixture.secondPerson"⟩ &&
    validate first first.record.site first.record.tree.rows &&
    validate second second.record.site second.record.tree.rows &&
    !validate first second.record.site first.record.tree.rows &&
    !validate second first.record.site second.record.tree.rows &&
    !validate first first.record.site second.record.tree.rows &&
    !validate second second.record.site first.record.tree.rows &&
    rejected (wrongFirst.atEdition firstKey .enactedinitial) .wrongSource &&
    rejected (wrongSecond.atEdition secondKey .enactedinitial) .wrongSource).getD false

-- An actual reference chain retains both independently selected endpoints.
-- Equal wording and equal action identity do not authorize a different
-- origin, a foreign target record, or a lexical node without a citation.
#guard (show Option Bool from do
  let db ← registry?
  let first ← (db.atEdition firstKey .enactedinitial).toOption
  let second ← (db.atEdition secondKey .enactedinitial).toOption
  let a ← (query first `earlier.firstAnchor).toOption
  let b ← (query second `later.secondAnchor).toOption
  let firstWord ← (query first `earlier.act1).toOption
  let link ← (a.cursor.resolve `later.secondActionTerm).toOption
  let back ← (link.origin.resolve `earlier.firstActionTerm).toOption
  let chained ← (back.origin.resolve `later.secondActionTerm).toOption
  let wrong : Registry Edition := {db with record := fun key e =>
    if key == secondKey then (Except.ok first.record) else db.record key e}
  return link.targetKey == secondKey && link.target.record.site == second.record.site &&
    link.origin.id == b.id && link.origin.spelling == "acts" &&
    back.targetKey == firstKey && back.target.record.site == first.record.site &&
    back.origin.id == a.id && chained.targetKey == secondKey &&
    chained.target.record.site == second.record.site && chained.origin.id == b.id &&
    rejected (a.cursor.resolve `earlier.firstActionTerm) .wrongSource &&
    rejected (firstWord.cursor.resolve `later.secondActionTerm) .wrongSource &&
    rejected (a.cursor.resolveIn `later.secondActionTerm wrong (.unique first.edition first.ref)) .wrongSource &&
    !validate first second.record.site first.record.tree.rows &&
    !validate second first.record.site second.record.tree.rows).getD false

-- Arbitrary external data cannot be validated against a foreign provision,
-- regardless of its wording or its annotations. This is the native
-- source-bound rejection counterpart of evaluate_wrongProvision.
example {E Grammar Value : Type} [DecidableEq Grammar] [DecidableEq Value]
    {archive : Archive E Grammar Value} {key : ProvisionId}
    (s : Selected archive key) (foreignSite : Site) (rows : Program Grammar Value)
    (bad : foreignSite ≠ s.record.site) : validate s foreignSite rows = false := by
  simp [validate,bad]

#print axioms CnLaw.Syntax.Static.Selected.corpus_exact
#print axioms CnLaw.Syntax.Static.Reference.exact
#print axioms CnLaw.Syntax.Static.validate_exact

end NativeSourceIdentity
