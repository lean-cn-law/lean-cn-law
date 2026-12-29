import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry
import CnLaw.Kernel.Syntax.Source.FixedRetained
import CnLaw.Kernel.Syntax.Tree.Static
import CnLaw.Kernel.Syntax.Reference.Interpretations

open CnLaw CnLaw.Syntax CnLaw.LegalModel

edition_family for registered "fixed-retained-fixture" titled "Fixture" where
  enacted ("2000-01-01", 20000101)
  amended ("2003-03-29", 20030329)
  amended ("2004-03-14", 20040314)

namespace FixedRetainedPointFixture

private def base : LegalModel Nat :=
  ⟨{ source := editionFamily.source .enacted2000 1 "1" "same",
      methods := [.literal], conclusion := "fixture", scopeNote := "scope",
      assumptions := ["assumption"], externalFacts := ["fact"],
      supporting := [⟨editionFamily.source .enacted2000 2 "1" "support",
        .relatedProvision, "support reason"⟩] }, 7⟩

private def tree := ClauseTree.writtenToken .NOUN "same"
private def editions : List Edition := [.enacted2000, .amended2003]
private def scope := CnLaw.Edition.QueryScope.from articlePreparedWindows editions
private def source := RetainedSource.fromFixedModel scope base tree
private def reader := RetainedSource.declaredModelAt? scope source
private def old := Versioned.fromEditions editionFamily id
  [Versioned.EditionCase.fromModel editions base]

#guard editions.all fun e =>
  (reader e).map (·.reading.source) == (old.ruleAt? e).map (·.reading.source)
#guard editions.all fun e =>
  (reader e).map (·.expected) == (old.ruleAt? e).map (·.expected)
#guard (reader .amended2003).any fun m =>
  m.reading.assumptions == ["assumption"] && m.reading.externalFacts == ["fact"] &&
  m.reading.supporting.map (·.source.quotation) == ["support"] &&
  m.reading.supporting.map (·.source.provision.edition) == ["2000-01-01"]
#guard (reader .amended2004).isNone

-- Point citation selection preserves law, exact edition and fixed-source evidence.
private def field : ClauseField Nat Nat := ⟨`value, id⟩
private def citing := editionFamily.source .amended2003 2 "1" "citing"
private def selectedTargets := citationTargetsAt articlePreparedWindows reader
#guard (selectedTargets citing .sameEdition).map (·.provision.edition) == ["2003-03-29"]
#guard (field.resolve? citing .sameEdition (selectedTargets citing .sameEdition)).any (·.value == 7)
#guard (field.resolve? citing (.fixed base.reading.source)
    (selectedTargets citing (.fixed base.reading.source))).any (·.target == base.reading.source)
#guard (field.resolve? citing (.fixed { base.reading.source with quotation := "wrong" })
    (selectedTargets citing (.fixed { base.reading.source with quotation := "wrong" }))).isNone
#guard (selectedTargets (editionFamily.source .amended2004 2 "1" "citing") .sameEdition).isEmpty
#guard (selectedTargets { citing with provision := { citing.provision with law := .registered "other" } }
    .sameEdition).isEmpty

private def wrongText := RetainedSource.fromFixedModel scope
  { base with reading := { base.reading with source := { base.reading.source with quotation := "other" } } } tree
#guard (RetainedSource.declaredModelAt? scope wrongText .enacted2000).isNone

private def wrongLaw := RetainedSource.fromFixedModel scope
  { base with reading := { base.reading with source := { base.reading.source with provision :=
      { base.provision with law := .registered "other" } } } } tree
#guard (RetainedSource.declaredModelAt? scope wrongLaw .enacted2000).isNone

private def duplicate := CnLaw.Edition.QueryScope.from articlePreparedWindows
  [.enacted2000, .enacted2000]
#guard (RetainedSource.declaredModelAt? duplicate
  (RetainedSource.fromFixedModel duplicate base tree) .enacted2000).isNone

private def index := articlePreparedWindows.windowIndex editions
#guard (index.queryAtDay? reader 20030329).any fun m => m.provision.edition == "2003-03-29"
#guard (index.queryAtDay? reader 20040314).isNone
private def duplicateIndex := articlePreparedWindows.windowIndex
  [.enacted2000, .enacted2000]
#guard (duplicateIndex.queryAtDay? reader 20000101).isNone

-- Exercise the compact fixed compiler route. No historical alias projection
-- is generated; the archive is realized only when explicitly called.
formalized_article actual retained_from .enacted2000 through .amended2003 where
  | S fixedClause source 1 "1"
    | NOUN "same" => model fixtureValue : CnLaw.Objects.ObjectId := ⟨"fixture.same"⟩ => { explanation := "Fixture." }
    | PUNCT "。"

-- The generated author declaration is compact static data. The same
-- point reader serves every legal edition, including absent editions.
open CnLaw.Syntax.Static
private def actualKey := CnLaw.Syntax.Static.Article.key actual `fixedClause
private def pin (e : Edition) : Option Site := do
  let ref ← editionFamily.reference? e
  return ⟨actualKey, ⟨"fixed-retained-fixture","fixed-retained-proof",1,[1]⟩,
    .paragraph "1", LawSource.SourceText.inEdition ref 1 "1" "same。"⟩
private def archive := CnLaw.Syntax.Static.registry editionFamily.reference?
  (fun key ref => if key == actualKey then
    editions.findSome? (fun e => if editionFamily.reference? e == some ref then pin e else none)
    else none)
  (fun key e => if key == actualKey then pin e else none) [actual]

private def actualPoint (day : Nat) : Option Site := do
  let db ← archive.toOption
  let selected ← (CnLaw.Syntax.Static.selectAt db actualKey index (.date day)).toOption
  return selected.record.site

#guard (actualPoint 20030329).any (fun s => s.source.provision.edition == "2003-03-29")
#guard (actualPoint 20040314).isNone
private def selectedSnapshot (e : Edition) : Option (Site × List String) := do
  let db ← archive.toOption
  let selected ← (db.atEdition actualKey e).toOption
  return (selected.record.site, selected.record.tree.rows.filterMap fun row =>
    match row.shape with | .token t => some t | .branch _ => none)
#guard (editionFamily.reference? .amended2004).isSome
#guard (selectedSnapshot .amended2004).isNone
#guard ([.enacted2000, .amended2003, .amended2004].filter (fun e => (selectedSnapshot e).isSome)) == editions

-- Bulk realization is an explicit request using the same point selection.
private def archiveSnapshot := editions.filterMap selectedSnapshot
#guard archiveSnapshot.length == 2
#guard ((selectedSnapshot .amended2003).toList) ==
  archiveSnapshot.filter (fun row => row.1.source.provision.edition == "2003-03-29")
#guard (selectedSnapshot .amended2003).any (fun row => some row.1 == pin .amended2003 && row.2 == ["same","。"])
#guard actual.sentences.length == 1
-- One shared live structural cut plus the explicit absence boundary.
#guard (actual.sentences.head?.bind fun s => (actual.plan s).toOption).any fun changes =>
  changes.size == 2 &&
  (changes.segmentAt .enacted2000).toOption.map Prod.fst == some 0 &&
  (changes.segmentAt .amended2003).toOption.map Prod.fst == some 0 &&
  (match changes.segmentAt .amended2004 with | .error .absent => true | _ => false)

private def actualField (e : Edition) : Option (List SourcePayloadBinding) := do
  let db ← archive.toOption
  let selected ← (db.atEdition actualKey e).toOption
  (CnLaw.Syntax.Static.read selected `fixedClause.fixtureValue .value).toOption.bind id
#guard editions.all fun e => (actualField e).any fun xs =>
  xs.any fun x => x.identity == some ⟨"fixture.same"⟩
#guard (actualField .amended2004).isNone

-- The metadata adapter distinguishes direct and deferred values, independently
-- of the static author compiler (which emits neither projection).
private def legacyProjection : ArticleProjection := ⟨[]⟩
private def deferredProjection : Thunk ArticleProjection := Thunk.mk fun _ => legacyProjection
open Lean in
run_cmd do
  Lean.Elab.Command.liftTermElabM do
    let legacy ← CnLaw.Syntax.projectionValueExpr ``legacyProjection
    let deferred ← CnLaw.Syntax.projectionValueExpr ``deferredProjection
    unless legacy.isConstOf ``legacyProjection && deferred.isAppOf ``Thunk.get do
      throwError "Projection metadata reader did not distinguish direct and deferred values"

-- The general retained-source proof still ensures a known constant's exact
-- reading and existence gate; no per-sentence generated function is needed.
private def known (e : Edition) (ready : (reader e).isSome = true) : LegalModel Nat :=
  RetainedSource.constantModelKnown scope source e base.expected (fun _ => rfl) ready

example : (known .enacted2000 (by decide +kernel)).expected = base.expected := rfl
example : (known .amended2003 (by decide +kernel)).expected = base.expected := rfl
example (ready : (reader .amended2003).isSome = true) :
    known .amended2003 ready = (reader .amended2003).get ready :=
  RetainedSource.constantModelKnown_eq_selected _ _ _ _ _ _

#guard (known .enacted2000 (by decide +kernel)).reading.source.provision.edition == "2000-01-01"
#guard (known .amended2003 (by decide +kernel)).reading.source.provision.edition == "2003-03-29"
#guard (reader .amended2004).isNone

private def reviews (e : Edition) : Option (List (SourceComponent Nat)) := do
  let m ← reader e
  return [{ text := m.quotation, category := "NOUN", explanation := "fixture", value := m.expected }]
#guard RetainedSource.fixedAuditCoverage scope reader reviews
#guard !(RetainedSource.fixedAuditCoverage scope reader
  (fun _ => none : Edition → Option (List (SourceComponent Nat))))
#guard !(RetainedSource.fixedAuditCoverage scope reader
  (fun _ => some ([] : List (SourceComponent Nat))))

private def actualAudit : Bool := Id.run do
  let .ok db := archive | return false
  let claims := editions.filterMap fun e => (editionFamily.reference? e).map (Edition.WindowLookup.unique e)
  return (CnLaw.Syntax.Static.audit db actualKey claims).isOk &&
    !(CnLaw.Syntax.Static.audit db actualKey []).isOk &&
    !(CnLaw.Syntax.Static.audit {db with corpus := fun _ _ => none} actualKey claims).isOk
#guard actualAudit

-- The point query delegates to one generic selector; no generated model reader,
-- review projection, or historical version declaration is emitted.
open Lean in
run_cmd do
  let some value := (← getConstInfo ``actualPoint).value? |
    throwError "no selected point query"
  unless value.getUsedConstants.contains ``CnLaw.Syntax.Static.selectAt do
    throwError "fixed point query bypasses the common selected-source reader"
  unless !value.getUsedConstants.contains ``Versioned.ruleAt? do
    throwError "point query still materializes the legacy rule list"
  let env ← getEnv
  for name in [`fixedClauseHistory, `fixedClause.modelAt, `fixedClause.modelAtKnown,
      `fixedClause.queryAt, `fixedClause.archive, `actual.reviewProjection] do
    if env.contains (Name.append `FixedRetainedPointFixture name) then
      throwError "static compiler emitted retired declaration {name}"

end FixedRetainedPointFixture
