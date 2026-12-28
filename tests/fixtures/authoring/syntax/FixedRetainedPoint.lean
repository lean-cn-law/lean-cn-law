import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry
import CnLaw.Kernel.Syntax.Source.FixedRetained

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

#guard (fixedClause.queryAtDay 20030329).any fun q =>
  q.reading.source.provision.edition == "2003-03-29"
#guard (fixedClause.queryAt .amended2004).isNone
#guard fixedClause.supportedEditions.get == [.enacted2000, .amended2003]
#guard (fixedClause.archive ()).length == 2
-- A single printing and the explicitly forced archive share exact source keys,
-- text and structure; the archive is not required to get the point view.
#guard (actual.reviewProjectionAt .amended2003).sentences.map (fun row => (row.key, row.source, row.tree.tokens)) ==
  (actual.reviewProjection.get.sentences.filter (·.source.provision.edition == "2003-03-29")).map
      (fun row => (row.key, row.source, row.tree.tokens))
#guard (actual.reviewProjectionAt .amended2004).sentences.isEmpty
#guard actual.projectedModelCoverage.get.isEmpty

-- The same typed metadata reader accepts the genuine old direct value and
-- explicitly forces the new compiler-owned archive without guessing names.
private def legacyProjection : ArticleProjection := actual.reviewProjection.get
open Lean in
run_cmd do
  Lean.Elab.Command.liftTermElabM do
    let legacy ← projectionValueExpr ``legacyProjection
    let deferred ← projectionValueExpr ``actual.reviewProjection
    unless legacy.isConstOf ``legacyProjection && deferred.isAppOf ``Thunk.get do
      throwError "Projection metadata reader did not distinguish the actual legacy and deferred types"

-- The proved constant projection is definitionally the authored value; it
-- keeps the original model's exact selected reading and all existence gates.
example : (fixedClause.modelAtKnown .enacted2000).expected = fixedClause.model.expected := rfl
example : (fixedClause.modelAtKnown .amended2003).expected = fixedClause.model.expected := rfl
example : fixedClause.modelAtKnown .amended2003 =
    (fixedClause.modelAt .amended2003).get (by decide +kernel) :=
  RetainedSource.constantModelKnown_eq_selected _ _ _ _ _ _

#guard (fixedClause.modelAtKnown .enacted2000).reading.source.provision.edition == "2000-01-01"
#guard (fixedClause.modelAtKnown .amended2003).reading.source.provision.edition == "2003-03-29"
#guard (fixedClause.modelAt .amended2004).isNone
#guard RetainedSource.fixedAuditCoverage fixedClause.queryScope
  fixedClause.modelAt fixedClause.reviewComponentsAt
#guard !(RetainedSource.fixedAuditCoverage fixedClause.queryScope
  fixedClause.modelAt (fun _ => none : Edition → Option (List (SourceComponent ReviewTypeBinding))))
#guard !(RetainedSource.fixedAuditCoverage fixedClause.queryScope
  fixedClause.modelAt (fun _ => some ([] : List (SourceComponent ReviewTypeBinding))))
open Lean in
run_cmd do
  let some value := (← getConstInfo ``fixedClause.queryAt).value? |
    throwError "no generated fixed point query"
  unless value.isAppOf ``RetainedSource.declaredQueryAt? do
    throwError "fixed point query bypasses the common selected-source reader"
  unless !value.getUsedConstants.contains ``Versioned.ruleAt? do
    throwError "point query still materializes the legacy rule list"
  let env ← getEnv
  if env.contains (Name.mkStr `FixedRetainedPointFixture "fixedClauseHistory") then
    throwError "the compact route generated a historical Versioned declaration"

end FixedRetainedPointFixture
