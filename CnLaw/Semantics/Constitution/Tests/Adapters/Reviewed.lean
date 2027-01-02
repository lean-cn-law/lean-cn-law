-- @audit-support
import CnLawNormVerify.CheckedSentence
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

open CnLaw.Semantics.Constitution.Tests.Sources

namespace CnLaw.Semantics.Constitution.Tests.Adapters
open CnLaw.Syntax.Static CnLawNormVerify CnLawNormVerify.ArticleAlignment

abbrev Author := Article Edition Label Bindings

/-- Keep the tagged article visible at the binding site. A failed registry
or an absent pin must fail Review.check even if the quotation agrees. -/
def reviewed2018 (articles : List Author) (article : Author) (owner : Lean.Name)
    (effects : List Lean.Name) (kind : NKind)
    (project : {db : Registry Edition} → {key : ProvisionId} → {s : Selected db key} →
      Cursor s → NKind → Option Norm) (scope : ComparisonScope := .sentence) : Review Edition :=
  let db : Registry Edition := match HistoricalCorpus.registryFor articles with
    | .ok database => database
    | .error issue => { reference := fun _ => none, corpus := fun _ _ => none,
                        record := fun _ _ => .error issue }
  let ref : CnLaw.Edition.Reference := ⟨"cn_01_001", "2018-03-11"⟩
  let key := article.key owner
  let site := (HistoricalCorpus.pin articles key .amended2018).getD ⟨key, ⟨"","",.body,[]⟩,.article,
    LawSource.SourceText.inEdition ref .body "" ""⟩
  ⟨db,.amended2018,ref,site,owner,effects,kind,(fun {_} root mode => project root mode),scope⟩

/-- Restrict an existing reviewed sentence to an actual proper source
aspect. The original whole-source projector still checks its grammatical
roles, while the aspect checks its independent typed local values. -/
def reviewedAspect (review : Review Edition) (anchors : List Lean.Name)
    (extracted : NKind)
    (checked : {db : Registry Edition} → {key : ProvisionId} → {s : Selected db key} →
      Cursor s → Bool) : Review Edition :=
  { review with
    scope := .enumerationAspect none review.site.source anchors extracted []
    project := fun {s} scope kind => do
      guard (checked scope)
      let root ← (query s review.owner).toOption
      review.project root.cursor kind }

/-- A typed independent aspect is bound to the actual named descendants
of this selected occurrence. No value outside its extent can contribute. -/
def checkedAspectValues {db : Registry Edition} {key : ProvisionId} {s : Selected db key}
    {A : Type} [DecidableEq A] (scope : Cursor s) (names : List Lean.Name)
    (read : Cursor s → Option A) (expected : List A) : Bool :=
  !expected.isEmpty && decide ((names.mapM fun name => do
    let hit ← (query s name).toOption
    guard (scope.node.start ≤ hit.id && hit.id ≤ scope.id)
    read hit.cursor) = some expected)

/-- Keep unreviewed sentences visible. A duplicate or misplaced assessment
does not make a claim about another source, even for identical wording. -/
def reviewedVerdicts (article : Author) (bindings : List (CheckedSentence.Binding Edition))
    (snapshot : Snapshot) : List Result :=
  ((HistoricalCorpus.indexed article .amended2018).getD []).map fun site =>
    match bindings.filter (fun b => b.review.site == site && b.article.symbols == article.symbols) with
    | [b] => CheckedSentence.verdict { b with article := article } snapshot
    | _ => .unavailable

end CnLaw.Semantics.Constitution.Tests.Adapters
