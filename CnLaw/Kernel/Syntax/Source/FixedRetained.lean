import CnLaw.Kernel.Syntax.Source.Article

/-! Fixed retained sources are the constant-tree special case of the existing
selected-source reader. No historical tree or model list is constructed. -/
namespace CnLaw.Syntax

open CnLaw.LegalModel

/-- Keep one actual source tree and the entire typed base reading. A point
reader may select only an edition registered in the same checked scope;
the source's printed address/text and all other reading fields are retained.
A repeated edition domain is ambiguous, not silently de-duplicated. -/
def RetainedSource.fromFixedModel {Edition Value : Type} {Component : Type u}
    [DecidableEq Edition] [Hashable Edition]
    (scope : CnLaw.Edition.QueryScope Edition Time)
    (base : LegalModel Value) (tree : ClauseTree Component) :
    RetainedSource Edition Component Value :=
  let article := base.provision.article
  let paragraph := base.provision.paragraph
  let valid := decide scope.ordinals.editions.Nodup &&
    tree.checkedSourceQuotation? article paragraph == some base.quotation
  ⟨fun edition => do
    let true := valid && scope.ordinals.contains edition | none
    let some (reference : CnLaw.Edition.Reference) := scope.lookup.referenceFor? edition | none
    let true := base.provision.law == .registered reference.instrument | none
    let source := CnLaw.LawSource.SourceText.inEdition reference article paragraph base.quotation
    return (some tree, { base.reading with source := source }),
    fun _ _ => some base.expected⟩

/-- Review the actual selected model through the original checked mapping and
its adapter. No alternative text or model is supplied by the review caller. -/
def RetainedSource.fixedReviewAt? {Edition Value : Type} {Component : Type u}
    [DecidableEq Edition] [Hashable Edition]
    (scope : CnLaw.Edition.QueryScope Edition Time)
    (source : RetainedSource Edition Component Value)
    {base : LegalModel Value}
    (mapping : OrderedSourceMapping base Component)
    (adapt : List (SourceComponent Component) → CnLaw.LawSource.SourceText → List (SourceComponent Component))
    (edition : Edition) : Option (List (SourceComponent Component)) :=
  match RetainedSource.declaredModelAt? scope source edition with
  | none => none
  | some selected =>
    let components := adapt mapping.components selected.reading.source
    if components.all (fun c => !c.text.isEmpty) &&
      String.join (components.map SourceComponent.text) == selected.quotation
    then some components else none

/-- Full coverage is an explicit audit of the declared scope, not part of
ordinary query construction. Every retained printing must supply its own
model and exact typed review; omitted or ambiguous sources fail. -/
def RetainedSource.fixedAuditCoverage {Edition Value : Type} {Component : Type u}
    [DecidableEq Edition] [Hashable Edition]
    (scope : CnLaw.Edition.QueryScope Edition Time)
    (modelAt : Edition → Option (LegalModel Value))
    (reviewAt : Edition → Option (List (SourceComponent Component))) : Bool :=
  !scope.ordinals.editions.isEmpty && decide scope.ordinals.editions.Nodup &&
    scope.ordinals.editions.all (fun edition =>
      match modelAt edition, reviewAt edition with
      | some model, some components =>
        components.all (fun c => !c.text.isEmpty) &&
          String.join (components.map SourceComponent.text) == model.quotation
      | _, _ => false)

end CnLaw.Syntax
