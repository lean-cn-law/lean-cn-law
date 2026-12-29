import CnLawNormVerify.ArticleAlignment
import CnLawNormVerify.Adapter

/-! Mutate the independent extraction only. The checked legal record
and its projection are constructed once and reused for every mutation. -/
namespace CnLawNormVerify.CheckedSentence
open CnLaw CnLaw.Syntax.Static CnLawNormVerify.ArticleAlignment

variable {E : Type} [DecidableEq E]

/-- A test module registers a production article and an independent
review. The discovery driver checks that the first argument is the
tagged article constant, then verifies both against the same selection. -/
structure Binding (E : Type) where
  article : Article E Label Bindings
  review : Review E

def Binding.source (b : Binding E) := b.review.site.source

/-- Inventory reports the contract tested, independently of how many
national records actually agree. A discrepancy earns no typed coverage. -/
def Binding.describe (b : Binding E) : Option (Lean.Name × String × LawSource.SourceText × String) :=
  letI := b.article.domain.equal
  match b.review.check b.article with
  | .error _ => none
  | .ok _ =>
    let contract := match b.review.scope with
      | .sentence => "typedSentence"
      | .enumeration _ => "enumeration"
      | .discrepancy .. => "discrepancy"
    some (b.article.symbols ++ b.review.owner, b.review.site.identity.key, b.source, contract)

private def matchesScope (scope : ComparisonScope) (source : LawSource.SourceText) (expected : Norm)
    (snapshot : Snapshot) : Option RecordEvidence := do
  let target := match scope with
    | .sentence => expected
    | .enumeration k => { expected with kind := k }
    | .discrepancy k actor => { expected with kind := k, who := actor }
  guard (compareRecord snapshot source target == .agrees)
  let [row] := quotationEvidence source snapshot | none
  guard (row.record == target)
  match scope with
  | .sentence => return { row with aspect := .typedSentence }
  | .enumeration _ => return { row with aspect := .enumeration }
  | .discrepancy _ _ =>
    guard (target != expected)
    return row

def verdict (binding : Binding E) (snapshot : Snapshot) : Result :=
  match binding.review.check binding.article with
  | .error _ => .unavailable
  | .ok expected => compareRecord snapshot binding.source expected

def checkedEvidence (binding : Binding E)
    (snapshot : Snapshot) : List RecordEvidence :=
  match binding.review.check binding.article with
  | .error _ => []
  | .ok expected =>
    match binding.review.scope with
    | .discrepancy .. => []
    | scope => (matchesScope scope binding.source expected snapshot).toList

def regressions (binding : Binding E)
    (snapshot : Snapshot) : List Bool := Id.run do
  let .ok expected := binding.review.check binding.article | return [false]
  let source := binding.source
  let check := fun (base : Snapshot) => (matchesScope binding.review.scope source expected base).isSome
  let edit := fun (change : Norm → Norm) =>
    { snapshot with items := snapshot.items.map fun item =>
        if item.loc.sec.articleId == source.provision.article && item.loc.path == source.provision.paragraph
        then { item with rules := item.rules.map fun r =>
          if r.quote == source.quotation then change r else r }
        else item }
  return [check snapshot, !check { snapshot with items := snapshot.items ++ snapshot.items }, !check { snapshot with items := [] },
    !check { snapshot with edition := "" },
    !check (edit fun r => { r with quote := r.quote ++ "。" }),
    !check (edit fun r => { r with who := "" }),
    !check (edit fun r => { r with what := "" }),
    !check (edit fun r => { r with kind := if r.kind == .power then .duty else .power }),
    !check (edit fun r => { r with cond := ["额外条件"] }),
    !check (edit fun r => { r with exc := ["额外例外"] }),
    !check (edit fun r => { r with scope := "额外限制" }),
    !check (edit fun r => { r with amt := "额外数量" }),
    !check (edit fun r => { r with «when» := "额外时点" })]

end CnLawNormVerify.CheckedSentence
