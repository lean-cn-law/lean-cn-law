import CnLawNormVerify.ArticleAlignment
import CnLawNormVerify.Adapter

/-! Mutate the independent extraction only. The checked legal record
and its projection are constructed once and reused for every mutation. -/
namespace CnLawNormVerify.CheckedSentence
open CnLaw CnLaw.Syntax.Static CnLawNormVerify.ArticleAlignment

variable {E : Type} [DecidableEq E]

private def evidence (source : LawSource.SourceText) (expected : Norm)
    (snapshot : Snapshot) : List RecordEvidence := Id.run do
  unless compareRecord snapshot source expected == .agrees do return []
  let [row] := quotationEvidence source snapshot | return []
  unless row.record == expected do return []
  return [{ row with aspect := .typedSentence }]

def checkedEvidence (article : Article E Label Bindings) (review : Review E)
    (snapshot : Snapshot) : List RecordEvidence :=
  match review.check article with
  | .error _ => []
  | .ok expected => evidence review.site.source expected snapshot

def regressions (article : Article E Label Bindings) (review : Review E)
    (snapshot : Snapshot) : List Bool := Id.run do
  let .ok expected := review.check article | return [false]
  let source := review.site.source
  let check := fun (base : Snapshot) => (evidence source expected base).length == 1
  let edit := fun (change : Norm → Norm) =>
    { snapshot with items := snapshot.items.map fun item =>
        if item.loc.sec.articleId == source.provision.article && item.loc.path == source.provision.paragraph
        then { item with rules := item.rules.map fun r =>
          if r.quote == source.quotation then change r else r }
        else item }
  return [check snapshot, !check { snapshot with items := [] },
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
