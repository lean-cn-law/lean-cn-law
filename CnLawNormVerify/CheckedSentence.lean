import CnLawNormVerify.ArticleAlignment
import CnLawNormVerify.Adapter

/-! The exact reviewed model and one complete comparison are both necessary.
All field mutations are performed on the independent snapshot. -/
namespace CnLawNormVerify.CheckedSentence
open CnLaw CnLawNormVerify.ArticleAlignment

/-- A sentence with coordinated predicates needs each declared modality exactly
once. Preserve even unsupported sentences from the selected edition. -/
def compareModalities (snapshot : Snapshot) (articles : List CompiledArticle)
    (payloads : List CompiledModality) (projection : Syntax.ArticleProjection) (edition : String)
    (project : Lean.Name → Syntax.SentenceProjection → NKind → Option Norm)
    (requirements : List (List Lean.Name × NKind × Bool)) :=
  let effects := requirements.filterMap fun (names, expectedKind, valid) => do
    let first :: _ := names | none
    let rows := payloads.filter (·.sentence == first.getPrefix)
    guard (valid && rows.length == names.length && names.eraseDups == names &&
      names.all (fun name => (rows.filter (·.declaration == name)).length == 1) &&
      rows.all (·.effect == expectedKind))
    rows.head?
  let comparisons := comparePayloads snapshot articles effects project
  let expected := projection.sentences.filter (·.source.provision.edition == edition)
  expected.map fun sentence =>
    let answer := match comparisons.filter (·.1 == sentence.source) with
      | [(_, result)] => result
      | _ => .unavailable
    (sentence.source, answer)

/-- Specialize the checked reader at its discovered list index. The comparison
also requires definitional equality with the independently selected edition. -/
def selectRetained {α β : Type} {editions : List α}
    (reader : CnLaw.Edition.Selection editions → CnLaw.LegalModel β) (index : Nat)
    (valid : index < editions.attach.length := by decide) :=
  reader editions.attach[index]

/-- A relocated sentence can be absent before insertion. Require the
compiled reader to succeed at this exact position in the article window. -/
def selectPrinted {α β : Type} (reader : α → Option (LegalModel β))
    (editions : List α) (index : Nat) (valid : index < editions.length := by decide)
    (existsAt : (reader editions[index]).isSome := by decide +kernel) :=
  (reader editions[index]).get existsAt

def evidence (source : LawSource.SourceText) (snapshot : Snapshot)
    (results : List (LawSource.SourceText × Result)) : List RecordEvidence := Id.run do
  let [(_, .agrees)] := results.filter (·.1 == source) | return []
  let [row] := quotationEvidence source snapshot | return []
  return [{ row with aspect := .typedSentence }]

def regressions {α : Type} (model : LegalModel α) (snapshot : Snapshot)
    (verify : LawSource.SourceText → Snapshot → List RecordEvidence) : List Bool :=
  let check := fun (base : Snapshot) => (verify model.reading.source base).length == 1
  let edit := fun (change : Norm → Norm) =>
    { snapshot with items := snapshot.items.map fun item =>
        if item.loc.sec.articleId == model.provision.article && item.loc.path == model.provision.paragraph
        then { item with rules := item.rules.map fun r =>
          if r.quote == model.quotation then change r else r }
        else item }
  [check snapshot, !check { snapshot with items := [] },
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
