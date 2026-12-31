import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Tree.NominalEligibility
import CnLaw.Kernel.Syntax.Source.EditionRegistry

namespace NativeNominalQuantity
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.Quantitative

edition_family for registered "nominal-quantity-fixture" titled "Nominal quantity fixture" where
  enacted ("initial", 20260101)
  amended ("later", 20270101)

-- Synthetic data only: a different lower endpoint tests the common
-- source reader, not a date or phrase hardcoded for one constitution.
formalized_article testArticle retained_from .enactedinitial where
  | S rule source 1 "1"
    | NOUN .nsubj
      | NOUN "notice" => model notice : ObjectId := ⟨"fixture.notice"⟩
      | CCONJ "and"
      | NOUN .conj
        | DET "other" .det => model extent : CnLaw.Interpretation.EnumerationExtent := .nonExhaustive
        | NOUN "records" => model residual : ObjectId := ⟨"fixture.residual"⟩
    | VERB
      | AUX "must" .aux => model duty : NKind := .duty
      | VERB "use" => model use : ObjectId := ⟨"fixture.use"⟩
      | NOUN .obj
        | NOUN .nummod .any model minimum : NumericComparison true true := .ge
          | NOUN
            | NUM "three" .nummod => model three : Nat := 3
            | NOUN "kinds" => model countUnit : CnLaw.Quantitative.Unit := .count
          | CCONJ "or" .any
          | NOUN .conj
            | NUM "several" .nummod => model unspecified : IndefiniteCardinality := .unspecified
            | NOUN "kinds" => model secondUnit := rule.countUnit
        | NOUN "materials" => model material : ObjectId := ⟨"fixture.material"⟩

private def archive : Option (Registry Edition) := do
  let pin := fun (id : ProvisionId) (e : Edition) => do
    guard (id == testArticle.key `rule)
    let edition ← editionFamily.reference? e
    return (⟨id,⟨"fixture","nominal-quantity",1,[1]⟩,.paragraph "1",
      LawSource.SourceText.inEdition edition 1 "1" "noticeandotherrecordsmustusethreekindsorseveralkindsmaterials"⟩ : Site)
  (registry editionFamily.reference? (fun id r => do
    let e ← [.enactedinitial,.amendedlater].find? (fun e => editionFamily.reference? e == some r)
    pin id e) pin [testArticle]).toOption

private def check : Option Bool := do
  let db ← archive
  let selected ← (db.atEdition (testArticle.key `rule) .enactedinitial).toOption
  let verb ← (query selected `rule.use).toOption
  let group ← (query selected `rule.minimum).toOption
  let named ← (query selected `rule.notice).toOption
  let residual ← (query selected `rule.residual).toOption
  let frame ← (verb.cursor.predicateContentFor none).toOption
  let event : DatedOccurrenceKey Nat := ⟨⟨"fixture.event"⟩,20260101⟩
  let actual : ObjectId := ⟨"fixture.concreteRecord"⟩
  let q ← (frame.nominalQuantityDemand event actual).toOption
  let n ← (frame.nominalMemberDemand named.cursor event actual).toOption
  let r ← (frame.nominalMemberDemand residual.cursor event actual).toOption
  guard (q.key.occurrence == group.id && q.limit == 3 && q.unit == .count &&
    !n.residual && r.residual && n.membership != r.membership)
  let basis : Basis := ⟨actual.key,"count-kinds"⟩
  let sample := fun n => (⟨n,.count,basis,event.event.key⟩ : QuantitySample)
  let ask := fun rows => q.assess event.event.key basis rows
  guard (ask [(q.key,sample 2)] == .negated &&
    ask [(q.key,sample 3)] == .established && ask [(q.key,sample 8)] == .established &&
    ask [] == .undetermined && ask [(q.key,sample 3),(q.key,sample 8)] == .undetermined &&
    ask [({q.key with instanceId := {event with instant := 20260102}},sample 3)] == .undetermined &&
    (frame.nominalMemberDemand group.cursor event actual).toOption.isNone)
  let rows := selected.record.tree.rows.zipIdx.map fun (row,i) =>
    if i == group.id then {row with group := some .all} else row
  let tree ← certify rows
  guard (tree.index.text == selected.record.tree.index.text && !validate selected selected.record.site rows)
  let altered : Registry Edition :=
    { db with
      record := fun id e =>
        if id == selected.record.site.identity && e == .enactedinitial then
          .ok ⟨selected.record.site,tree⟩
        else db.record id e }
  let invalid ← (altered.atEdition (testArticle.key `rule) .enactedinitial).toOption
  let wrong ← (query invalid `rule.use).toOption
  let wrongFrame ← (wrong.cursor.predicateContentFor none).toOption
  guard ((wrongFrame.nominalQuantityDemand event actual).toOption.isNone)
  return true

#guard check == some true
/- The compiler's closed type vocabulary is untouched by widening the
syntax position. Both model shapes lower to the same typed payload and
unregistered / ambiguous types remain errors. -/
open Lean in
run_cmd do
  let env ← getEnv
  -- Use the actual authored parser, not hygienic macro-generated identifiers.
  let .ok phrase := Parser.runParserCategory env `articlePhraseExport
      "model minimum : NumericComparison true true := .ge" |
    throwError "registered phrase syntax rejected"
  let .ok leaf := Parser.runParserCategory env `term
      "model minimum : NumericComparison true true := .ge" |
    throwError "registered leaf syntax rejected"
  let `(articlePhraseExport| model $_:ident : $pt:term := $pv:term) := phrase |
    throwError "expected applied phrase type"
  let `(model $_:ident : $lt:term := $lv:term) := leaf |
    throwError "expected applied leaf type"
  let ctx : Closed.Context := {
    types := fun n => if n.eraseMacroScopes == `NumericComparison then [`CnLaw.NumericComparison] else []
    symbols := fun _ _ => [] }
  let .ok a := Closed.field ctx `fixture.minimum (some pt.raw) (some pv.raw) |
    throwError "registered phrase type rejected"
  let .ok b := Closed.field ctx `fixture.minimum (some lt.raw) (some lv.raw) |
    throwError "registered leaf type rejected"
  unless a = b do throwError "leaf and phrase typed payload differ"
  unless a = .atom (Encode.encode `fixture.minimum (.ge : CnLaw.Quantitative.Comparison)) do
    throwError "wrong comparison payload"
  let unknown : Closed.Context := {ctx with types := fun _ => []}
  let ambiguous : Closed.Context := {ctx with types := fun _ =>
    [`CnLaw.NumericComparison, `Nat]}
  let .ok wrongIndex := Parser.runParserCategory env `articlePhraseExport
      "model minimum : NumericComparison false true := .ge" |
    throwError "expected wrong-index parser acceptance"
  let `(articlePhraseExport| model $_:ident : $it:term := $iv:term) := wrongIndex |
    throwError "expected wrong-index syntax"
  match Closed.field unknown `fixture.minimum (some pt.raw) (some pv.raw),
      Closed.field ambiguous `fixture.minimum (some pt.raw) (some pv.raw),
      Closed.field ctx `fixture.minimum (some it.raw) (some iv.raw) with
  | .error "unregistered name", .error "ambiguous name", .error _ => pure ()
  | _, _, _ => throwError "closed type validation unexpectedly accepted malformed or ambiguous type"

end NativeNominalQuantity
