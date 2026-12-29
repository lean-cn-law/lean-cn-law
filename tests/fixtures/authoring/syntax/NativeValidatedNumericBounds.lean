import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Tree.Quantity
import CnLaw.Kernel.Syntax.Source.EditionRegistry

namespace NativeExactNumericBounds
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.LegalModel CnLaw.Organization CnLaw.Quantitative
edition_family for registered "numeric-bounds" titled "Native legal numerical boundaries" where
  enacted ("initial",20260101)
  amended ("later",20270101)
formalized_article fixture retained_from .enactedinitial where
  | S limit source 1 "1"
    | NOUN .nsubj
      | NOUN "officer" => model premier : ObjectId := ⟨"fixture.officer"⟩ =>
          { explanation := "One actual office." }
      | PUNCT ",", { explanation := "Coordinates offices under a single bound." }
      | NOUN "deputy" .conj => model vice : ObjectId := ⟨"fixture.deputy"⟩ =>
          { explanation := "One actual office." }
      | PUNCT ",", { explanation := "Coordinates offices under a single bound." }
      | NOUN "member" .conj => model councillor : ObjectId := ⟨"fixture.member"⟩ =>
          { explanation := "One actual office." }
    | VERB as limitFrame
      | VERB .adjunction .advcl
        | ADV "consecutively" .advmod =>
            model consecutive : ObjectId := ⟨"fixture.consecutive"⟩ =>
              { explanation := "Consecutive service only." }
        | VERB "serve" =>
            model holding : ObjectId := ⟨"fixture.holding"⟩ =>
              { explanation := "Count terms served consecutively." }
      | AUX "must not" .aux => model force : NKind := .prohibition => { explanation := "Forbids exceeding two terms." }
      | VERB "exceed" =>
          model exceed : NumericComparison true true := .gt =>
            { explanation := "Two terms does not exceed the bound." }
      | NOUN .obj
        | NUM "two" .nummod => model maximum : Nat := 2 => { explanation := "The stated maximum count." }
        | NOUN "terms" => model termCount : CnLaw.Quantitative.Unit := .count =>
            { explanation := "Counts terms of consecutive service." }
    | PUNCT "."

private def archive {E : Type} [DecidableEq E] (articles : List (Article E Label Bindings))
    (ref : E → Option CnLaw.Edition.Reference) (editions : List E)
    (key : ProvisionId) (text : String) : Option (Registry E) := do
  let pin := fun (id : ProvisionId) (e : E) => do
    guard (id == key)
    let edition ← ref e
    return (⟨id,⟨"fixture","fixture-digest",1,[1]⟩,.paragraph "1",
      LawSource.SourceText.inEdition edition 1 "1" text⟩ : Site)
  (registry ref (fun id r => do
    let e ← editions.find? (fun e => ref e == some r)
    pin id e) pin articles).toOption

private def edited {E : Type} [DecidableEq E] {db : Registry E} {key : ProvisionId}
    (s : Selected db key) (edit : Row Label Bindings → Row Label Bindings) : Option (Registry E) := do
  let tree ← certify (s.record.tree.rows.map edit)
  guard (tree.index.text == s.record.tree.index.text)
  let replace (k : ProvisionId) (atEdition : E) : Except Failure (Record Label Bindings) :=
    if k == key && atEdition == s.edition then .ok ⟨s.record.site,tree⟩
    else db.record k atEdition
  return {db with record := replace}

private def key := fixture.key `limit
private def editions : List Edition := [.enactedinitial,.amendedlater]
private def corpus := archive [fixture] editionFamily.reference? editions key
  "officer,deputy,memberconsecutivelyservemust notexceedtwoterms."
private def frame {db : Registry Edition} (s : Selected db key) :=
  (query s `limit.limitFrame).toOption.map (·.cursor)
private def oid (name : String) : ObjectId := ⟨"fixture." ++ name⟩
private def countingBasis (office : ObjectId) : Basis := ⟨office.key,"consecutive-terms"⟩

private def check (e : Edition) (which : Nat) : Bool := (show Option Bool from do
  let db ← corpus
  let s ← (db.atEdition key e).toOption
  let f ← frame s
  let b ← f.memberBound.toOption
  let premier := oid "officer"
  let vice := oid "deputy"
  let councillor := oid "member"
  let force ← (query s `limit.force).toOption
  if which == 0 then return force.cursor.modality == some .prohibition
  if which == 1 then
    return b.participants == [premier,vice,councillor] && b.op == .gt &&
      b.kind == .prohibition && b.limit.amount == 2 && b.limit.scale == .count &&
      b.predicate == oid "holding" && b.modifier == oid "consecutive"
  let sample := fun office n => (⟨n,.count,countingBasis office,"test.term"⟩ : QuantitySample)
  let bases := fun office => (b.demand office "test.term").toList.map
    (fun demand => (demand,countingBasis office))
  let exceeds := fun office n => b.evaluate office "test.term" (sample office n) (bases office)
  if which == 2 then
    return exceeds premier 2 == some .negated && exceeds premier 3 == some .established &&
      exceeds vice 3 == some .established && exceeds councillor 3 == some .established &&
      exceeds (oid "other") 3 == none && exceeds (oid "unrelated") 3 == none
  if which == 3 then
    let facts := sample premier 3
    return b.evaluate premier "test.term" {facts with unit := .calendarYear} (bases premier) == some .undetermined &&
      b.evaluate premier "test.term" {facts with basis := ⟨"other","nonconsecutive"⟩} (bases premier) == some .undetermined &&
      b.evaluate premier "test.term" {facts with caseKey := "other.case"} (bases premier) == some .undetermined &&
      b.evaluate premier "test.term" facts [] == some .undetermined
  let bad ← edited s fun row =>
    if which == 4 && row.names.contains `limit.consecutive then
      {row with grammar := {row.grammar with dependency := some .nmod}}
    else if which == 5 && row.names.contains `limit.force then
      {row with input := some `limit.force}
    else row
  let changed ← (bad.atEdition key e).toOption
  let badFrame ← frame changed
  -- The invalid condition marker must not silently become a standalone bound.
  return changed.record.tree.index.text == s.record.tree.index.text &&
    badFrame.memberBound.toOption.isNone).getD false

#guard check .enactedinitial 0
#guard editions.all (fun e => check e 1)
#guard check .enactedinitial 2
#guard check .enactedinitial 3
#guard check .enactedinitial 4
#guard check .enactedinitial 5
end NativeExactNumericBounds
