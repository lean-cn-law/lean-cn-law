import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Tree.Quantity
import CnLaw.Kernel.Syntax.Source.EditionRegistry

namespace ExactMeasuresFixture
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.Organization CnLaw.LegalModel
open CnLaw.Quantitative CnLaw.Syntax.Static
edition_family for registered "exact-measures-fixture" titled "Source exact measures" where
  enacted ("initial", 20260101)
formalized_article test retained_from .enactedinitial where
  | S rule source 1 "1"
    | NOUN "authority" .nsubj => model holder : ObjectId := ⟨"fixture.authority"⟩ => { explanation := "Holder." }
    | VERB as setTerm
      | VERB "sets" => model set : ObjectId := ⟨"fixture.set"⟩ => { explanation := "Actual setting." }
      | NOUN .obj
        | NOUN
          | NOUN "term" => model term : ObjectId := ⟨"fixture.term"⟩ => { explanation := "First legal quantity." }
          | NOUN .nmod
            | NUM "five" .nummod => model five : Nat := 5 => { explanation := "Stated magnitude." }
            | NOUN "years" => model years : CnLaw.Quantitative.Unit := .calendarYear => { explanation := "Stated unit." }
        | CCONJ "and"
        | NOUN .conj
          | NOUN "notice" => model notice : ObjectId := ⟨"fixture.notice"⟩ => { explanation := "Second legal quantity." }
          | NOUN .nmod
            | NUM "five" .nummod => model noticeFive : Nat := 5 => { explanation := "Independent magnitude." }
            | NOUN "days" => model noticeDays : CnLaw.Quantitative.Unit := .calendarDay => { explanation := "Independent unit." }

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

private def key := test.key `rule
private def corpus := archive [test] editionFamily.reference? [.enactedinitial] key
  "authoritysetstermfiveyearsandnoticefivedays"

private def measures {db : Registry Edition} (s : Selected db key) :
    Option (List (List (Measure s))) := do
  let f ← (query s `rule.setTerm).toOption
  let obj ← f.cursor.role .obj
  let entries ← obj.nominalSelections.toOption
  entries.mapM fun entry =>
    entry.dependents.mapM fun part => part.measure.toOption

private def check (which : Nat) : Bool := (show Option Bool from do
  let db ← corpus
  let s ← (db.atEdition key .enactedinitial).toOption
  let [[a],[b]] ← measures s | none
  if which == 0 then
    return [(a.amount,a.scale),(b.amount,b.scale)] == [(5,.calendarYear),(5,.calendarDay)]
  if which == 1 then
    return a.number.id != b.number.id && a.unit.id != b.unit.id &&
      a.number.node.row.names.contains `rule.five && b.number.node.row.names.contains `rule.noticeFive
  let bad ← edited s fun row =>
    if which == 2 && row.names.contains `rule.five then
      {row with grammar := {row.grammar with dependency := some .amod}}
    else if which == 3 && row.names.contains `rule.years then
      {row with value := row.value.map (List.map fun p => {p with meaning := none})}
    else row
  let changed ← (bad.atEdition key .enactedinitial).toOption
  return changed.record.tree.index.text == s.record.tree.index.text && (measures changed).isNone).getD false
#guard check 0
#guard check 1
#guard check 2
#guard check 3
end ExactMeasuresFixture
