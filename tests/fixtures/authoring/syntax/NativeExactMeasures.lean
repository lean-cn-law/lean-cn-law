import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Query.Quantifiers
import CnLaw.Kernel.Syntax.Source.EditionRegistry

namespace ExactMeasuresFixture
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.Organization CnLaw.LegalModel
open CnLaw.Semantics.ComparisonConditions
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
            | NOUN "years" => model years : CnLaw.Semantics.ComparisonConditions.Unit := .calendarYear => { explanation := "Stated unit." }
        | CCONJ "and"
        | NOUN .conj
          | NOUN "notice" => model notice : ObjectId := ⟨"fixture.notice"⟩ => { explanation := "Second legal quantity." }
          | NOUN .nmod
            | NUM "five" .nummod => model noticeFive : Nat := 5 => { explanation := "Independent magnitude." }
            | NOUN "days" => model noticeDays : CnLaw.Semantics.ComparisonConditions.Unit := .calendarDay => { explanation := "Independent unit." }

private def measures (tree : ClauseTree ReviewTypeBinding) :=
  (tree.predicateFrameFor? ``rule.setTerm).bind (·.argumentAt? .obj) |>.bind
    (fun arg => arg.nominalStructure.mapM (·.exactMeasures?))

#guard (measures rule.syntax).any (fun entries => entries.map (List.map fun m =>
  (m.magnitude.value,m.unit.value)) == [[(5,.calendarYear)],[(5,.calendarDay)]])
#guard (measures rule.syntax).any (fun entries => match entries with
  | [[a],[b]] => a.magnitude.source != b.magnitude.source && a.unit.source != b.unit.source &&
      a.magnitude.declaration == ``rule.five && b.magnitude.declaration == ``rule.noticeFive
  | _ => false)
#guard
  let original := rule.syntax
  let changed : ClauseTree ReviewTypeBinding := original.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``rule.five then node.withDependency .amod else node
  original.components.map (·.text) == changed.components.map (·.text) && (measures changed).isNone
#guard
  let changed : ClauseTree ReviewTypeBinding := rule.syntax.fold fun label children =>
    let update := if label.cat.fields.contains ``rule.years then
      match label with
      | .terminal cat tok => .terminal {cat with payloads := cat.payloads.map fun p => {p with meaning := none}} tok
      | _ => label
    else label
    RoseTree.node update children
  (measures changed).isNone
end ExactMeasuresFixture
