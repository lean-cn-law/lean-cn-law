import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Query.Quantifiers
import CnLaw.Kernel.Syntax.Source.EditionRegistry

namespace NativeMeasureOwnerGroups
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.LegalModel CnLaw.Organization
edition_family for registered "measure-groups" titled "Selected measured owners" where
  enacted ("initial",20260101)
  amended ("later",20270101)
formalized_article fixture retained_from .enactedinitial where
  | S same source 1 "1"
    | NOUN .nsubj
      | NOUN .nmod
        | NOUN "chair" => model chair : ObjectId := ⟨"fixture.chair"⟩ => { explanation := "An actual office." }
        | CCONJ "and"
        | NOUN "deputy" .conj => model deputy : ObjectId := ⟨"fixture.deputy"⟩ => { explanation := "Another actual office." }
      | DET "each" .det => model eachFirst : ScopeQuantifier := .universal => { explanation := "Each term." }
      | NOUN "term" => model first : ObjectId := ⟨"fixture.term"⟩ => { explanation := "Comparable term." }
    | VERB as comparison
      | ADP .adjunction .obl
        | ADP "to"
        | NOUN .obl
          | NOUN "assembly" .nmod => model assembly : ObjectId := ⟨"fixture.assembly"⟩ => { explanation := "Other actual owner." }
          | DET "each" .det => model eachSecond : ScopeQuantifier := .universal => { explanation := "Each term." }
          | NOUN "term" => model second := same.first => { explanation := "Same quantity kind." }
      | ADJ "equal" => model equality : NumericComparison true true := .eq => { explanation := "Actual equality." }
    | PUNCT "."

#guard [Edition.enactedinitial,Edition.amendedlater].all fun edition =>
  (same.comparison.queryAt edition).any fun q =>
    let frame := q.value
    let c := frame.measureComparisonFor? (some (.object same.chair))
    let d := frame.measureComparisonFor? (some (.object same.deputy))
    frame.measureComparison?.isNone &&
      c.isSome && d.isSome && c.map (·.first.owner.source) != d.map (·.first.owner.source) &&
      c.any (fun comparison => comparison.second.owner.value == some same.assembly &&
        comparison.operation.value.test 5 5 && !comparison.operation.value.test 5 6) &&
      (frame.measureComparisonFor? (some (.object ⟨"wrong.owner"⟩))).isNone

#guard Id.run do
  let query := same.comparison.query
  let changed : ClauseTree ReviewTypeBinding := query.tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``same.deputy then node.withDependency .obj else node
  return query.tree.components.map (·.text) == changed.components.map (·.text) &&
    (match ({ query with originCertificate := none, tree := changed }).validatedPredicateFrame with
     | .error _ => true
     | .ok frame => (frame.measureComparisonFor? (some (.object same.deputy))).isNone)

end NativeMeasureOwnerGroups
