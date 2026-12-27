import CnLaw.Kernel.Syntax.Query.SourceQueries.PredicateCases
import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry

namespace NativeMixedPredicateScope
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.LegalModel
edition_family for registered "mixed-predicate-scope" titled "Actual shared objects and local modality" where
  enacted ("initial",20260101)
  amended ("later",20270101)
formalized_article fixture retained_from .enactedinitial where
  | S mixed source 1 "1"
    | NOUN "authority" .nsubj => model authority : ObjectId := ⟨"fixture.authority"⟩ => { explanation := "Actual shared subject." }
    | VERB
      | VERB
        | VERB "inspect" => model first : ObjectId := ⟨"fixture.inspect"⟩ => { explanation := "Actual verb without this modal." }
        | CCONJ "and"
        | VERB .conj
          | AUX "may" .aux => model modal : NKind := .power => { explanation := "Applies only to second actual occurrence." }
          | VERB "inspect" => model second := mixed.first => { explanation := "Same action identity, independent source occurrence." }
      | NOUN "document" .obj => model document : ObjectId := ⟨"fixture.document"⟩ => { explanation := "Actual shared object." }
    | PUNCT "."
  | S outside source 1 "2"
    | NOUN "other" => model externalObject : ObjectId := ⟨"fixture.other"⟩ => { explanation := "Different actual source." }
    | PUNCT "."

private def valid (frames : List SourcePredicateFrame) : Bool :=
  match frames with
  | [first, second] =>
    first.predicate == some mixed.first && second.predicate == some mixed.second &&
      first.headSource != second.headSource &&
      [first,second].all (fun f =>
        f.membersAt? .nsubj == some [mixed.authority] &&
        f.membersAt? .obj == some [mixed.document] &&
        (f.arguments.filter (·.role == .obj)).length == 1) &&
      (first.argumentAt? .obj).map (·.source) == (second.argumentAt? .obj).map (·.source) &&
      first.modality?.isNone && second.modality? == some .power
  | _ => false

#guard [Edition.enactedinitial,Edition.amendedlater].all fun e =>
  match fixture.nativeSourcesAt e with
  | [actual,other] =>
      actual.predicateFrames?.any valid &&
      ({ actual with reading := other.reading }).predicateFrames?.isNone
  | _ => false

#guard Id.run do
  let some selected := (fixture.nativeSourcesAt .amendedlater).head? | return false
  let changed : ClauseTree ReviewTypeBinding := selected.tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``mixed.document then node.withDependency .advmod else node
  return selected.tree.components.map (·.text) == changed.components.map (·.text) &&
    !(({ selected with originCertificate := none, tree := changed }).predicateFrames?.any valid)

#guard Id.run do
  let some selected := (fixture.nativeSourcesAt .amendedlater).head? | return false
  let changed : ClauseTree ReviewTypeBinding := selected.tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``mixed.modal then node.withDependency .advmod else node
  return selected.tree.components.map (·.text) == changed.components.map (·.text) &&
    !(({ selected with originCertificate := none, tree := changed }).predicateFrames?.any valid)

end NativeMixedPredicateScope
