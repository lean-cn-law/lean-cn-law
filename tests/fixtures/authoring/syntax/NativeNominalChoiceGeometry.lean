import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Query.SourceQueries.GroupedNominalCases
import CnLaw.Kernel.Syntax.Query.SourceQueries.PredicateCases
import CnLaw.Kernel.Syntax.Source.EditionRegistry

namespace NativeNominalChoiceGeometry
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.Organization CnLaw.LegalModel

edition_family for registered "native-nominal-choice" titled "Source-bound nested nominal choices" where
  enacted ("first",20260101)
  amended ("later",20270101)

formalized_article fixture retained_from .enactedfirst where
  | S selected source 1 "1" model frame
    | NOUN .nsubj
        | PROPN "Council" => model first : ObjectId := ⟨"fixture.same-council"⟩ => { explanation := "First occurrence." }
        | CCONJ "or" .any
        | NOUN .conj
          | PROPN "Council" => model second := first => { explanation := "Same identity, different actual source." }
          | CCONJ "and" .all
          | NOUN "members" .conj => model members : ObjectId := ⟨"fixture.members"⟩ => { explanation := "Another actual actor in nested scope." }
    | VERB "propose" => model propose : ObjectId := ⟨"fixture.propose"⟩ => { explanation := "Actual act." }
    | PUNCT "."
  | S ordinary source 1 "2" model frame
    | NOUN .nsubj
        | PROPN "Council" => model council := selected.first => { explanation := "Ordinary argument, not explicit logical condition." }
        | CCONJ "and"
        | NOUN "members" .conj => model members := selected.members => { explanation := "Ordinary list." }
    | VERB "propose" => model propose := selected.propose => { explanation := "Actual act." }
    | PUNCT "."

private def assessChoice (frame : SourcePredicateFrame)
    (a b c : FactStatus) : Option FactStatus := do
  let argument ← frame.argumentAt? .nsubj
  SourceNominalMember.evaluateChoice? argument.nominalStructure fun member => do
    let binding ← member.headBinding
    if binding.declaration == ``selected.first then return a
    if binding.declaration == ``selected.second then return b
    if binding.declaration == ``selected.members then return c
    return .undetermined

#guard [Edition.enactedfirst,Edition.amendedlater].all fun edition =>
  (fixture.nativeSourcesAt edition).any fun source =>
  (source.nativeFrameFor? ``selected.propose).any fun frame =>
    (frame.argumentAt? .nsubj).any (fun argument =>
      match argument.nominalStructure with
      | [first,second,third] =>
        first.headBinding.bind (·.value) == second.headBinding.bind (·.value) &&
        first.headSource != second.headSource &&
        first.choiceScopes.length == 1 && second.choiceScopes.length == 2 && third.choiceScopes.length == 2
      | _ => false) &&
    assessChoice frame .negated .established .negated == some .negated &&
    assessChoice frame .negated .established .undetermined == some .undetermined &&
    assessChoice frame .established .undetermined .undetermined == some .established &&
    assessChoice frame .negated .established .established == some .established

#guard (fixture.nativeSourcesAt .amendedlater).any fun source =>
  (source.nativeFrameFor? ``ordinary.propose).any fun frame =>
  (frame.argumentAt? .nsubj).any fun argument =>
    argument.nominalStructure.all (·.choiceScopes.isEmpty) &&
    (SourceNominalMember.evaluateChoice? argument.nominalStructure (fun _ => some .established)).isNone

#guard Id.run do
  let some q := (fixture.nativeSourcesAt .amendedlater).head? | return false
  let changed : ClauseTree ReviewTypeBinding := q.tree.fold fun label children =>
    let row : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``selected.members then row.withDependency .obj else row
  return q.tree.components.map (·.text) == changed.components.map (·.text) &&
    ((({ q with tree := changed, originCertificate := none }).nativeFrameFor? ``selected.propose).bind fun frame =>
      assessChoice frame .established .established .established).isNone

end NativeNominalChoiceGeometry
