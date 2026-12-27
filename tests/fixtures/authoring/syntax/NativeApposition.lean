import CnLaw.Kernel.Syntax.Query.SourceQueries.Cases
import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry

namespace NativeApposition
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.LegalModel CnLaw.Interpretation
edition_family for registered "native-apposition" titled "Independent apposition interpretation" where
  enacted ("initial", 20260101)
formalized_article fixture retained_from .enactedinitial where
  | S identity source 1 "1"
    | NOUN as subject
      | PROPN "Office" => model office : ObjectId := ⟨"fixture.office"⟩ => { explanation := "Actual legal object." }
      | PUNCT ","
      | NOUN .appos
        | ADV "namely" .advmod => model appositionReading : AppositionReading := .identifies => { explanation := "Explicit identity interpretation." }
        | PROPN "Secretariat" => model otherName := identity.office => { explanation := "Same legal object, separate occurrence." }
    | VERB "acts" => model action : ObjectId := ⟨"fixture.acts"⟩ => { explanation := "Actual conduct." }
  | S forms source 2 "1"
    | NOUN as subject
      | NOUN "entity" => model entity : ObjectId := ⟨"fixture.entity"⟩ => { explanation := "Common category." }
      | PUNCT ","
      | NOUN .appos
        | ADV "including" .advmod => model appositionReading : AppositionReading := .specifies => { explanation := "Distinct forms, not identity." }
        | NOUN
          | NOUN
            | ADJ "public" .amod => model publicKind : ObjectId := ⟨"fixture.public"⟩ => { explanation := "Qualification only of first form." }
            | NOUN "agency" => model agency : ObjectId := ⟨"fixture.agency"⟩ => { explanation := "First form." }
          | CCONJ "and"
          | NOUN .conj
            | ADJ "private" .amod => model privateKind : ObjectId := ⟨"fixture.private"⟩ => { explanation := "Qualification only of second form." }
            | NOUN "body" => model body : ObjectId := ⟨"fixture.body"⟩ => { explanation := "Second form." }
    | VERB "acts" => model action : ObjectId := ⟨"fixture.acts"⟩ => { explanation := "Actual conduct." }

#guard identity.subject.head == identity.office && identity.subject.qualifiers.isEmpty &&
  (identity.subject.query.evaluate AppositionCase.selected).toOption.any fun results =>
    results.length == 1 && results.all fun result =>
      result.reading == some .identifies && result.apposition.governor.value == identity.office &&
      result.apposition.supplement.head == identity.otherName &&
      result.apposition.governor.source != result.apposition.supplement.headBinding.source
#guard forms.subject.head == forms.entity && forms.subject.qualifiers.isEmpty &&
  (forms.subject.query.evaluate AppositionCase.selected).toOption.any (fun results =>
    results.map (fun result => (result.reading, result.apposition.supplement.head, result.apposition.supplement.qualifiers)) ==
      [(some .specifies, forms.agency, [forms.publicKind]), (some .specifies, forms.body, [forms.privateKind])])
#guard
  let query := identity.subject.query
  let changed : ClauseTree ReviewTypeBinding := query.tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``identity.appositionReading then
      node.annotate (fun cat => {cat with payloads := cat.payloads.map (fun binding => {binding with meaning := none})})
    else node
  query.tree.components.map (·.text) == changed.components.map (·.text) &&
    (changed.nominalFramesFor? ``identity.subject).any (fun frames =>
      match frames with
      | [fresh] => ({query with originCertificate := none, tree := changed, value := fresh}.evaluate AppositionCase.selected).toOption.any
          (fun (results : List InterpretedApposition) => results.length == 1 && results.all (fun result => result.reading.isNone))
      | _ => false)
#guard
  let query := forms.subject.query
  let wrong : ClauseTree ReviewTypeBinding := query.tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.dependency == some .appos then node.withDependency .conj else node
  query.tree.components.map (·.text) == wrong.components.map (·.text) &&
    ({query with originCertificate := none, tree := wrong}.evaluate AppositionCase.selected).toOption.isNone &&
    (match wrong.nominalFramesFor? ``forms.subject with
     | some [fresh] => ({query with originCertificate := none, tree := wrong, value := fresh}.evaluate AppositionCase.selected).toOption.all
        (fun (results : List InterpretedApposition) => results.isEmpty)
     | _ => true)
end NativeApposition
