import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry
import CnLaw.Kernel.Syntax.Query.SourceQueries.Cases
namespace NativeSourceIdentity
open CnLaw CnLaw.Syntax CnLaw.Objects
edition_family for registered "native-source-identity" titled "Same wording, distinct actual provisions" where
  enacted ("initial",20260101)
formalized_article fixture retained_from .enactedinitial where
  | S earlier source 1 "1" ({ conclusion := "First source.", scopeNote := "Actual first paragraph.", value := some act1 })
    | NOUN "person" .nsubj => model actor1 : ObjectId := ⟨"fixture.firstPerson"⟩ => { explanation := "First actual participant." }
    | VERB "acts" => model act1 : ObjectId := ⟨"fixture.act"⟩ => { explanation := "First actual occurrence." }
  | S later source 1 "2" ({ conclusion := "Second source.", scopeNote := "Actual second paragraph.", value := some act2 })
    | NOUN "person" .nsubj => model actor2 : ObjectId := ⟨"fixture.secondPerson"⟩ => { explanation := "Second actual participant." }
    | VERB "acts" => model act2 : ObjectId := ⟨"fixture.act"⟩ => { explanation := "Second actual occurrence." }

#guard
  (earlier.act1.queryAt .enactedinitial).any fun first =>
    (later.act2.queryAt .enactedinitial).any fun second =>
      first.reading.source.quotation == second.reading.source.quotation &&
      first.reading.source.provision != second.reading.source.provision &&
      first.hasSelectedProvision && second.hasSelectedProvision &&
      (first.evaluate SourceNodeCase.selected).isOk && (second.evaluate SourceNodeCase.selected).isOk &&
      !({first with reading := second.reading}).hasSelectedProvision &&
      (match ({first with reading := second.reading}).evaluate SourceNodeCase.selected with
      | .error .invalidScope => true
      | _ => false)

#guard
  (earlier.act1.queryAt .enactedinitial).any fun first =>
    (later.act2.queryAt .enactedinitial).any fun second =>
      (first.withReference second).resolved.hasSelectedProvision &&
      first.originCertificate.isSome && second.originCertificate.isSome &&
      (first.withReference second).resolved.originCertificate.isSome &&
      (second.withReference (first.withReference second)).resolved.originCertificate.isSome &&
      first.nativeSentence.originCertificate.isSome &&
      ({first with originCertificate := none, reading := second.reading}).validatedOrigins?.isNone &&
      !(first.withReference {second with reading := first.reading}).resolved.hasSelectedProvision &&
      !({first.withReference second with reading := second.reading}).resolved.hasSelectedProvision &&
      !(SourceQuery.nativeSentence {first with reading := second.reading}).hasSelectedProvision

example (q : SourceQuery LegalModel.ReviewTypeBinding ObjectId) (bad : q.hasSelectedProvision = false) :
    q.evaluate SourceNodeCase.selected = .error .invalidScope :=
  SourceQuery.evaluate_wrongProvision q .selected bad

end NativeSourceIdentity
