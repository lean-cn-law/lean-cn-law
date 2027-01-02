import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry
import CnLaw.Kernel.Syntax.Tree.Nominal
import CnLawNormVerify.GeometryPublication

namespace NativeGeometryRegression
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects
open CnLawNormVerify.GeometryRegression

edition_family for registered "synthetic-geometry-regression" titled "Fixture" where
  enacted ("first",20200101)
  amended ("later",20210101)

formalized_article prior retained_from .enactedfirst source 1 where
  | S modifier source "1[1]"
    | NOUN model tradition : ObjectId := ⟨"tradition"⟩
      | ADJ .adjunction .amod
        | ADJ "光荣"
        | PART "的" .case
      | NOUN "传统"
  | S quantifier source "2[1]"
    | NOUN model workers : ObjectId := ⟨"workers"⟩
      | DET "all " .det => model scope : CnLaw.LegalModel.ScopeQuantifier := .universal
      | NOUN "workers"
  | S predicate source "3[1]"
    | VERB
      | AUX "shall " .aux => model duty : NKind := .duty
      | VERB "pay" => model action : ObjectId := ⟨"pay"⟩
  | S atomic source "4[1]"
    | PROPN export_term organizationTerm model organization : ObjectId := ⟨"un"⟩
      | PROPN "United "
      | PROPN "Nations" .flat

formalized_article candidate retained_from .enactedfirst source 1 where
  | S modifier source "1[1]"
    | NOUN "光荣的传统" => model tradition : ObjectId := ⟨"tradition"⟩
  | S quantifier source "2[1]"
    | NOUN "all workers" => model workers : ObjectId := ⟨"workers"⟩
  | S predicate source "3[1]"
    | VERB "shall pay" => model action : ObjectId := ⟨"pay"⟩
  | S atomic source "4[1]"
    | PROPN "United Nations" export_term organizationTerm => model organization : ObjectId := ⟨"un"⟩
  | S otherAddress source "5[1]"
    | NOUN "光荣的传统" => model other : ObjectId := ⟨"tradition"⟩

formalized_article changed retained_from .enactedfirst source 1 where
  | S modifier source "1[1]"
    | NOUN "新的传统" => model tradition : ObjectId := ⟨"tradition"⟩

-- Independently supplied source data, not derived from the author's selected tree.
private def pin (article : Article Edition Label Bindings) (key : ProvisionId) (e : Edition) : Option Site := do
  let ref ← editionFamily.reference? e
  let (paragraph,quote) ← if key == article.key `modifier then
      some (1,if article.name == `changed then "新的传统" else "光荣的传统")
    else if key == article.key `quantifier then some (2,"all workers")
    else if key == article.key `predicate then some (3,"shall pay")
    else if key == article.key `atomic then some (4,"United Nations")
    else if key == article.key `otherAddress then some (5,"光荣的传统")
    else none
  let address : LawSource.ArticlePosition := .sentence (toString paragraph) 1 []
  return ⟨key,⟨"fixture","fixture-digest",.ordinary 1,[paragraph,1]⟩,address,
    LawSource.SourceText.inEdition ref (.ordinary 1) address.key quote⟩

private def archive (article : Article Edition Label Bindings) : Option (Registry Edition) :=
  (registry editionFamily.reference? (fun key ref => do
    let e ← articleOrdinals.editions.find? (fun e => editionFamily.reference? e == some ref)
    pin article key e) (pin article) [article]).toOption

-- Same wording, edition spelling and printed coordinates in another registered
-- instrument must not create a comparison. This author uses the same native DSL.
namespace OtherInstrument
edition_family for registered "synthetic-other-geometry" titled "Other fixture" where
  enacted ("first",20200101)

formalized_article fixture retained_from .enactedfirst source 1 where
  | S modifier source "1[1]"
    | NOUN "光荣的传统" => model tradition : ObjectId := ⟨"tradition"⟩

private def pinOther (key : ProvisionId) (e : Edition) : Option Site := do
  guard (key == fixture.key `modifier)
  let ref ← editionFamily.reference? e
  return ⟨key,⟨"other-fixture","other-fixture-digest",.ordinary 1,[1,1]⟩,
    .sentence "1" 1 [], LawSource.SourceText.inEdition ref (.ordinary 1) "1[1]" "光荣的传统"⟩

def otherArchive : Option (Registry Edition) :=
  (registry editionFamily.reference? (fun key ref => do
    guard (editionFamily.reference? .enactedfirst == some ref)
    pinOther key .enactedfirst) pinOther [fixture]).toOption
end OtherInstrument

private def checks : Option Bool := do
  let old ← archive prior
  let new ← archive candidate
  let altered ← archive changed
  for e in articleOrdinals.editions do
    for (field,span) in [(`modifier,5),(`quantifier,11),(`predicate,9)] do
      let a ← (old.atEdition (prior.key field) e).toOption
      let b ← (new.atEdition (candidate.key field) e).toOption
      let [finding] ← regressions a b | none
      guard (finding.first == 0 && finding.stop == span &&
        finding.priorFirst == 0 && finding.priorStop ≤ span)
      guard (regressions a a == some [])
    let a ← (old.atEdition (prior.key `atomic) e).toOption
    let b ← (new.atEdition (candidate.key `atomic) e).toOption
    -- Both actually have the same source-bound exported term. Its flat
    -- internal spelling is not an independently represented restriction.
    let x ← (a.term `atomic.organizationTerm).toOption
    let y ← (b.term `atomic.organizationTerm).toOption
    guard (x.origin.objectId.toOption == some (⟨"un"⟩ : ObjectId) &&
      y.origin.objectId.toOption == some (⟨"un"⟩ : ObjectId) &&
      regressions a b == some [])
    let a ← (old.atEdition (prior.key `modifier) e).toOption
    let wrong ← (new.atEdition (candidate.key `otherAddress) e).toOption
    let different ← (altered.atEdition (changed.key `modifier) e).toOption
    guard ((regressions a wrong).isNone && a.ref == different.ref &&
      a.record.site.address == different.record.site.address &&
      a.record.site.position.path == different.record.site.position.path &&
      (regressions a different).isNone)
  let first ← (old.atEdition (prior.key `modifier) .enactedfirst).toOption
  let later ← (new.atEdition (candidate.key `modifier) .amendedlater).toOption
  guard ((regressions first later).isNone)
  let foreign ← OtherInstrument.otherArchive
  let sameSpelling ← (foreign.atEdition (OtherInstrument.fixture.key `modifier) .enactedfirst).toOption
  guard (first.ref.key == sameSpelling.ref.key && first.record.site.source.quotation == sameSpelling.record.site.source.quotation &&
    first.record.site.address == sameSpelling.record.site.address && (regressions first sameSpelling).isNone)
  return true

#guard checks == some true

-- Independently registered complete test document, not reconstructed from
-- either selected syntax tree. Both editions retain the same four sentences.
private def publicationCorpus : Corpus.CorpusData Edition where
  editions := articleOrdinals.editions
  documents := [.ordinary 1]
  metadata e := do
    let ref ← editionFamily.reference? e
    return (ref,"fixture","fixture-digest")
  rows number := if number == .ordinary 1 then some [(articleOrdinals.editions,
    [⟨1,1,"光荣的传统"⟩,⟨2,1,"all workers"⟩,⟨3,1,"shall pay"⟩,⟨4,1,"United Nations"⟩])] else none

private def publicationChecks : Option Bool := do
  -- Reuse the original candidate's four actual retained declarations. The
  -- fifth address belongs only to the primitive's unrelated-address control.
  let core := {candidate with sentences := candidate.sentences.filter (·.owner != `otherAddress)}
  let old ← (Artifact.Packet.fromArticles prior.instrument articleOrdinals editionFamily.reference? [prior]).toOption
  let new ← (Artifact.Packet.fromArticles prior.instrument articleOrdinals editionFamily.reference? [core]).toOption
  let compare := CnLawNormVerify.GeometryPublication.compare publicationCorpus editionFamily.reference?
    articleOrdinals prior.instrument
  let report ← (compare old new).toOption
  guard (report.compared == 8 && report.unknown == 0 && report.structuralPairs == 4 &&
    report.violations.length == 6)
  for (ref,site,finding) in report.violations do
    guard (site.source.provision.edition == ref.key && site.position.path.length == 2 && finding.first == 0)
  let unchanged ← (compare old old).toOption
  guard (unchanged.compared == 8 && unchanged.unknown == 0 &&
    unchanged.structuralPairs == 4 && unchanged.violations.isEmpty)
  return true

#guard publicationChecks == some true
end NativeGeometryRegression
