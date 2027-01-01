import CnLawNormVerify.ReviewSyntaxFacts
import CnLaw.Kernel.Syntax.Tree.Corpus

/-! Shared read-only edition adapter for verified static packets and registered
native inputs. One explicit edition, one real registry, one source traversal. -/
namespace CnLawNormVerify.ReviewEditionSelection

open CnLaw CnLaw.Syntax.Static

def emit [DecidableEq E] (archive : Corpus.CorpusData E) (reference : E → Option Edition.Reference)
    (articles : List (Article E Label Bindings)) (editionKey : String)
    (provisionKey : Option String) : IO Unit := do
  let candidates := archive.editions.filter fun e =>
    (reference e).any fun ref => ref.key == editionKey
  let [edition] := candidates | throw (IO.userError "missing or ambiguous edition reference")
  let some ref := reference edition | throw (IO.userError "missing edition reference")
  let .ok db := Corpus.registryFor archive reference articles |
    throw (IO.userError "registry rejected")
  match provisionKey with
  | some key => ReviewSyntaxFacts.emitAt db ⟨key⟩ (.unique edition ref)
  | none =>
    for article in articles do
      let some sites := Corpus.indexed archive article edition |
        throw (IO.userError "invalid authored source coverage")
      for site in sites do
        ReviewSyntaxFacts.emitAt db site.identity (.unique edition ref)

end CnLawNormVerify.ReviewEditionSelection
