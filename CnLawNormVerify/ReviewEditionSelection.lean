import CnLawNormVerify.ReviewSyntaxFacts
import CnLaw.Kernel.Syntax.Tree.Corpus

/-! Shared read-only edition adapter for verified static packets and registered
native inputs. One explicit edition, one real registry, one source traversal. -/
namespace CnLawNormVerify.ReviewEditionSelection

open CnLaw CnLaw.Syntax.Static

/-- The optional display adapter consumes the already selected source row. It
cannot replace the registry, selected edition or original grammar projection. -/
def emitUsing [DecidableEq E] (archive : Corpus.CorpusData E) (reference : E → Option Edition.Reference)
    (articles : List (Article E Label Bindings)) (editionKey : String)
    (provisionKey : Option String)
    (augment : ∀ {db : Registry E} {key : ProvisionId},
      Article E Label Bindings → Selected db key → Lean.Json → IO Lean.Json) : IO Unit := do
  let candidates := archive.editions.filter fun e =>
    (reference e).any fun ref => ref.key == editionKey
  let [edition] := candidates | throw (IO.userError "missing or ambiguous edition reference")
  let some ref := reference edition | throw (IO.userError "missing edition reference")
  let .ok db := Corpus.registryFor archive reference articles |
    throw (IO.userError "registry rejected")
  let emitOne (article : Article E Label Bindings) (key : ProvisionId) : IO Unit := do
    let .ok selected := select db key (.unique edition ref) |
      throw (IO.userError "review source unavailable")
    let .ok row := ReviewSyntaxFacts.reviewRow selected |
      throw (IO.userError "invalid review source geometry")
    IO.println (← augment article selected row).compress
  match provisionKey with
  | some key =>
    let [article] := articles.filter (fun article =>
      article.sentences.any (fun sentence => article.key sentence.owner == ⟨key⟩)) |
      throw (IO.userError "missing or ambiguous source owner")
    emitOne article ⟨key⟩
  | none =>
    for article in articles do
      let some sites := Corpus.indexed archive article edition |
        throw (IO.userError "invalid authored source coverage")
      for site in sites do
        emitOne article site.identity

def emit [DecidableEq E] (archive : Corpus.CorpusData E) (reference : E → Option Edition.Reference)
    (articles : List (Article E Label Bindings)) (editionKey : String)
    (provisionKey : Option String) : IO Unit :=
  emitUsing archive reference articles editionKey provisionKey (fun _ _ row => pure row)

end CnLawNormVerify.ReviewEditionSelection
