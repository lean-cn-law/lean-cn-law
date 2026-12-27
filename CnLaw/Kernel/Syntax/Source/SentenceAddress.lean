import CnLaw.Kernel.Syntax.Source.Article

/-! Sentence addresses projected from already authored source bindings and tree sentence order. -/

namespace CnLaw.Syntax

structure SentenceSource where
  source : CnLaw.LawSource.SourceText
  ordinal : Nat

/-- The qualified address complements the existing legal clause citation. -/
def SentenceSource.position (sentence : SentenceSource) : CnLaw.LawSource.ArticlePosition :=
  .sentence sentence.source.provision.paragraph sentence.ordinal

def SentenceSource.address (sentence : SentenceSource) : String :=
  sentence.position.key

private def SentenceSource.key (sentence : SentenceSource) : String × Nat :=
  (sentence.source.provision.referenceKey, sentence.ordinal)

/-- The projection's sentence key records the order within this exact provision
and edition. Returning none also rejects duplicate or missing sentence keys. -/
def ArticleProjection.sentenceSources? (projection : ArticleProjection) :
    Option (List SentenceSource) := do
  let sources ← projection.sentences.mapM fun sentence =>
    match sentence.key with
    | .num parent (ordinal + 1) =>
        let expected := Lean.Name.str `source sentence.source.provision.referenceKey
        if parent == expected then some ⟨sentence.source, ordinal + 1⟩ else none
    | _ => none
  let (_, duplicate) := sources.foldl (fun (seen, duplicate) source =>
    (seen.insert source.key, duplicate || seen.contains source.key))
    (({} : Std.HashSet (String × Nat)), false)
  if duplicate then none else some sources

structure LocatedSource where
  source : CnLaw.LawSource.SourceText
  position : CnLaw.LawSource.ArticlePosition

/-- The existing tree walks the locations authored on its own nodes. Unmarked
syntactic wrappers leave the inherited legal position unchanged. -/
private def Tree.inheritedSourceNodes? (tree : Tree) (root : CnLaw.LawSource.SourceText)
    (position : CnLaw.LawSource.ArticlePosition) : Option (List LocatedSource) :=
  let Visit := (Unit → List String) × (CnLaw.LawSource.ArticlePosition → Option (List LocatedSource))
  let visit := tree.fold (β := Visit) fun label children =>
    let tokens := fun (_ : Unit) => label.terminal?.toList.map Prod.snd ++
      children.flatMap (fun (words, _) => words ())
    let read : CnLaw.LawSource.ArticlePosition → Option (List LocatedSource) := fun parent => do
      match label.cat.review.bind (·.sourceAddress) with
      | none =>
        let located ← children.mapM fun (_, child) => child parent
        return located.flatten
      | some (article, target) =>
        guard (sourceAddressMatchesRoot root.provision.article root.provision.paragraph (article, target))
        let .sentence _ _ nodes := target | none
        let last ← nodes.getLast?
        guard (parent.child? last == some target)
        let source := root.atPosition root.provision.article target.key (String.join (tokens ()))
        let located ← children.mapM fun (_, child) => child target
        return (⟨source, target⟩ : LocatedSource) :: located.flatten
    (tokens, read)
  visit.2 position

def ArticleProjection.locatedSources? (projection : ArticleProjection) : Option (List LocatedSource) := do
  let sentences ← projection.sentenceSources?
  let located ← (projection.sentences.zip sentences).mapM fun (projected, sentence) => do
    let position := sentence.position
    let children ← projected.tree.inheritedSourceNodes? sentence.source position
    return (⟨sentence.source, position⟩ : LocatedSource) :: children
  let all := located.flatten
  let (_, duplicate) := all.foldl (fun (seen, duplicate) row =>
    let key := (row.source.provision.referenceKey, row.position.key)
    (seen.insert key, duplicate || seen.contains key))
    (({} : Std.HashSet (String × String)), false)
  if duplicate then none else some all

/-- Resolve one declared position with the same edition and legal identity
checks for sentence and descendant locations. -/
def ArticleProjection.findSource? (projection : ArticleProjection)
    (edition : CnLaw.Edition.Reference) (article : CnLaw.ArticleId)
    (address : String) : Option CnLaw.LawSource.SourceText := do
  let position ← CnLaw.LawSource.ArticlePosition.parse? address
  let targeted : ArticleProjection := ⟨projection.sentences.filter fun row =>
    let p := row.source.provision
    p.law == .registered edition.instrument && p.edition == edition.key && p.article == article⟩
  let sources ← targeted.locatedSources?
  let sentences := sources.filter fun row => match row.position with
    | .sentence _ _ [] => true
    | _ => false
  let paragraphText := fun label =>
    String.join ((sentences.filter (·.source.provision.paragraph == label)).map (·.source.quotation))
  match position with
  | .article =>
    let labels := (sentences.map (·.source.provision.paragraph)).eraseDups
    guard (!labels.isEmpty)
    return CnLaw.LawSource.SourceText.inEdition edition article position.key
      (String.intercalate "\n" (labels.map paragraphText))
  | .paragraph label =>
    guard (sentences.any (·.source.provision.paragraph == label))
    return CnLaw.LawSource.SourceText.inEdition edition article position.key (paragraphText label)
  | .sentence .. =>
    let [result] := sources.filter (·.position == position) | none
    return result.source

def ArticleProjection.findSentenceSource? (projection : ArticleProjection)
    (edition : CnLaw.Edition.Reference) (article : CnLaw.ArticleId)
    (address : String) : Option CnLaw.LawSource.SourceText := do
  let some (.sentence _ _ []) := CnLaw.LawSource.ArticlePosition.parse? address | none
  projection.findSource? edition article address

end CnLaw.Syntax
