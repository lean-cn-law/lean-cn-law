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

/-- Address evidence is validated before any descendant quotation is forced.
An archive can materialize every location; a point query reads only its hit. -/
private structure LocatedSourceCandidate where
  provision : CnLaw.LawSource.Provision
  position : CnLaw.LawSource.ArticlePosition
  quotation : Unit → String

private def LocatedSourceCandidate.materialize (candidate : LocatedSourceCandidate) : LocatedSource :=
  ⟨⟨candidate.provision, candidate.quotation ()⟩, candidate.position⟩

private def LocatedSourceCandidate.key (candidate : LocatedSourceCandidate) : String × String :=
  (candidate.provision.referenceKey, candidate.position.key)

private theorem LocatedSourceCandidate.materialize_key (candidate : LocatedSourceCandidate) :
    (candidate.materialize.source.provision.referenceKey, candidate.materialize.position.key) =
      candidate.key := rfl

private theorem LocatedSourceCandidate.materialize_filter
    (candidates : List LocatedSourceCandidate) (position : CnLaw.LawSource.ArticlePosition) :
    (candidates.filter (fun row => row.position == position)).map LocatedSourceCandidate.materialize =
      (candidates.map LocatedSourceCandidate.materialize).filter (fun row => row.position == position) := by
  rw [List.filter_map]
  rfl


/-- The existing tree walks the locations authored on its own nodes. Unmarked
syntactic wrappers leave the inherited legal position unchanged. -/
private def Tree.inheritedSourceCandidates? (tree : Tree) (root : CnLaw.LawSource.SourceText)
    (position : CnLaw.LawSource.ArticlePosition) : Option (List LocatedSourceCandidate) :=
  let Visit := (Unit → List String) × (CnLaw.LawSource.ArticlePosition → Option (List LocatedSourceCandidate))
  let visit := tree.fold (β := Visit) fun label children =>
    let tokens := fun (_ : Unit) => label.terminal?.toList.map Prod.snd ++
      children.flatMap (fun (words, _) => words ())
    let read : CnLaw.LawSource.ArticlePosition → Option (List LocatedSourceCandidate) := fun parent => do
      match label.cat.review.bind (·.sourceAddress) with
      | none =>
        let located ← children.mapM fun (_, child) => child parent
        return located.flatten
      | some (article, target) =>
        guard (sourceAddressMatchesRoot root.provision.article root.provision.paragraph (article, target))
        let .sentence _ _ nodes := target | none
        let last ← nodes.getLast?
        guard (parent.child? last == some target)
        let provision := { root.provision with paragraph := target.key }
        let located ← children.mapM fun (_, child) => child target
        return (⟨provision, target, fun _ => String.join (tokens ())⟩ :
          LocatedSourceCandidate) :: located.flatten
    (tokens, read)
  visit.2 position

private def ArticleProjection.locatedCandidates? (projection : ArticleProjection) : Option (List LocatedSourceCandidate) := do
  let sentences ← projection.sentenceSources?
  let located ← (projection.sentences.zip sentences).mapM fun (projected, sentence) => do
    let position := sentence.position
    let children ← projected.tree.inheritedSourceCandidates? sentence.source position
    return (⟨sentence.source.provision, position, fun _ => sentence.source.quotation⟩ :
      LocatedSourceCandidate) :: children
  let all := located.flatten
  let (_, duplicate) := all.foldl (fun (seen, duplicate) row =>
    let key := row.key
    (seen.insert key, duplicate || seen.contains key))
    (({} : Std.HashSet (String × String)), false)
  if duplicate then none else some all

def ArticleProjection.locatedSources? (projection : ArticleProjection) : Option (List LocatedSource) :=
  (projection.locatedCandidates?).map (·.map LocatedSourceCandidate.materialize)


-- Hashing is only an accelerator; the typed position equality still
-- distinguishes distinct source addresses even on a hash collision.
private instance : Hashable CnLaw.LawSource.ArticlePosition :=
  ⟨fun position => hash position.key⟩

deriving instance ReflBEq, LawfulBEq for CnLaw.LawSource.ArticlePosition

private def indexSourceCandidates (rows : List LocatedSourceCandidate) :
    Std.HashMap CnLaw.LawSource.ArticlePosition LocatedSourceCandidate :=
  rows.foldr (fun row table => table.insert row.position row) {}

private theorem indexSourceCandidates_get (rows : List LocatedSourceCandidate)
    (position : CnLaw.LawSource.ArticlePosition) :
    (indexSourceCandidates rows)[position]? = rows.find? (fun row => row.position == position) := by
  induction rows with
  | nil => simp [indexSourceCandidates]
  | cons row rest ih =>
    change ((indexSourceCandidates rest).insert row.position row)[position]? = _
    rw [Std.HashMap.getElem?_insert, ih, List.find?_cons]
    cases h : row.position == position <;> simp_all


/-- A checked lookup for one actual edition and article, not all versions.
It can be reused for arbitrary source positions without revalidating the tree. -/
structure PreparedArticleSources where
  private mk ::
  edition : CnLaw.Edition.Reference
  article : CnLaw.ArticleId
  private locations : Std.HashMap CnLaw.LawSource.ArticlePosition LocatedSourceCandidate
  private sentences : List LocatedSourceCandidate

def ArticleProjection.prepareSourceLookup? (projection : ArticleProjection)
    (edition : CnLaw.Edition.Reference) (article : CnLaw.ArticleId) : Option PreparedArticleSources := do
  let targeted : ArticleProjection := ⟨projection.sentences.filter fun row =>
    let p := row.source.provision
    p.law == .registered edition.instrument && p.edition == edition.key && p.article == article⟩
  let sources ← targeted.locatedCandidates?
  let locations := indexSourceCandidates sources
  -- The selected-source validator already rejects duplicate source keys.
  -- The typed index additionally refuses any loss of a distinct row.
  guard (locations.size == sources.length)
  let sentences := sources.filter fun row => match row.position with
    | .sentence _ _ [] => true
    | _ => false
  return ⟨edition, article, locations, sentences⟩

private def PreparedArticleSources.findPosition? (lookup : PreparedArticleSources)
    (position : CnLaw.LawSource.ArticlePosition) : Option CnLaw.LawSource.SourceText := do
  let paragraphText := fun label =>
    String.join ((lookup.sentences.filter (·.provision.paragraph == label)).map (fun row => row.quotation ()))
  match position with
  | .article =>
    let labels := (lookup.sentences.map (·.provision.paragraph)).eraseDups
    guard (!labels.isEmpty)
    return CnLaw.LawSource.SourceText.inEdition lookup.edition lookup.article position.key
      (String.intercalate "\n" (labels.map paragraphText))
  | .paragraph label =>
    guard (lookup.sentences.any (·.provision.paragraph == label))
    return CnLaw.LawSource.SourceText.inEdition lookup.edition lookup.article position.key (paragraphText label)
  | .sentence .. =>
    let result ← lookup.locations[position]?
    return result.materialize.source

def PreparedArticleSources.findSource? (lookup : PreparedArticleSources)
    (address : String) : Option CnLaw.LawSource.SourceText := do
  let position ← CnLaw.LawSource.ArticlePosition.parse? address
  lookup.findPosition? position

/-- One-shot and reusable lookup share the same validation and lookup functions. -/
def ArticleProjection.findSource? (projection : ArticleProjection)
    (edition : CnLaw.Edition.Reference) (article : CnLaw.ArticleId)
    (address : String) : Option CnLaw.LawSource.SourceText := do
  let position ← CnLaw.LawSource.ArticlePosition.parse? address
  let lookup ← projection.prepareSourceLookup? edition article
  lookup.findPosition? position

def ArticleProjection.findSentenceSource? (projection : ArticleProjection)
    (edition : CnLaw.Edition.Reference) (article : CnLaw.ArticleId)
    (address : String) : Option CnLaw.LawSource.SourceText := do
  let some (.sentence _ _ []) := CnLaw.LawSource.ArticlePosition.parse? address | none
  projection.findSource? edition article address

end CnLaw.Syntax
