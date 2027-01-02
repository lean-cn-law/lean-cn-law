import Linglib.Semantics.ClauseLinking.Basic
import Linglib.Syntax.Tree.Runtime
import Linglib.Core.Data.RoseTree.AddressRuntime
import Linglib.Syntax.Projection.Head
import Linglib.Syntax.Tree.Cat.Basic
import Linglib.Data.UD.DepRel.Basic
import CnLaw.Kernel.Quantitative.VotingThreshold
import CnLaw.Kernel.Syntax.Tree.Reading
import CnLaw.Kernel.Syntax.Model.Sentence
import CnLaw.Kernel.Source.EditionBindings
import CnLaw.Kernel.Temporal.Query
import CnLaw.Kernel.Metadata.Declarations
import CnLaw.Kernel.Interpretation.Authority.CitedSelection

namespace CnLaw.Syntax

open CnLaw.LegalModel

/-- AI: A node's model and presentation are produced by the same typed projection. -/
structure GeneratedNodeModel where
  Value : Type
  model : LegalModel Value

structure LeafProjection where
  anchor : Anchor
  review : ReviewTypeBinding
  generate : ReadingTree → (Instant : Type) → Option GeneratedNodeModel

inductive Layout where
  | token (slot : Option Lean.Name := none)
  | anchored (expected : Anchor)
  | projected (projection : LeafProjection)
  | span (count : Nat)
  | native (category : PhraseStructure.Cat) (kind : Option PhraseStructure.Tree.PhraseKind)
      (layout : Layout) (review : Option PhraseReview := none) (dependency : Option UD.DepRel := none)
  | phrase (kind : PhraseKind) (children : List Layout) (review : Option PhraseReview := none)
  deriving Inhabited

mutual
  def Layout.fill (layout : Layout) (tokens : List String) : Option (List Tree × List String) :=
    match layout, tokens with
    | .token slot, text :: rest => some ([.word text slot], rest)
    | .token _, [] => none
    | .anchored expected, text :: rest => some ([.word text (some expected.slot)], rest)
    | .anchored _, [] => none
    | .projected projection, text :: rest => some ([.word text (some projection.anchor.slot)], rest)
    | .projected _, [] => none
    | .native category kind layout note dependency, xs => do
      let ([RoseTree.node label children], tail) ← layout.fill xs | none
      let label : PhraseStructure.Tree.Label ReviewCategory String := match label with
        | .terminal c word => .terminal { c with linguistic := some category, dependency, review := note.orElse fun _ => c.review } word
        | .phrase c old => .phrase { c with linguistic := some category, dependency } (kind.getD old)
        | .trace n c => .trace n { c with linguistic := some category }
        | .bind n c => .bind n { c with linguistic := some category }
      return ([RoseTree.node label children], tail)
    | .span count, xs =>
      if count ≤ xs.length then some ((xs.take count).map (fun text => .word text), xs.drop count)
      else none
    | .phrase kind children note, xs => do
      let (trees, tail) ← Layout.fillList children xs
      let first :: rest := trees | none
      return ([.phrase kind first rest note], tail)
  def Layout.fillList (layouts : List Layout) (tokens : List String) :
      Option (List Tree × List String) :=
    match layouts with
    | [] => some ([], tokens)
    | first :: rest => do
      let (left, tail) ← first.fill tokens
      let (right, remaining) ← Layout.fillList rest tail
      return (left ++ right, remaining)
end

mutual
  def Layout.requiredAnchors : Layout → List Anchor
    | .anchored expected => [expected]
    | .projected projection => [projection.anchor]
    | .native _ _ layout _ _ => layout.requiredAnchors
    | .phrase _ children _ => Layout.requiredAnchorsList children
    | _ => []
  def Layout.requiredAnchorsList : List Layout → List Anchor
    | [] => []
    | first :: rest => first.requiredAnchors ++ Layout.requiredAnchorsList rest
end

def Layout.tree? (layout : Layout) (tokens : List String) : Option Tree := do
  let ([tree], []) ← layout.fill tokens | none
  if layout.requiredAnchors.all (fun expected =>
      tree.anchors.filter (fun anchor => anchor.slot == expected.slot) == [expected]) then
    some tree else none

mutual
  def Layout.indexedProjections (layout : Layout) (n : Nat) : Nat × List (Nat × LeafProjection) :=
    match layout with
    | .projected projection => (n + 1, [(n, projection)])
    | .token _ | .anchored _ => (n + 1, [])
    | .native _ _ layout _ _ => layout.indexedProjections n
    | .span count => (n + count, [])
    | .phrase _ children _ => Layout.indexedProjectionsList children n
  def Layout.indexedProjectionsList (layouts : List Layout) (n : Nat) :
      Nat × List (Nat × LeafProjection) :=
    match layouts with
    | [] => (n, [])
    | first :: rest =>
      let (k, left) := first.indexedProjections n
      let (stop, right) := Layout.indexedProjectionsList rest k
      (stop, left ++ right)
end

private def mapReviewValues (build : Nat → Component → Component)
    (n : Nat) : List (SourceComponent Component) → List (SourceComponent Component)
  | [] => []
  | x :: xs => { x with value := build n x.value } :: mapReviewValues build (n + 1) xs

private theorem mapReviewValues_keepsText (build : Nat → Component → Component)
    (n : Nat) (components : List (SourceComponent Component)) :
    (mapReviewValues build n components).map SourceComponent.text =
      components.map SourceComponent.text := by
  induction components generalizing n with
  | nil => rfl
  | cons x xs ih => simp [mapReviewValues, ih]

private theorem mapReviewValues_keepsNonempty (build : Nat → Component → Component)
    (n : Nat) (components : List (SourceComponent Component)) :
    (mapReviewValues build n components).all (fun c => !c.text.isEmpty) =
      components.all (fun c => !c.text.isEmpty) := by
  induction components generalizing n with
  | nil => rfl
  | cons x xs ih => simp [mapReviewValues, ih]

/-- AI: Install the model's generated review value at the same leaf position. Authors
supply the original review text but do not restate the leaf's semantic projection. -/
def Layout.bindReview (layout : Layout) (put : ReviewTypeBinding → Component → Component)
    (mapping : OrderedSourceMapping base Component) : OrderedSourceMapping base Component :=
  let nodes := (layout.indexedProjections 0).2
  let build := fun index component =>
    match nodes.find? (fun row => row.1 == index) with
    | some (_, projection) => put projection.review component
    | none => component
  ⟨mapReviewValues build 0 mapping.components,
    (mapReviewValues_keepsNonempty build 0 mapping.components).trans mapping.nonempty,
    congrArg String.join (mapReviewValues_keepsText build 0 mapping.components) |>.trans mapping.exactQuotation⟩

/-- AI: A reference keeps its typed value without making the containing article heterogeneous
at the type of its top-level query. -/
structure ArticleFieldUse where
  Value : Type
  reference : ClauseFieldUse Value
  slot : Lean.Name
  readingId : String
  readingLabel : String

/-- AI: A reference has an explicit anchor and belongs to one reading, not every model
sharing the same spelling. The identifier is the existing interpretation candidate's ID. -/
def ArticleFieldUse.of {Value : Type} (slot : Lean.Name)
    (reading : LegalModel (CnLaw.Interpretation.Candidate Case))
    (reference : ClauseFieldUse Value) : ArticleFieldUse :=
  ⟨Value, reference, slot, reading.expected.id, reading.reading.conclusion⟩

/-- AI: A typed subreading retained from a named candidate, not a synthetic parser interpretation. -/
structure ArticleSubreading where
  id : String
  Value : Type
  model : LegalModel Value

def ArticleSubreading.ofCandidate (model : LegalModel (CnLaw.Interpretation.Candidate Case)) :
    ArticleSubreading := ⟨model.expected.id, _, model⟩

end CnLaw.Syntax
