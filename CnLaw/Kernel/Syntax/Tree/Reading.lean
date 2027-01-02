import CnLaw.Kernel.Syntax.Tree.Coordination
import Linglib.Syntax.Tree.Runtime
import CnLaw.Kernel.Interpretation.Model
import CnLaw.Kernel.Normative.Conditions

/-! AI: Source-aligned syntax at a legal instant. No parser, legal model projection, or
interpretation precedence is defined here. -/
namespace CnLaw.Syntax

/-- The static bit is precisely Linglib's phrase-kind distinction.
Only consumers of a full constituency tree need its constructors. -/
def phraseKindOfAdjunction (attached : Bool) : PhraseStructure.Tree.PhraseKind :=
  if attached then .adjunction else .projection

theorem phraseKind_roundtrip (kind : PhraseStructure.Tree.PhraseKind) :
    phraseKindOfAdjunction (kind == .adjunction) = kind := by
  cases kind <;> rfl

theorem adjunction_roundtrip (attached : Bool) :
    (phraseKindOfAdjunction attached == .adjunction) = attached := by
  cases attached <;> rfl

def labelIsAdjunct (label : PhraseStructure.Tree.Label Category Word) : Bool :=
  match label with
  | .phrase _ kind => kind == .adjunction
  | _ => false

def labelAttachedPunctuation (linguistic : Category → Option PhraseStructure.Cat)
    (dependency : Category → Option UD.DepRel) (label : PhraseStructure.Tree.Label Category Word) : Bool :=
  match label with
  | .terminal cat _ => linguistic cat == some (.lex .PUNCT) && dependency cat == some .punct
  | _ => false

/-- The direct native child labels determine the same ordered member and
shared-modifier layout for typed and review trees. The caller's eligibility
policy alone may distinguish lexical classes (for mixed observed conditions,
all actual condition classes are eligible). No descendant is projected. -/
def CoordinationLayout.fromLabels? {Category : Type u} {Word : Type v}
    (linguistic : Category → Option PhraseStructure.Cat)
    (dependency : Category → Option UD.DepRel)
    (distribution : Category → AdjunctDistribution)
    (children : List (PhraseStructure.Tree.Label Category Word × Bool)) :
    Option CoordinationLayout :=
  CoordinationLayout.fromChildren? (fun label => match label with
    | .terminal cat _ => linguistic cat
    | _ => none) labelIsAdjunct (fun label => dependency label.cat)
    (fun label => distribution label.cat) children


open CnLaw.LawSource CnLaw.LegalModel CnLaw.TemporalValidity

/-- AI: A phrase's syntactic role, not a declaration of legal effect. -/
inductive PhraseKind where
  | sentence | predicate | modifier | coordination | nominal
  deriving DecidableEq, Repr

/-- AI: One name mapping for syntactic kinds; roles are derived from the tree,
not picked by the review exporter or by matching the word. -/
def PhraseKind.reviewLabel : PhraseKind → String × String
  | .sentence => ("句子", "Sentence")
  | .predicate => ("述谓", "Predicate")
  | .modifier => ("修饰结构", "Modifier phrase")
  | .coordination => ("并列结构", "Coordination phrase")
  | .nominal => ("名词短语", "Noun phrase")

/-- AI: A phrase's own source note and optional typed Lean declaration.
No child model or reading is inherited by this annotation. -/
structure PhraseReview where
  description : String
  model : Option Lean.Name := none
  examples : List (String × Lean.Name) := []
  scope : List (String × String) := []
  termStartsAt : Option Lean.Name := none
  syntaxRef : Option Lean.Name := none
  syntaxCandidates : List LocalSyntaxCandidate := []
  confirmedApposition : Option ConfirmedApposition := none
  /-- The explicitly settled correspondent of this actual member. Its reader
  checks both real argument/member paths, rather than pairing list positions. -/
  pairedWith : Option Lean.Name := none
  adjunctDistribution : AdjunctDistribution := .unresolved
  /-- An explicitly interpreted nonfinite complement or adjunct shares
  the enclosing clause's subject. The kernel validates its attachment
  path; no lexical spelling or default inheritance establishes control. -/
  controlledSubject : Bool := false
  sourceAddress : Option (Option CnLaw.ArticleId × CnLaw.LawSource.ArticlePosition) := none
  deriving Repr

/-- AI: Source display annotations belong to constituents, not to a second
recursive syntax type. The textual yield of the Linglib tree is authoritative. -/
structure ReviewCategory where
  kind : Option PhraseKind := none
  slot : Option Lean.Name := none
  review : Option PhraseReview := none
  linguistic : Option PhraseStructure.Cat := none
  dependency : Option UD.DepRel := none
  deriving Repr

abbrev Tree := PhraseStructure.Tree ReviewCategory String

def Tree.word (text : String) (slot : Option Lean.Name := none) : Tree :=
  PhraseStructure.Tree.terminal { slot } text

def Tree.phrase (kind : PhraseKind) (first : Tree) (rest : List Tree)
    (review : Option PhraseReview := none) : Tree :=
  PhraseStructure.Tree.node { kind := some kind, review } (first :: rest)

def Tree.tokens (tree : Tree) : List String :=
  PhraseStructure.Tree.yield tree

/-- Character offsets in the exact sentence quotation; the end is exclusive. -/
abbrev SourceSpan := Nat × Nat

/-- Compiler-owned constituent geometry. A parent ID is local to this tree,
not a grammatical head, rule identifier, or author-supplied annotation. -/
structure ConstituentSpan where
  id : Nat
  parent : Option Nat
  span : SourceSpan
  phrase : Bool
  deriving DecidableEq, Repr

/-- The same tree used by the review projection provides exact character spans
and immediate parents. No second syntax description is consumed. -/
def Tree.constituentSpans (tree : Tree) : List ConstituentSpan :=
  let walk : Nat → Nat → Option Nat → Nat × Nat × List ConstituentSpan := tree.fold fun label children =>
    fun (offset id : Nat) (parent : Option Nat) =>
      match label with
      | .terminal _ text =>
        let stop := offset + text.length
        (stop, id + 1, [⟨id, parent, (offset, stop), false⟩])
      | other =>
        let (stop, next, descendants) := children.foldl
          (fun (offset, next, nodes) visit =>
            let (stop, after, rows) := visit offset next (some id)
            (stop, after, nodes ++ rows)) (offset, id + 1, [])
        let phrase := match other with | .phrase .. => true | _ => false
        (stop, next, ⟨id, parent, (offset, stop), phrase⟩ :: descendants)
  (walk 0 0 none).2.2

/-- AI: A terminal's exact position and enclosing phrases, from the outermost
phrase to the immediate parent. This is not a claim that the token is the head. -/
structure TokenSyntax where
  span : Nat × Nat
  path : List PhraseKind

private def Tree.tokenSpans (tree : Tree) :
    List (ReviewCategory × String × (Nat × Nat)) := Id.run do
  let mut offset := 0
  let mut result := []
  for (category, word) in PhraseStructure.Tree.terminals tree do
    let next := offset + word.length
    result := (category, word, (offset, next)) :: result
    offset := next
  return result.reverse

def Tree.tokenSyntax (tree : Tree) : List TokenSyntax := Id.run do
  let paths := tree.fold fun label children => fun (parents : List PhraseKind) =>
    match label with
    | .terminal _ _ => [parents.reverse]
    | .phrase category _ =>
      let inside := category.kind.elim parents (· :: parents)
      children.flatMap (· inside)
    | .trace _ _ | .bind _ _ => children.flatMap (· parents)
  return (tree.tokenSpans.zip (paths [])).map fun ((_, _, span), path) => ⟨span, path⟩

/-- AI: Exact Unicode-scalar span; absent or ambiguous slots do not become UI marks. -/
def Tree.uniqueSlotSpan? (tree : Tree) (slot : Lean.Name) : Option (Nat × Nat) :=
  match tree.tokenSpans.filterMap (fun (category, _, span) =>
    if category.slot == some slot then some span else none) with
  | [(first, last)] => if first < last then some (first, last) else none
  | _ => none

/-- AI: A named semantic slot and its immediate grammatical role, not inferred from the surface word. -/
structure Anchor where
  slot : Lean.Name
  role : PhraseKind
  deriving DecidableEq, Repr

def Tree.anchors (tree : Tree) (parent : PhraseKind := .sentence) : List Anchor :=
  let visit := tree.fold fun label children => fun (parent : PhraseKind) =>
    match label with
    | .terminal category _ => category.slot.toList.map (⟨·, parent⟩)
    | .phrase category _ => children.flatMap (· (category.kind.getD parent))
    | .bind _ _ | .trace _ _ => children.flatMap (· parent)
  visit parent

/-- AI: An existing reading paired with a tree whose leaves reconstruct its exact quotation. -/
structure ReadingTree where
  reading : ConceptReading
  tree : Tree
  exactText : String.join tree.tokens = reading.source.quotation

/-- AI: Reuse a tree with same-text edition anchors; changed quotations are not accepted. -/
def ReadingTree.bind? (tree : Tree) (reading : ConceptReading) : Option ReadingTree :=
  if exactText : String.join tree.tokens = reading.source.quotation then
    some ⟨reading, tree, exactText⟩
  else none

/-- AI: A typed semantic projection uses a uniquely anchored slot of the expected role.
The selected reading supplies the source, not the declaration holding the field value. -/
def ReadingTree.project? (entry : ReadingTree) (slot : Lean.Name) (role : PhraseKind)
    (value : Value) : Option (LegalModel Value) :=
  match entry.tree.anchors.filter (fun anchor => anchor.slot == slot) with
  | [anchor] => if anchor.role = role then some ⟨entry.reading, value⟩ else none
  | _ => none

/-- AI: Use the repository's legal clock for the source window and give the reading policy
the original instant. Multiple matching candidates remain visible; never elect a winner. -/
def treesAt (trees : List ReadingTree)
    (windows : Provision → Option RecordedWindow) (clock : EditionClock Instant)
    (readingAt : ConceptReading → Instant → Bool) (instant : Instant) : List ReadingTree :=
  trees.filter fun entry =>
    sourceInForceAt windows clock instant entry.reading.source &&
      readingAt entry.reading instant

theorem treesAt_sound {trees : List ReadingTree} {windows : Provision → Option RecordedWindow}
    {clock : EditionClock Instant} {readingAt : ConceptReading → Instant → Bool}
    {instant : Instant} {entry : ReadingTree} (h : entry ∈ treesAt trees windows clock readingAt instant) :
    entry ∈ trees ∧ sourceInForceAt windows clock instant entry.reading.source = true ∧
      readingAt entry.reading instant = true := by
  simpa [treesAt, List.mem_filter, Bool.and_eq_true] using h

end CnLaw.Syntax
