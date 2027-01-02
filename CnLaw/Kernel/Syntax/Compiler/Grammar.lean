import Lean.Parser.Command
import CnLaw.Kernel.Normative.Conditions
import CnLaw.Kernel.Syntax.Tree.Coordination.Basic
import CnLaw.Kernel.Syntax.Tree.Predication.Basic
import CnLaw.Kernel.Syntax.Tree.Adposition

/-! The shared article parser and pure source-structure helpers. Both
the authored-structure checker and the compiler use the same syntax and
coordination decisions, without importing the elaboration implementation. -/
namespace CnLaw.Syntax
open Lean

syntax (name := articleExportTerm) "export_term " ident (&" models " term:max)? " => " term : term
syntax (name := articleExportTermParts) "export_term " ident "[" str,+ "]" " => " term : term
syntax (name := articleRegisterTermModels)
  "register_term_models " term:max &" models " term:max " => " term : term
syntax "use_term " term:max (" => " term)? : term
declare_syntax_cat articleSentenceSpec
declare_syntax_cat generatedModelOutput
syntax (name := articleUseModel) "use_term " ident " as " (generatedModelOutput)? ident
  (&" only " "[" term:max,+ "]" (&" default " term:max)?)? (" => " term)? : term

-- The containing tree marks lexical bindings during lowering.
def articleModelIntro := Lean.Parser.nonReservedSymbol "model" (includeIdent := true)

-- The model's optional comma annotation must be local to its own position.
-- A lesser-indented comma belongs to the enclosing phrase, even when the
-- display-only `=>` tail of this last child is omitted.
syntax (name := articleNodeModel) withPosition(
  atomic(articleModelIntro (generatedModelOutput)? ident (":" term)? " := ") term:max
  (" at_slot " term:max)? (colGt "," term:max)? (" => " term)?) : term

syntax "owned_organization_word% " str " in " term : term

declare_syntax_cat articleEditionScope
syntax " inserted_from " term:max (&" through " term:max)? : articleEditionScope
syntax " retained_from " term:max (&" through " term:max)? : articleEditionScope
declare_syntax_cat articleIndentedLine
declare_syntax_cat articleNodeWindow (behavior := symbol)
syntax (name := articleNodeWindowRetainedFrom)
  &" retained_from " term:max (&" through " term:max)? : articleNodeWindow
syntax (name := articleNodeWindowThrough) &" through " term:max : articleNodeWindow
syntax (name := articleWindowedLeaf) "|" ident str ("." ident)?
  articleNodeWindow (" => " term)? : articleIndentedLine
syntax (name := articleCollectedTerm) "|" ident str (articleNodeWindow)? " use_term " ident
  (colGt "," term:max)? : articleIndentedLine
syntax (name := articleWrittenLeaf) "|" ident str ("." ident)? : articleIndentedLine
syntax (name := articleNamedLeaf) "|" ident str ("." ident)? (articleNodeWindow)?
  &"as " ident (colGt "," term:max)? : articleIndentedLine

syntax (name := articleWrittenReviewedLeaf) "|" ident str ("." ident)?
  (&" export_term " ident)? " => " term : articleIndentedLine
-- A lexical node may point to one local relation.
-- Only distinct, reused source anchors need an explicit slot.
syntax (name := articleWrittenLinkedLeaf) "|" ident str "[" ident "]"
  (&" at_slot " ident)? colGt "," term:max : articleIndentedLine
-- An empty reference is an explicit request for the direct parent's relation.
-- It is never inferred from the POS or spelling of the leaf.
syntax (name := articleParentRelationLeaf) "|" ident str "[" "]"
  (articleNodeWindow)? (&" at_slot " ident)? (colGt "," term:max)? : articleIndentedLine
-- [-n] starts from the same parent as [] and climbs n more tree edges.
syntax (name := articleAncestorRelationLeaf) "|" ident str "[" "-" num "]"
  (colGt "," term:max)? : articleIndentedLine
syntax (name := articleWrittenFieldsLeaf) "|" ident str ("." ident)?
  colGt "," term:max : articleIndentedLine
syntax "|" ident "⟨" term "⟩" : articleIndentedLine
declare_syntax_cat articleSourceNumber
syntax num : articleSourceNumber
syntax str : articleSourceNumber
-- The unnumbered instrument body is a source identity, not article zero.
def articleBodyKeyword := Lean.Parser.nonReservedSymbol "body" (includeIdent := true)
syntax (name := articleBodySourceNumber) articleBodyKeyword : articleSourceNumber

declare_syntax_cat articleSourceWindow (behavior := both)
syntax &" retained_from " term:max (&" through " term:max)? : articleSourceWindow

declare_syntax_cat articleSourceParagraph
syntax str : articleSourceParagraph
syntax (name := articleSourceParagraphWindows) atomic(
  str articleSourceWindow
  (ppLine colGt &" source " (atomic(articleSourceNumber lookahead(str)))? str articleSourceWindow)+) : articleSourceParagraph

-- Contextual keywords here leave ordinary Lean identifiers available.
declare_syntax_cat articlePhraseExport (behavior := both)
syntax (name := articlePhraseSource) &"source " atomic(articleSourceNumber lookahead(str)) articleSourceParagraph : articlePhraseExport
syntax (name := articleRelativePhraseSource) &"source " articleSourceParagraph : articlePhraseExport
syntax &"condition" (ppSpace ident)? : articlePhraseExport
syntax (name := articleRetainedPhraseCategory) &"category " ident ("." ident)* articleNodeWindow : articlePhraseExport
syntax &"as " ident (" : " term:max)? : articlePhraseExport
-- A phrase and a leaf accept the same typed-model annotation grammar.
syntax articleModelIntro ident (" : " term)? " := " term:max : articlePhraseExport
syntax articleModelIntro ident : articlePhraseExport
syntax &"export_term " ident ("[" str,+ "]")? : articlePhraseExport
syntax "use_term " ident : articlePhraseExport
syntax (name := articleIndentedPhrase) withPosition(
  "|" ident ("." ident)* (articleNodeWindow)?
  articlePhraseExport* ("(" ident " := " term ")")?
  colGt many1Indent(ppLine colEq articleIndentedLine)
  (colGt "," term:max)?) : articleIndentedLine

-- A review belongs to the node, not to its last child. Accept it next to
-- the header and lower it to the same canonical source-node representation.
declare_syntax_cat articleHeadingReview
syntax "," term:max : articleHeadingReview
syntax (name := articleHeadingReviewedPhrase) withPosition(
  "|" ident ("." ident)* (articleNodeWindow)?
  articlePhraseExport* ("(" ident " := " term ")")?
  colGt articleHeadingReview colGt many1Indent(ppLine colEq articleIndentedLine)) : articleIndentedLine

syntax (name := articleSourceAddressInForce) withPosition(
  "|" &"S" ident &" source " articleSourceNumber articleSourceParagraph (articleEditionScope)?
  (articleModelIntro ident (":" term:max)? (" := " term:max)?)?
  colGt many1Indent(ppLine colEq articleIndentedLine)) : articleSentenceSpec

syntax (name := articleDeclaredSourceModel) withPosition(
  "|" &"S" ident &" source " articleSourceNumber articleSourceParagraph term:max (articleEditionScope)?
  colGt many1Indent(ppLine colEq articleIndentedLine)) : articleSentenceSpec

syntax (name := articleInheritedSourceAddress) withPosition(
  "|" &"S" ident &" source " articleSourceParagraph (articleEditionScope)?
  colGt many1Indent(ppLine colEq articleIndentedLine)) : articleSentenceSpec

syntax (name := articleInheritedSourceModel) withPosition(
  "|" &"S" ident &" source " articleSourceParagraph term:max (articleEditionScope)?
  colGt many1Indent(ppLine colEq articleIndentedLine)) : articleSentenceSpec

-- Macro-only forms after resolving the author's source coordinate.
-- Neither form belongs to the author-facing sentence category.
declare_syntax_cat loweredArticleSentence
syntax (name := articleSourceAddressAtRoot) withPosition(
  "|" &"S" ident &" source " term:max articleSourceNumber articleSourceParagraph (articleEditionScope)?
  colGt many1Indent(ppLine colEq articleIndentedLine)) : loweredArticleSentence

syntax (name := articleSourceAtRoot) withPosition(
  "|" &"S" ident &" source " term:max (articleEditionScope)?
  colGt many1Indent(ppLine colEq articleIndentedLine)) : loweredArticleSentence

declare_syntax_cat articleRootSource
syntax articleSourceNumber : articleRootSource
syntax (name := articleRootSourceWindows) atomic(
  articleSourceNumber articleSourceWindow
  (ppLine colGt &" source " articleSourceNumber articleSourceWindow)+) : articleRootSource

syntax (name := formalizedArticleCmd) "formalized_article " ident
  (" retained_from " term:max (&" through " term:max)? (" in " ident " with_windows " term)?)?
  (&" source " articleRootSource)? " where " articleSentenceSpec+ : command

/-- Normalize author review placement before any structure, model,
condition or style analysis. The review's original source span is kept. -/
partial def normalizeArticleReviewOrder (s : Syntax) : Syntax :=
  match s with
  | .node info kind args =>
    let args := args.map normalizeArticleReviewOrder
    if kind == `CnLaw.Syntax.articleHeadingReviewedPhrase then
      .node info `CnLaw.Syntax.articleIndentedPhrase
        (args.extract 0 6 ++ #[args[7]!, mkNullNode args[6]!.getArgs])
    else .node info kind args
  | _ => s

def nativeCategory? (tag : Name) : Option PhraseStructure.Cat :=
  match tag with
  | `S => some .S
  | `NOUN => some (.lex .NOUN)
  | `PROPN => some (.lex .PROPN)
  | `VERB => some (.lex .VERB)
  | `AUX => some (.lex .AUX)
  | `ADJ => some (.lex .ADJ)
  | `DET => some (.lex .DET)
  | `NUM => some (.lex .NUM)
  | `ADV => some (.lex .ADV)
  | `PRON => some (.lex .PRON)
  | `ADP => some (.lex .ADP)
  | `CCONJ => some (.lex .CCONJ)
  | `SCONJ => some (.lex .SCONJ)
  | `INTJ => some (.lex .INTJ)
  | `PART => some (.lex .PART)
  | `X => some (.lex .X)
  | `SYM => some (.lex .SYM)
  | `PUNCT => some (.lex .PUNCT)
  | _ => none


def nativeDependency? (tag : Name) : Option UD.DepRel :=
  match tag with
  | `acl => some .acl
  | `advcl => some .advcl
  | `advmod => some .advmod
  | `amod => some .amod
  | `appos => some .appos
  | `aux => some .aux
  | `case => some .case
  | `cc => some .cc
  | `ccomp => some .ccomp
  | `clf => some .clf
  | `compound => some .compound
  | `conj => some .conj
  | `cop => some .cop
  | `csubj => some .csubj
  | `dep => some .dep
  | `det => some .det
  | `discourse => some .discourse
  | `dislocated => some .dislocated
  | `expl => some .expl
  | `fixed => some .fixed
  | `flat => some .flat
  | `goeswith => some .goeswith
  | `iobj => some .iobj
  | `list => some .list
  | `mark => some .mark
  | `nmod => some .nmod
  | `nsubj => some .nsubj
  | `nummod => some .nummod
  | `obj => some .obj
  | `obl => some .obl
  | `orphan => some .orphan
  | `parataxis => some .parataxis
  | `punct => some .punct
  | `reparandum => some .reparandum
  | `root => some .root
  | `vocative => some .vocative
  | `xcomp => some .xcomp
  | _ => none


private def directMarks (line : TSyntax `articleIndentedLine) : Array Name :=
  match line with
  | `(articleIndentedLine| | $_tag:ident $_text:str $[. $dep:ident]? $_window:articleNodeWindow
      $[=> $_review:term]?) => dep.toArray.map (·.getId)
  | `(articleIndentedLine| | $_tag:ident $_text:str $[. $dep:ident]?) => dep.toArray.map (·.getId)
  | `(articleIndentedLine| | $_tag:ident $_text:str $[. $dep:ident]? , $_note:term) =>
    dep.toArray.map (·.getId)
  | `(articleIndentedLine| | $_tag:ident $_text:str $[. $dep:ident]? $[export_term $_id:ident]? => $_val:term) =>
    dep.toArray.map (·.getId)
  | `(articleIndentedLine| | $_tag:ident $[. $marks:ident]* $[$_window:articleNodeWindow]? $_exports:articlePhraseExport* $[($_name:ident := $_model:term)]? $_children:articleIndentedLine* $[, $_note:term]?) =>
    marks.map (·.getId)
  | _ => #[]

def directConjunct (line : TSyntax `articleIndentedLine) : Bool :=
  (directMarks line).contains `conj

def hasGrammarRelation (marks : Array (TSyntax `ident))
    (children : Array (TSyntax `articleIndentedLine)) : Bool :=
  marks.any (·.getId == `adjunction) || children.any directConjunct

partial def containsVersionedNode (stx : Syntax) : Bool :=
  stx.isOfKind `CnLaw.Syntax.articleNodeWindowRetainedFrom ||
    stx.isOfKind `CnLaw.Syntax.articleNodeWindowThrough ||
    stx.isOfKind `CnLaw.Syntax.articleSourceParagraphWindows ||
    stx.getArgs.any containsVersionedNode

partial def hasStablePrinting (line : TSyntax `articleIndentedLine) : Bool :=
  match line with
  | `(articleIndentedLine| | $_tag:ident $[. $_marks:ident]* $[$window:articleNodeWindow]? $_exports:articlePhraseExport* $[($_name:ident := $_relation:term)]? $children:articleIndentedLine* $[, $_review:term]?) =>
    window.isNone && children.any hasStablePrinting
  | _ => !containsVersionedNode line.raw

/-- A single group has one head. Only the final separator may be a
coordinator. No surface token determines grouping or legal meaning.
An unmarked collection additionally needs uniform, fixed lexical members. -/
private def simpleCoordination (children : Array (TSyntax `articleIndentedLine))
    (unmarked : Option Name := none) (stable : Bool := true) : Bool :=
  children.size >= 3 && children.size % 2 == 1 &&
    children.toList.zipIdx.all fun (child, index) =>
      let pos := child.raw[1].getId
      if index % 2 == 0 then
        match unmarked with
        | some tag => pos == tag && child.raw.isOfKind `CnLaw.Syntax.articleWrittenReviewedLeaf &&
            child.raw[3].getArgs.isEmpty
        | none => ![`CCONJ, `PUNCT].contains pos && directConjunct child == (index != 0) &&
            (!stable || hasStablePrinting child)
      else
        pos == (if index + 2 == children.size then `CCONJ else `PUNCT) &&
          !containsVersionedNode child.raw &&
          (unmarked.isNone || ((child.raw.isOfKind `CnLaw.Syntax.articleWrittenLeaf ||
            child.raw.isOfKind `CnLaw.Syntax.articleWrittenReviewedLeaf ||
            child.raw.isOfKind `CnLaw.Syntax.articleWrittenFieldsLeaf) && child.raw[3].getArgs.isEmpty))

/-- The explicit logical choice of a native nominal uses the same
authored coordination shape as ordinary lexical groups. Its realized
member paths are resolved later by the native coordination layout. -/
def nominalChoiceMembers? (children : Array (TSyntax `articleIndentedLine)) :
    Option (Array Bool) := do
  guard (simpleCoordination children (stable := false))
  let operands := children.mapIdx fun index child =>
    index % 2 == 0 && [`NOUN,`PROPN,`PRON].contains child.raw[1].getId
  guard ((operands.filter id).size == (children.size + 1) / 2)
  return operands

private def flatCollection (line : Syntax) : Bool := Id.run do
  unless line.isOfKind `CnLaw.Syntax.articleIndentedPhrase do return false
  let `(articleIndentedLine| | $tag:ident $[. $_marks:ident]* $specs:articlePhraseExport* $children:articleIndentedLine* $[, $_:term]?) :=
    (⟨line⟩ : TSyntax `articleIndentedLine) | return false
  let #[collection] := specs.filter (fun x => x.raw[0].getAtomVal != "condition") | return false
  let `(articlePhraseExport| as $_:ident) := collection | return false
  return [`NOUN, `VERB].contains tag.getId && !containsVersionedNode line &&
    (simpleCoordination children (some tag.getId) ||
      (tag.getId == `NOUN && simpleCoordination children (some `PROPN)))

def inferCollectedDependencies (line : Syntax) : Syntax := Id.run do
  unless flatCollection line do return line
  -- Preserve the original tokens, term exports, evidence and source locations.
  let parts := line[6].getArgs.mapIdx fun i child =>
    if i == 0 || i % 2 == 1 then child else
      child.setArg 3 (mkNullNode #[mkAtomFrom child ".", mkIdentFrom child `conj])
  return line.setArg 6 (line[6].setArgs parts)

/-- Only structural words marked by the direct phrase's attachment
can omit a grammatical link. A named projection is a different
choice. A version-specific conjunct alone cannot license a stable link. -/
def directGrammarMarker (owner : Syntax) (pos : Name) : Bool :=
  match (⟨owner⟩ : TSyntax `articleIndentedLine) with
  | `(articleIndentedLine| | $_:ident $[. $marks:ident]* $[$_:articleNodeWindow]? $_:articlePhraseExport* $children:articleIndentedLine* $[, $_:term]?) =>
    [`PART, `ADP, `DET, `AUX].contains pos && marks.any (·.getId == `adjunction)
  | _ => false

private def rawCoordinationLayout (parent : UD.UPOS)
    (children : Array (TSyntax `articleIndentedLine)) : Option CoordinationLayout :=
  let category := fun (line : TSyntax `articleIndentedLine) => nativeCategory? line.raw[1].getId
  let terminal := fun (line : TSyntax `articleIndentedLine) => if line.raw[2].isStrLit?.isSome then category line else none
  let adjunct := fun (line : TSyntax `articleIndentedLine) => (directMarks line).contains `adjunction
  let dependency := fun (line : TSyntax `articleIndentedLine) => (directMarks line).toList.findSome? nativeDependency?
  let members := children.toList.map fun c => (c, (category c).any fun c =>
    match c with | .lex pos => coordinationCompatible parent pos | .S => false)
  CoordinationLayout.fromChildren? terminal adjunct dependency (fun _ => .unresolved) members

/-- An ordinary coordinator's structural coverage uses the same direct
native coordination layout as the runtime reader. Unlike typed collection
syntax, punctuation may occur at a real member boundary. The exact marker
must be between actual members; neither free-standing discourse markers nor
an unresolved shared suffix argument are licensed by this check. -/
def directCoordinationMarker (owner child : Syntax) : Bool := Id.run do
  let `(articleIndentedLine| | $tag:ident $[. $_marks:ident]* $[$_:articleNodeWindow]?
      $_:articlePhraseExport* $children:articleIndentedLine* $[, $_:term]?) :=
    (⟨owner⟩ : TSyntax `articleIndentedLine) | return false
  let `(articleIndentedLine| | $marker:ident $_:str) :=
    (⟨child⟩ : TSyntax `articleIndentedLine) | return false
  unless marker.getId == `CCONJ do return false
  let some (.lex parent) := nativeCategory? tag.getId | return false
  let parent := if [.PROPN,.PRON].contains parent then UD.UPOS.NOUN else parent
  unless [UD.UPOS.NOUN,.VERB,.ADJ,.ADV,.ADP,.NUM].contains parent do return false
  unless child.getPos?.isSome && children.all (fun c => !containsVersionedNode c.raw) do return false
  let some markerIndex := children.findIdx? (fun c => c.raw.getPos? == child.getPos? &&
    c.raw.getTailPos? == child.getTailPos?) | return false
  let some layout := rawCoordinationLayout parent children | return false
  return layout.members.any (· < markerIndex) && layout.members.any (markerIndex < ·)

/-- One actual lexical spelling may be the complete spelling of its
parent's explicit source citation. This does not resolve that citation
or manufacture a separate model for its only child. A competing local
binding, sibling, category or source window must not inherit coverage. -/
def directCitationSpelling (owner child : Syntax) : Bool := Id.run do
  let `(articleIndentedLine| | $tag:ident $[. $_:ident]* $[$_:articleNodeWindow]?
      $specs:articlePhraseExport* $children:articleIndentedLine* $[, $note:term]?) :=
    (⟨owner⟩ : TSyntax `articleIndentedLine) | return false
  let #[spec] := specs | return false
  let `(articlePhraseExport| use_term $target:ident) := spec | return false
  let #[actual] := children | return false
  let `(articleIndentedLine| | $pos:ident $_:str) :=
    (⟨child⟩ : TSyntax `articleIndentedLine) | return false
  return note.isNone && !target.getId.isAnonymous && tag.getId == pos.getId &&
    child.getPos?.isSome && child.getPos? == actual.raw.getPos? &&
    child.getTailPos? == actual.raw.getTailPos?

private def syntaxSameOccurrence (a b : TSyntax `articleIndentedLine) : Bool :=
  a.raw.getPos?.isSome && a.raw.getPos? == b.raw.getPos? &&
    a.raw.getTailPos? == b.raw.getTailPos?

private def directPredicateParts (owner : Syntax) : Option (Array (TSyntax `articleIndentedLine)) :=
  if [`CnLaw.Syntax.articleSourceAddressInForce,`CnLaw.Syntax.articleInheritedSourceAddress,
      `CnLaw.Syntax.articleDeclaredSourceModel,`CnLaw.Syntax.articleInheritedSourceModel].contains
        owner.getKind then
    some (owner.getArgs.back!.getArgs.map (fun c => ⟨c⟩))
  else
    match (⟨owner⟩ : TSyntax `articleIndentedLine) with
    | `(articleIndentedLine| | $tag:ident $[. $_:ident]* $[$_:articleNodeWindow]?
        $_:articlePhraseExport* $children:articleIndentedLine* $[, $_:term]?) =>
      if [`S,`VERB].contains tag.getId then some children else none
    | _ => none

/-- A supplied registered-edition projection selects actual direct children.
Unknown source geometry is never considered covered. Without it, retain
the existing conservative all-versioned rejection. -/
private def selectedGeometryChildren (children : Array (TSyntax `articleIndentedLine))
    (active : Option (Syntax → Option Bool)) : Option (Array (TSyntax `articleIndentedLine)) := do
  match active with
  | none =>
    guard (!(children.any (fun c => containsVersionedNode c.raw)))
    return children
  | some select =>
    let marked ← children.toList.mapM (fun c => (select c.raw).map (fun keep => (c, keep)))
    return (marked.filterMap fun (c, keep) => if keep then some c else none).toArray

private def syntaxCopularLayout? (owner : Syntax)
    (active : Option (Syntax → Option Bool) := none) :
    Option (CopularLayout (TSyntax `articleIndentedLine)) := do
  let children ← directPredicateParts owner
  let children ← selectedGeometryChildren children active
  let category := fun (c : TSyntax `articleIndentedLine) => nativeCategory? c.raw[1].getId
  let dependency := fun c => (directMarks c).toList.findSome? nativeDependency?
  let adjunct := fun c => (directMarks c).contains `adjunction
  let terminal := fun (c : TSyntax `articleIndentedLine) => c.raw[2].isStrLit?.isSome
  (CopularLayout.fromChildren category dependency adjunct terminal syntaxSameOccurrence
    children.toList true).toOption

/-- A bare copula is covered by an actual direct predication, not a
lexical model or a typed legal modality. The shared layout may retain
an absent subject without inferring one; versioned children fail closed. -/
def directCopulaMarker (owner child : Syntax)
    (active : Option (Syntax → Option Bool) := none) : Bool := Id.run do
  let `(articleIndentedLine| | $tag:ident $_:str . $role:ident) :=
    (⟨child⟩ : TSyntax `articleIndentedLine) | return false
  unless tag.getId == `AUX && role.getId == `cop do return false
  let some layout := syntaxCopularLayout? owner active | return false
  return syntaxSameOccurrence layout.copula ⟨child⟩

/-- An explicitly marked discourse particle belongs to a checked copular
assertion or to its actual clause/verb complement. It does not assert an
independent event, duplicate a model, or license an unmarked particle. -/
def directCopularDiscourse (outer owner child : Syntax)
    (active : Option (Syntax → Option Bool) := none) : Bool := Id.run do
  let `(articleIndentedLine| | $tag:ident $_:str . $role:ident) :=
    (⟨child⟩ : TSyntax `articleIndentedLine) | return false
  unless tag.getId == `PART && role.getId == `discourse do return false
  if let some layout := syntaxCopularLayout? owner active then
    if layout.modifiers.any (fun part => syntaxSameOccurrence part ⟨child⟩) then return true
  let some layout := syntaxCopularLayout? outer active | return false
  unless [CopularComplementKind.clausal,.verbal].contains layout.kind &&
      syntaxSameOccurrence layout.complement ⟨owner⟩ do return false
  let some children := directPredicateParts owner | return false
  let some children := selectedGeometryChildren children active | return false
  let content := children.filter (fun c => c.raw[1].getId != `PUNCT)
  let some tail := content.back? | return false
  unless syntaxSameOccurrence tail ⟨child⟩ &&
      (content.filter (fun c => (directMarks c).contains `discourse)).size == 1 do return false
  let predicates := content.filter (fun c => [`VERB,`ADJ].contains c.raw[1].getId &&
    (directMarks c).isEmpty)
  -- A clause may contain multiple genuine predicates; its final particle
  -- qualifies the entire complement, not a guessed individual event.
  return if layout.kind == .verbal then predicates.size == 1 else !predicates.isEmpty

/-- A named collective adverb is attached to an actual single subject and
governing predicate of its direct scope. The caller separately checks its
explicit typed distribution annotation; no surrounding group may donate it. -/
def directCollectiveModifier (owner child : Syntax) : Bool := Id.run do
  let `(articleIndentedLine| | $tag:ident $_:str . $role:ident as $_:ident , $_:term) :=
    (⟨child⟩ : TSyntax `articleIndentedLine) | return false
  unless tag.getId == `ADV && role.getId == `advmod do return false
  let some children := directPredicateParts owner | return false
  unless !children.any (fun c => containsVersionedNode c.raw) do return false
  let some index := children.findIdx? (fun c => syntaxSameOccurrence c ⟨child⟩) | return false
  let dependency := fun c => (directMarks c).toList.findSome? nativeDependency?
  let .ok (some subject) := CopularLayout.subjectFor dependency children.toList | return false
  let heads := children.zipIdx.filter fun (c,_) =>
    [`VERB,`ADJ].contains c.raw[1].getId && (directMarks c).isEmpty
  let #[(_,headIndex)] := heads | return false
  let some subjectIndex := children.findIdx? (syntaxSameOccurrence subject) | return false
  return subjectIndex < index && index < headIndex

private def directAdpositionalModifier (phrase : TSyntax `articleIndentedLine) : Bool := Id.run do
  let `(articleIndentedLine| | $tag:ident $[. $marks:ident]* $[$_:articleNodeWindow]?
      $_:articlePhraseExport* $children:articleIndentedLine* $[, $_:term]?) := phrase | return false
  unless tag.getId == `ADP && marks.any (·.getId == `adjunction) &&
      marks.any (·.getId == `nmod) && !containsVersionedNode phrase.raw do return false
  let category := fun (c : TSyntax `articleIndentedLine) => nativeCategory? c.raw[1].getId
  let dependency := fun c => (directMarks c).toList.findSome? nativeDependency?
  return (AdpositionalProjection.fromCategories? category dependency phrase children.toList .obl).isSome

/-- A declared case edge is grammar information, not an independent legal
meaning. Only the actual direct lexical marker in a unique qualifying
adjunction or an explicit direct nominal-modifier geometry can use this coverage. Competing, detached or nested markers
remain unresolved; a content word never acquires a semantic binding here. -/
private def directAttachmentMarker (owner child : Syntax)
    (expected : Name) (host : Syntax := .missing)
    (active : Option (Syntax → Option Bool) := none) : Bool := Id.run do
  let `(articleIndentedLine| | $tag:ident $[. $marks:ident]* $[$_:articleNodeWindow]?
      $_:articlePhraseExport* $children:articleIndentedLine* $[, $_:term]?) :=
    (⟨owner⟩ : TSyntax `articleIndentedLine) | return false
  let `(articleIndentedLine| | $pos:ident $_:str . $role:ident) :=
    (⟨child⟩ : TSyntax `articleIndentedLine) | return false
  unless [`PART,`ADP].contains pos.getId && role.getId == expected do return false
  let some children := if active.isSome && tag.getId == `ADP && expected == `case then
    selectedGeometryChildren children active else some children | return false
  let markedCases := children.filter fun c =>
    match c with
    | `(articleIndentedLine| | $p:ident $_:str . $r:ident) =>
      [`PART,`ADP].contains p.getId && r.getId == expected
    | _ => false
  let #[marker] := markedCases | return false
  unless child.getPos?.isSome && marker.getPos? == child.getPos? &&
      marker.getTailPos? == child.getTailPos? do return false
  if expected == `mark then
    -- A bare grammatical suffix of an actual relative is not a temporal,
    -- conditional or normative marker. Require its direct nominal host.
    unless pos.getId == `PART && [`VERB,`S].contains tag.getId &&
        marks.any (·.getId == `adjunction) && marks.any (·.getId == `acl) do return false
    unless (children.filter (fun c => (directMarks c).contains `mark)).size == 1 do return false
    unless children.back?.any (fun c => c.raw.getPos? == child.getPos? &&
        c.raw.getTailPos? == child.getTailPos?) do return false
    let heads := children.filter fun c =>
      [`VERB,`ADJ].contains c.raw[1].getId && (directMarks c).isEmpty &&
        !containsVersionedNode c.raw
    unless heads.size == 1 do return false
    let `(articleIndentedLine| | $hostTag:ident $[. $_:ident]* $[$_:articleNodeWindow]?
        $_:articlePhraseExport* $hostChildren:articleIndentedLine* $[, $_:term]?) :=
      (⟨host⟩ : TSyntax `articleIndentedLine) | return false
    unless [`NOUN,`PROPN,`PRON].contains hostTag.getId do return false
    let some index := hostChildren.findIdx? (fun c => c.raw.getPos? == owner.getPos? &&
      c.raw.getTailPos? == owner.getTailPos?) | return false
    let hostHeads := hostChildren.zipIdx.filter fun (c,_) =>
      [`NOUN,`PROPN,`PRON].contains c.raw[1].getId && (directMarks c).isEmpty &&
        !containsVersionedNode c.raw
    let #[(_,headIndex)] := hostHeads | return false
    return index < headIndex && !containsVersionedNode owner
  let explicit := marks.any (·.getId == `adjunction) &&
    marks.any (fun m => [`acl,`nmod,`obl,`amod].contains m.getId)
  if explicit then
    let allowed := match tag.getId with
      | `NOUN => [`NOUN,`PROPN,`PRON]
      | `VERB => [`VERB]
      | `S => [`VERB,`ADJ]
      | `ADP => [`NOUN,`PROPN,`PRON]
      | `ADJ => [`ADJ]
      | _ => []
    let heads := children.filter fun c =>
      allowed.contains c.raw[1].getId && !directConjunct c &&
        (!containsVersionedNode c.raw || (tag.getId == `ADP && expected == `case && active.isSome))
    if heads.size == 1 then return true
    -- Actual nominal adjunction may enclose a prefix of shared modifiers,
    -- one unmarked nominal coordination and its final case suffix. The
    -- same coordination layout validates the actual nested members.
    unless expected == `case && tag.getId == `NOUN &&
        marks.toList.map (·.getId) == [`adjunction,`nmod] &&
        !containsVersionedNode owner &&
        (children.filter (fun c => (directMarks c).contains `case)).size == 1 &&
        children.back?.any (syntaxSameOccurrence ⟨marker⟩) do return false
    let parts := children.toList.dropLast
    let qualifiers := parts.takeWhile fun part => (directMarks part).contains `adjunction
    let [head] := parts.drop qualifiers.length | return false
    unless !qualifiers.isEmpty && qualifiers.all (fun part =>
        !part.raw[2].isStrLit?.isSome &&
        (([`NOUN,`PROPN,`PRON].contains part.raw[1].getId &&
          (directMarks part).toList == [`adjunction,`nmod]) ||
         (part.raw[1].getId == `ADJ &&
          (directMarks part).toList == [`adjunction,`amod]))) do return false
    let `(articleIndentedLine| | $headTag:ident $[. $headMarks:ident]* $[$_:articleNodeWindow]?
        $_:articlePhraseExport* $members:articleIndentedLine* $[, $_:term]?) := head | return false
    unless headTag.getId == tag.getId && headMarks.isEmpty do return false
    return (rawCoordinationLayout .NOUN members).isSome
  -- Direct nominal qualification is a different actual geometry: an overt
  -- unmarked head and the marker immediately after an expressly marked
  -- modifier, before that head. A postposition's independent temporal
  -- interpretation, a detached noun, or a second possible head is not covered.
  unless pos.getId == `PART do return false
  let some index := children.findIdx? (fun c => c.raw.getPos? == child.getPos? &&
    c.raw.getTailPos? == child.getTailPos?) | return false
  if tag.getId == `ADJ && marks.any (·.getId == `amod) then
    return children.size == 2 && index == 1 && children[0]!.raw[1].getId == `ADJ &&
      (directMarks children[0]!).isEmpty && !containsVersionedNode children[0]!.raw
  if [`S,`VERB].contains tag.getId && index > 0 then
    -- The suffix attaches to an actual immediately preceding manner
    -- modifier and occurs before the unique direct governing predicate.
    -- It is not itself an independent predicate or event qualification.
    let modifier := children[index - 1]!
    let heads := children.zipIdx.filter fun (c,_) =>
      [`VERB,`ADJ].contains c.raw[1].getId && (directMarks c).isEmpty &&
        !containsVersionedNode c.raw
    let #[(_,headIndex)] := heads | return false
    return index < headIndex && [`ADJ,`ADV].contains modifier.raw[1].getId &&
      (directMarks modifier).contains `advmod && !containsVersionedNode owner
  unless [`NOUN,`PROPN,`PRON].contains tag.getId && index > 0 do return false
  let heads := children.zipIdx.filter fun (c,_) =>
    [`NOUN,`PROPN,`PRON].contains c.raw[1].getId && (directMarks c).isEmpty &&
      !containsVersionedNode c.raw
  let #[(_head,headIndex)] := heads | return false
  unless index < headIndex do return false
  let qualifier := children[index - 1]!
  let relations := directMarks qualifier
  let category := qualifier.raw[1].getId
  return !containsVersionedNode qualifier.raw &&
    ((category == `ADJ && relations.contains `amod) ||
      ([`NOUN,`PROPN,`PRON].contains category && relations.contains `nmod) ||
      (category == `NUM && relations.contains `nummod) ||
      ([`S,`VERB,`ADJ].contains category && relations.contains `acl) ||
      directAdpositionalModifier qualifier)

/-- A clausal situation may qualify a nominal through an overt adpositional
case followed by a distinct grammatical suffix. The suffix is structurally
explained by the actual host; the adposition's own semantic relation is
not inferred. No arbitrary adjacent or nested particle is licensed. -/
def directClausalNominalSuffix (host owner child : Syntax) : Bool := Id.run do
  let `(articleIndentedLine| | $tag:ident $[. $roles:ident]* $[$_:articleNodeWindow]?
      $_:articlePhraseExport* $children:articleIndentedLine* $[, $_:term]?) :=
    (⟨owner⟩ : TSyntax `articleIndentedLine) | return false
  unless tag.getId == `NOUN && roles.toList.map (·.getId) == [`adjunction,`nmod] &&
      !containsVersionedNode owner do return false
  let #[clause,_,suffix] := children | return false
  unless syntaxSameOccurrence suffix ⟨child⟩ do return false
  let `(articleIndentedLine| | $_:ident $_:str . $_:ident) := suffix | return false
  let `(articleIndentedLine| | $clauseTag:ident $[. $clauseRoles:ident]* $[$_:articleNodeWindow]?
      $_:articlePhraseExport* $parts:articleIndentedLine* $[, $_:term]?) := clause | return false
  unless clauseTag.getId == `S && clauseRoles.isEmpty do return false
  let `(articleIndentedLine| | $_:ident $[. $_:ident]* $[$_:articleNodeWindow]?
      $_:articlePhraseExport* $hostChildren:articleIndentedLine* $[, $_:term]?) :=
    (⟨host⟩ : TSyntax `articleIndentedLine) | return false
  unless !containsVersionedNode host do return false
  let category := fun (line : TSyntax `articleIndentedLine) => nativeCategory? line.raw[1].getId
  let dep := fun (line : TSyntax `articleIndentedLine) => (directMarks line).toList.findSome? nativeDependency?
  let unmarked := fun (line : TSyntax `articleIndentedLine) => (directMarks line).isEmpty
  let adjunct := fun (line : TSyntax `articleIndentedLine) => (directMarks line).contains `adjunction
  let terminal := fun (line : TSyntax `articleIndentedLine) => line.raw[2].isStrLit?.isSome
  return (ClausalNominalLayout.fromChildren? category dep unmarked adjunct terminal
    syntaxSameOccurrence ⟨host⟩ ⟨owner⟩ hostChildren.toList children.toList parts.toList).isSome

/-- The original direct case-marker check is unchanged. -/
def directCaseMarker (owner child : Syntax)
    (active : Option (Syntax → Option Bool) := none) : Bool :=
  directAttachmentMarker owner child `case (active := active)

/-- A circumposition's final case particle belongs to its actual unique
nominal complement. The overt adposition supplies the relation; the suffix
does not manufacture an independent participant or temporal boundary. -/
def directCircumpositionSuffix (host owner child : Syntax) : Bool := Id.run do
  let `(articleIndentedLine| | $hostTag:ident $[. $hostRoles:ident]* $[$_:articleNodeWindow]?
      $_:articlePhraseExport* $outer:articleIndentedLine* $[, $_:term]?) :=
    (⟨host⟩ : TSyntax `articleIndentedLine) | return false
  unless hostTag.getId == `ADP && hostRoles.map (·.getId) == #[`adjunction,`obl] &&
      !containsVersionedNode host do return false
  let #[head,complement] := outer | return false
  unless head.raw[1].getId == `ADP && head.raw[2].isStrLit?.isSome &&
      (directMarks head).isEmpty && syntaxSameOccurrence complement ⟨owner⟩ do return false
  let `(articleIndentedLine| | $tag:ident $[. $roles:ident]* $[$_:articleNodeWindow]?
      $_:articlePhraseExport* $parts:articleIndentedLine* $[, $_:term]?) :=
    (⟨owner⟩ : TSyntax `articleIndentedLine) | return false
  unless tag.getId == `NOUN && roles.map (·.getId) == #[`obl] do return false
  let `(articleIndentedLine| | $pos:ident $_:str . $role:ident) :=
    (⟨child⟩ : TSyntax `articleIndentedLine) | return false
  unless [`ADP,`PART].contains pos.getId && role.getId == `case do return false
  let #[marker] := parts.filter (fun p => (directMarks p).contains `case) | return false
  unless parts.back?.any (fun p => syntaxSameOccurrence p marker) &&
      syntaxSameOccurrence marker ⟨child⟩ do return false
  let #[_nominal] := parts.filter (fun part => [`NOUN,`PROPN,`PRON].contains part.raw[1].getId &&
    (directMarks part).isEmpty) | return false
  return true

private partial def hasDeclaredCondition (raw : Syntax) : Bool :=
  if raw.isOfKind `CnLaw.Syntax.articleIndentedPhrase then
    let marks := directMarks ⟨raw⟩
    if marks.contains `independent || marks.contains `exception then false else
      raw[4].getArgs.any (fun spec => spec[0].getAtomVal == "condition") ||
        raw[6].getArgs.any hasDeclaredCondition
  else false

/-- A grouped adverbial condition may have its own grammatical suffix
inside one explicitly conditional conjunction. Its actual grouped child
supplies the operands; the suffix is not a separate condition. -/
def directGroupedConditionalSuffix (host owner child : Syntax) : Bool := Id.run do
  let `(articleIndentedLine| | $hostTag:ident $[. $hostRoles:ident]* $[$_:articleNodeWindow]?
      $_:articlePhraseExport* $outer:articleIndentedLine* $[, $_:term]?) :=
    (⟨host⟩ : TSyntax `articleIndentedLine) | return false
  unless hostTag.getId == `S && hostRoles.map (·.getId) == #[`conditional,`all] &&
      !containsVersionedNode host && outer.any (fun p => syntaxSameOccurrence p ⟨owner⟩) do return false
  let `(articleIndentedLine| | $tag:ident $[. $roles:ident]* $[$_:articleNodeWindow]?
      $_:articlePhraseExport* $parts:articleIndentedLine* $[, $_:term]?) :=
    (⟨owner⟩ : TSyntax `articleIndentedLine) | return false
  unless tag.getId == `S && roles.map (·.getId) == #[`advcl,`all] do return false
  let `(articleIndentedLine| | $pos:ident $_:str . $role:ident) :=
    (⟨child⟩ : TSyntax `articleIndentedLine) | return false
  unless pos.getId == `PART && role.getId == `mark do return false
  let #[marker] := parts.filter (fun p => (directMarks p).contains `mark) | return false
  unless parts.back?.any (fun p => syntaxSameOccurrence p marker) &&
      syntaxSameOccurrence marker ⟨child⟩ do return false
  let #[group] := parts.filter (fun p => p.raw[1].getId == `VERB &&
      (directMarks p).contains `all) | return false
  return hasDeclaredCondition group.raw &&
    group.raw[6].getArgs.any (fun p => p[1].getId == `VERB) &&
    parts.all (fun p => syntaxSameOccurrence p group || syntaxSameOccurrence p marker ||
      (p.raw[1].getId == `ADV && (directMarks p).contains `advmod))

/-- A suffix .mark is structurally covered only in an unambiguous direct
relative clause attached to the actual nominal head. -/
def directRelativeMarker (host owner child : Syntax) : Bool :=
  directAttachmentMarker owner child `mark host

/-- A clause-final grammatical particle may close an explicitly marked
conditional constituent inside its actual governing predicate. This does
not supply a condition, a temporal relation, or any factual observation.
Require the real clause, an actual condition-bearing predicate, a unique
final marker and a distinct matrix head; an arbitrary particle or free
standing condition cannot supply this structural coverage. -/
def directConditionalSuffix (host owner child : Syntax) : Bool := Id.run do
  let `(articleIndentedLine| | $tag:ident $[. $roles:ident]* $[$_:articleNodeWindow]?
      $_:articlePhraseExport* $parts:articleIndentedLine* $[, $_:term]?) :=
    (⟨owner⟩ : TSyntax `articleIndentedLine) | return false
  unless tag.getId == `S && roles.map (·.getId) == #[`conditional] &&
      !containsVersionedNode owner do return false
  let `(articleIndentedLine| | $pos:ident $_:str . $role:ident) :=
    (⟨child⟩ : TSyntax `articleIndentedLine) | return false
  unless pos.getId == `PART && role.getId == `mark do return false
  let #[marker] := parts.filter (fun p => (directMarks p).contains `mark) | return false
  unless syntaxSameOccurrence marker ⟨child⟩ &&
      parts.back?.any (fun last => syntaxSameOccurrence last marker) do return false
  unless parts.any (fun part =>
    match part with
    | `(articleIndentedLine| | $pred:ident $[. $_:ident]* $[$_:articleNodeWindow]?
        $specs:articlePhraseExport* $children:articleIndentedLine* $[, $_:term]?) =>
      [`VERB,`ADJ].contains pred.getId && !children.isEmpty &&
        (specs.filter (fun spec => spec.raw[0].getAtomVal == "condition")).size == 1
    | _ => false) do return false
  let `(articleIndentedLine| | $hostTag:ident $[. $hostRoles:ident]* $[$_:articleNodeWindow]?
      $_:articlePhraseExport* $hostParts:articleIndentedLine* $[, $_:term]?) :=
    (⟨host⟩ : TSyntax `articleIndentedLine) | return false
  unless hostTag.getId == `VERB && hostRoles.isEmpty && !containsVersionedNode host do return false
  let #[actual] := hostParts.filter (fun part => part.raw[1].getId == `S &&
    (directMarks part).contains `conditional) | return false
  let #[_head] := hostParts.filter (fun part =>
    [`VERB,`ADJ].contains part.raw[1].getId && (directMarks part).isEmpty &&
      part.raw[2].isStrLit?.isSome) | return false
  return syntaxSameOccurrence actual ⟨owner⟩

/-- A structural paired delimiter belongs to one actual marked clause.
A temporal delimiter has one checked lexical relation declaration at its
other edge; an exception delimiter encloses an explicitly observed
operand. This only recognizes grammar, not the truth or applicability of
the reference situation. The normal compiler still checks the model and
the existing condition interpreter is the only source of exception scope. -/
def directScopedDelimiter (owner child : Syntax) : Bool := Id.run do
  let `(articleIndentedLine| | $tag:ident $[. $roles:ident]* $[$_:articleNodeWindow]?
      $_:articlePhraseExport* $children:articleIndentedLine* $[, $_:term]?) :=
    (⟨owner⟩ : TSyntax `articleIndentedLine) | return false
  unless tag.getId == `S && children.size ≥ 3 && !containsVersionedNode owner do return false
  let some opening := (children[0]? : Option (TSyntax `articleIndentedLine)) | return false
  let some closing := (children.back? : Option (TSyntax `articleIndentedLine)) | return false
  let `(articleIndentedLine| | $start:ident $_:str . $startRole:ident) := opening | return false
  unless startRole.getId == `mark do return false
  let marks := roles.map (·.getId)
  if marks == #[`exception] then
    unless children.size == 3 && [`ADP,`SCONJ].contains start.getId do return false
    let `(articleIndentedLine| | $endTag:ident $_:str . $endRole:ident) := closing | return false
    unless [`ADP,`PART].contains endTag.getId && endRole.getId == `case do return false
    let some operand := (children[1]? : Option (TSyntax `articleIndentedLine)) | return false
    let `(articleIndentedLine| | $operandTag:ident $[. $_:ident]* $[$_:articleNodeWindow]?
        $specs:articlePhraseExport* $_:articleIndentedLine* $[, $_:term]?) := operand | return false
    unless ![`PUNCT,`ADP,`PART,`CCONJ,`SCONJ,`DET,`AUX].contains operandTag.getId &&
      (specs.filter (fun spec => spec.raw[0].getAtomVal == "condition")).size == 1 do return false
    return syntaxSameOccurrence opening ⟨child⟩ || syntaxSameOccurrence closing ⟨child⟩
  unless marks.contains `adjunction && marks.contains `advcl &&
      marks.size == 2 && [`SCONJ,`PART].contains start.getId do return false
  let `(articleIndentedLine| | $endTag:ident $_:str . $endRole:ident => $annotation:term) := closing
    | return false
  unless [`SCONJ,`PART].contains endTag.getId && endRole.getId == `mark do return false
  let `(model $_:ident : $ty:term := $_:term) := annotation | return false
  unless ty.raw.isIdent && ty.raw.getId == `Tense.Connective.Relation do return false
  let markers := children.filter (fun c => (directMarks c).contains `mark)
  let heads := children.filter (fun c => [`VERB,`ADJ].contains c.raw[1].getId &&
    (directMarks c).isEmpty)
  return markers.size == 2 && heads.size == 1 && syntaxSameOccurrence opening ⟨child⟩

/-- A coordinator contributes its linguistic role only to the immediate
condition group. Ordinary coordination has no implication for evidence. -/
def conditionLink? (line : TSyntax `articleIndentedLine) :
    Option ConditionGrouping := do
  let s := line.raw
  guard (s.isOfKind `CnLaw.Syntax.articleWrittenLeaf || s.isOfKind `CnLaw.Syntax.articleWrittenFieldsLeaf)
  guard (s[1].getId == `CCONJ)
  let some role := s[3].getArgs.back? | none
  match role.getId with
  | `any => some .any
  | `all => some .all
  | _ => none

/-- The compiler and source audit use the same direct-operand boundary.
An explicit connective cannot manufacture an observation at either end. -/
def conditionLinkHasOperands (children : Array (TSyntax `articleIndentedLine))
    (i : Nat) : Bool :=
  let operand := fun (c : TSyntax `articleIndentedLine) =>
    let tag := c.raw[1].getId
    ![`PUNCT,`CCONJ,`SCONJ,`PART,`DET,`AUX].contains tag &&
      (tag != `ADP || c.raw.isOfKind `CnLaw.Syntax.articleIndentedPhrase)
  (children.extract 0 i).any operand && (children.extract (i+1) children.size).any operand

/-- An explicitly typed evidence coordinator in an explicitly matching
group already bears its operation. This is not a lexical collection,
nor a license to infer a connective from its spelling. Versioned,
competing or detached markers remain findings. -/
def directConditionCoordinator (owner child : Syntax) : Bool := Id.run do
  let some link := conditionLink? ⟨child⟩ | return false
  let `(articleIndentedLine| | $_:ident $[. $marks:ident]* $[$_:articleNodeWindow]?
      $_:articlePhraseExport* $children:articleIndentedLine* $[, $_:term]?) :=
    (⟨owner⟩ : TSyntax `articleIndentedLine) | return false
  let explicit : Array ConditionGrouping := marks.filterMap fun mark =>
    if mark.getId == `any then some .any
    else if mark.getId == `all then some .all else none
  unless explicit == #[link] && child.getPos?.isSome &&
      !(children.any (fun c => containsVersionedNode c.raw)) do return false
  let groups := children.filterMap conditionLink?
  unless !groups.isEmpty && groups.all (· == link) do return false
  let same := fun (c : TSyntax `articleIndentedLine) =>
    c.raw.getPos? == child.getPos? && c.raw.getTailPos? == child.getTailPos?
  unless (children.filter same).size == 1 do return false
  let some i := children.findIdx? same | return false
  return conditionLinkHasOperands children i

/-- Erase only the checked evidence operation for the lexical collection
lookup. Both the source audit and expansion still require a real collection. -/
def lexicalCoordinator (c : TSyntax `articleIndentedLine) : TSyntax `articleIndentedLine :=
  if (conditionLink? c).isNone then c else ⟨c.raw.setArg 3 (mkNullNode #[])⟩

/-- A structural source name is the native `as` projection, never a
semantic `model` field or a cited term's name. -/
def structuralExportIdent? (spec : TSyntax `articlePhraseExport) : Option (TSyntax `ident) :=
  match spec with
  | `(articlePhraseExport| as $id:ident $[: $_:term]?) => some id
  | _ => none

/-- A bare coordinator can refer only to the unique fixed collection
on its immediate parent. Never search through a nested or versioned phrase.
The source audit uses the same decision as the model expander. -/
def collectionLink? (parent child : TSyntax `articleIndentedLine) :
    Option (TSyntax `ident × TSyntax `ident × TSyntax `str) := do
  let (pos, text, explicit) ← match lexicalCoordinator child with
    | `(articleIndentedLine| | $pos:ident $text:str) => some (pos, text, false)
    | `(articleIndentedLine| | $pos:ident $text:str []) => some (pos, text, true)
    | _ => none
  guard (pos.getId == `CCONJ)
  let `(articleIndentedLine| | $_:ident $[. $_:ident]* $exports:articlePhraseExport* $children:articleIndentedLine* $[, $_:term]?) := parent | none
  let #[id] := exports.filterMap structuralExportIdent? | none
  unless flatCollection parent.raw do
    guard (!containsVersionedNode parent.raw && children.any directConjunct)
    guard (explicit || simpleCoordination children)
  return (id, pos, text)

/-- The final coordinator joins the two direct neighbours. An earlier
optional member does not change either endpoint. A dated coordinator
may also accompany a final member with exactly the same window. -/
def finalCoordinator (children : Array (TSyntax `articleIndentedLine)) (index : Nat)
    (window : Option (TSyntax `articleNodeWindow) := none) : Bool := Id.run do
  unless index > 0 && index + 2 <= children.size &&
      (children.extract (index + 2) children.size).all (fun c =>
        c.raw[1].getId == `PUNCT && hasStablePrinting c) &&
      children[index]!.raw[1].getId == `CCONJ &&
      (children.filter (·.raw[1].getId == `CCONJ)).size == 1 do return false
  let right := children[index + 1]!
  unless directConjunct right do return false
  let i := if children[index - 1]!.raw[1].getId == `PUNCT then 2 else 1
  if index < i then return false
  let left := children[index - i]!
  unless left.raw[1].getId != `PUNCT && hasStablePrinting left do return false
  if hasStablePrinting right then return true
  let some window := window | return false
  let `(articleIndentedLine| | $_:ident $_:str . $_:ident $w:articleNodeWindow $[=> $_:term]?) := right
    | return false
  return w.raw == window.raw

/-- A dated connective in an already checked logical condition group
belongs to the two actual adjacent operands. A connective may disappear
with either operand, but cannot remain when neither neighbouring operand
is selected. It supplies no additional condition or model. -/
def windowedConditionCoordinator (children : Array (TSyntax `articleIndentedLine))
    (operands : Array Bool) (index : Nat) (window : TSyntax `articleNodeWindow) : Bool := Id.run do
  unless index > 0 && index + 1 < children.size &&
      children[index]!.raw[1].getId == `CCONJ &&
      !operands[index]! && operands[index - 1]! && operands[index + 1]! do return false
  let sameWindow (line : TSyntax `articleIndentedLine) : Bool :=
    match line with
    | `(articleIndentedLine| | $_:ident $_:str $[. $_:ident]? $w:articleNodeWindow $[=> $_:term]?) =>
      w.raw == window.raw
    | `(articleIndentedLine| | $_:ident $[. $_:ident]* $[$w:articleNodeWindow]? $_:articlePhraseExport*
        $[($_:ident := $_:term)]? $_:articleIndentedLine* $[, $_:term]?) =>
      w.any (fun selected => selected.raw == window.raw)
    | _ => false
  let left := children[index - 1]!
  let right := children[index + 1]!
  let leftWindow := sameWindow left
  let rightWindow := sameWindow right
  return (leftWindow || rightWindow) &&
    (leftWindow || hasStablePrinting left) && (rightWindow || hasStablePrinting right)

/-- Historical alternatives can each supply the first actual nominal
member and its following lexical coordinator. The final common member
has a separately declared conjunct window. The compiler checks that
these actual registered windows have exactly the same coverage. No
edition names, lexical spellings, or law-specific choices enter here. -/
structure RetainedNominalLinks where
  branches : List (TSyntax `articleNodeWindow)
  markers : List Syntax
  finalWindow : TSyntax `articleNodeWindow

def retainedNominalLinks? (owner : Syntax) : Option RetainedNominalLinks := do
  let `(articleIndentedLine| | $tag:ident $[. $_:ident]* $[$_:articleNodeWindow]?
      $_:articlePhraseExport* $children:articleIndentedLine* $[, $_:term]?) :=
    (⟨owner⟩ : TSyntax `articleIndentedLine) | none
  guard (tag.getId == `NOUN)
  let parts := (children.toList.dropWhile (fun part => (directMarks part).contains `adjunction)).toArray
  guard (parts.size ≥ 3 && parts.size % 2 == 1)
  let final ← parts.back?
  let `(articleIndentedLine| | $finalTag:ident $[. $finalRoles:ident]* $[$finalWindow:articleNodeWindow]?
      $specs:articlePhraseExport* $_:articleIndentedLine* $[, $_:term]?) := final | none
  guard (finalTag.getId == `NOUN && finalRoles.isEmpty && finalWindow.isNone)
  let windows := specs.filterMap fun spec =>
    match spec with
    | `(articlePhraseExport| category $cat:ident . $role:ident $w:articleNodeWindow) =>
      if cat.getId == `NOUN && role.getId == `conj then some w else none
    | _ => none
  let #[window] := windows | none
  guard ((specs.filter (fun spec => spec.raw[0].getAtomVal == "category")).size == 1)
  let mut branches := []
  let mut markers := []
  for i in [:parts.size / 2] do
    let branch := parts[2*i]!
    let marker := parts[2*i+1]!
    let `(articleIndentedLine| | $branchTag:ident $[. $roles:ident]* $w:articleNodeWindow
        $_:articlePhraseExport* $body:articleIndentedLine* $[, $_:term]?) := branch | none
    guard (branchTag.getId == `NOUN && roles.isEmpty &&
      body.any (fun member => [`NOUN,`PROPN,`PRON].contains member.raw[1].getId))
    let `(articleIndentedLine| | $cc:ident $_:str $markerWindow:articleNodeWindow as $name:ident) := marker | none
    guard (cc.getId == `CCONJ && !name.getId.isAnonymous && w.raw == markerWindow.raw)
    branches := w :: branches
    markers := marker.raw :: markers
  return ⟨branches.reverse,markers.reverse,window⟩

def directRetainedNominalCoordinator (owner marker : Syntax) : Bool :=
  (retainedNominalLinks? owner).any (fun links =>
    links.markers.any (fun actual => syntaxSameOccurrence ⟨actual⟩ ⟨marker⟩))

def coordinationSeparator (line : TSyntax `articleIndentedLine) : Bool :=
  match line with
  | `(articleIndentedLine| | $tag:ident $_text:str $[. $_relation:ident]?)
  | `(articleIndentedLine| | $tag:ident $_text:str $[. $_relation:ident]? $_window:articleNodeWindow
      $[=> $_review:term]?)
  | `(articleIndentedLine| | $tag:ident $_text:str $[. $_relation:ident]?
      $[export_term $_id:ident]? => $_binding:term)
  | `(articleIndentedLine| | $tag:ident $_text:str $[. $_relation:ident]? , $_annotation:term)
  | `(articleIndentedLine| | $tag:ident $_text:str [] $[$_window:articleNodeWindow]?
      $[at_slot $_slot:ident]? $[, $_note:term]?) =>
    [`PUNCT, `CCONJ].contains tag.getId
  | _ => false

def directMemberSequence (children : Array (TSyntax `articleIndentedLine)) : Bool :=
  let members := children.filter (fun child => !coordinationSeparator child)
  members.size > 1 && !directConjunct members[0]! && (members.extract 1).all directConjunct

end CnLaw.Syntax
