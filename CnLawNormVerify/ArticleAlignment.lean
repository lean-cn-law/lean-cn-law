import CnLaw.Kernel.Syntax.Tree.Locations
import CnLawNormVerify.Comparison
import CnLaw.Kernel.Syntax.Tree.Audit

/-! Compare a selected static sentence with a separately pinned source
and an independent national extraction. No scan of the Lean environment. -/
namespace CnLawNormVerify.ArticleAlignment
open CnLaw CnLaw.LawSource CnLaw.Syntax.Static NormSemanticsPilot

inductive Alignment where
  | inconsistentTree
  | positionUnavailable (reason : Lookup)
  | missingExactQuote
  | aligned (records : List Norm)
  deriving DecidableEq, Repr

inductive Result where
  | agrees
  | differs
  | unavailable
  deriving DecidableEq, Repr

variable {E : Type} {db : Registry E} {key : ProvisionId}

/-- Distinct extractions of the same words remain distinct, even if
their field values are equal. -/
def align (snapshot : Snapshot) (source : SourceText) : Alignment := Id.run do
  if source.quotation.isEmpty then return .inconsistentTree
  let found := lookup source.provision snapshot
  let rules ← match found with
    | .found rules | .foundThroughParent _ rules => pure rules
    | _ => return .positionUnavailable found
  let exact := rules.filter (·.quote == source.quotation)
  if exact.isEmpty then return .missingExactQuote
  return .aligned exact

/-- Only a singleton, exact, complete record can agree. -/
def compareRecord (snapshot : Snapshot) (source : SourceText) (expected : Norm) : Result :=
  match align snapshot source with
  | .aligned [actual] =>
    if expected.quote != source.quotation then .unavailable
    else if expected == actual then .agrees else .differs
  | _ => .unavailable

/-- Simple predication only admits one nominal subject, one verbal or
adjectival predicate and an optional unmarked punctuation token. -/
def simplePredication {s : Selected db key} (root : Cursor s) (kind : NKind) : Option Norm := do
  guard (root.node.row.grammar.category == .S)
  let subject :: predicate :: tail := (← root.children) | none
  match subject.node.row.grammar.category with
  | .lex .NOUN | .lex .PROPN => pure ()
  | _ => none
  match predicate.node.row.grammar.category with
  | .lex .VERB | .lex .ADJ => pure ()
  | _ => none
  let ending ← match tail with
    | [] => pure ""
    | [c] => do
      let .token mark := c.node.row.shape | none
      guard (c.node.row.grammar.category == .lex .PUNCT &&
        c.node.row.grammar.dependency.isNone && !mark.isEmpty)
      pure mark
    | _ => none
  let who := Cursor.spelling subject
  let what := Cursor.spelling predicate
  let quote := s.record.site.source.quotation
  guard (!who.isEmpty && !what.isEmpty && who ++ what ++ ending == quote)
  return { kind, who, what, quote }

/-- A governing verb may take a complete clause as its complement.
The subject belongs to the embedded predicate. Do not turn the governing
verb into an actor or silently drop any of the complement's words. -/
def embeddedPredication {s : Selected db key} (root : Cursor s) (kind : NKind) : Option Norm := do
  let [phrase, stop] ← root.children | none
  let [operator, clause] ← phrase.children | none
  let [subject, predicate] ← clause.children | none
  let .token mark := stop.node.row.shape | none
  let .token verb := operator.node.row.shape | none
  guard (root.node.row.grammar.category == .S && phrase.node.row.grammar.category == .lex .VERB &&
    stop.node.row.grammar.category == .lex .PUNCT && stop.node.row.grammar.dependency.isNone &&
    !mark.isEmpty && !verb.isEmpty && operator.node.row.grammar.category == .lex .VERB &&
    clause.node.row.grammar.category == .S && subject.node.row.grammar.dependency == some .nsubj &&
    predicate.node.row.grammar.category == .lex .VERB)
  let who := Cursor.spelling subject
  let action := Cursor.spelling predicate
  let quote := s.record.site.source.quotation
  guard (!who.isEmpty && !action.isEmpty && verb ++ who ++ action ++ mark == quote)
  return { kind, who, what := verb ++ action, quote }

/-- A review names every contributing modality. Shared modifiers and
projections do not count as new occurrences of their heads. -/
def modalities (s : Selected db key) : Option (List (Lean.Name × NKind)) := do
  let mut effects := []
  for node in s.record.tree.index.nodes do
    let mut entries := node.row.value.getD []
    for link in node.row.grammar.references do
      if let .alias localKey _ _ := link then
        let .ok [value] := db.model key s.edition localKey | none
        entries := {value with declaration := some localKey} :: entries
    for entry in entries do
      match entry.meaning with
      | some (.modality k) | some (.simpleEffect k) | some (.relationalEffect k _) =>
        let some name := entry.declaration | none
        guard (node.row.names.contains name)
        effects := (name,k) :: effects
      | _ => pure ()
  return effects.reverse

/-- The exact selected occurrence containing all requested semantic anchors.
The anchors are actual cursors in the same selected record, not printed names
or caller-supplied positions. Return the smallest common ancestor; a repeated
anchor or a region reaching the whole comparison root is not a distinct
proper aspect. Aliases resolving to the same node share its occurrence id. -/
def properAspect {s : Selected db key} (root : Cursor s) (anchors : List (Cursor s)) :
    Except Failure (Cursor s) := do
  let some first := anchors.head? | throw .missingField
  unless (anchors.map (·.id)).Nodup do throw .conflict
  let contains := fun (outer inner : Cursor s) => outer.node.start ≤ inner.id && inner.id ≤ outer.id
  unless anchors.all (contains root) do throw .wrongSource
  let mut current := first
  for _ in [:root.id-root.node.start+1] do
    unless contains root current do throw .wrongSource
    if anchors.all (contains current) then
      unless current.id != root.id do throw .wrongSource
      return current
    let some parent := current.parent? | throw .wrongSource
    current := parent
  throw .invalidTree

/-- The lead of a selected, independently addressable item roster is its
actual source prefix, not a fictional child position. All listed members
must be direct registered items and the first one must start the roster.
This establishes source geometry only; the independent extraction must
still corroborate the lead using Snapshot.matchesIntroduction. -/
def enumerationIntroduction {s : Selected db key} (root list : Cursor s) :
    Except Failure SourceText := do
  unless root.id+1 == s.record.tree.index.nodes.size && root.node.first == 0 &&
      root.node.start ≤ list.id && list.id < root.id &&
      root.node.first < list.node.first && list.node.stop == root.node.stop do throw .wrongSource
  let group ← list.enumerationGroup
  unless group.modifiers.isEmpty && group.members.all (fun member =>
      member.node.row.grammar.address.isSome && member.parent?.any (·.id == list.id)) do
    throw .wrongSource
  let some first := group.members.head? | throw .missingField
  let some address := first.node.row.grammar.address | throw .wrongSource
  let (exact,_) ← s.structuralChildSource address
  unless first.id == exact.id && first.node.first == list.node.first do throw .wrongSource
  let quote := String.ofList (s.record.tree.index.text.toList.take list.node.first)
  unless !quote.isEmpty do throw .missingField
  return SourceText.inEdition s.ref s.record.site.position.article s.record.site.address.key quote

/-- An enumeration compares a restricted aspect of the extraction. A known
discrepancy must reproduce the independent fields but contributes no coverage.
Neither changes the legal modality or the complete-record verdict. -/
inductive ComparisonScope where
  | sentence
  | enumeration (extracted : NKind)
  | enumerationAt (address : ArticlePosition) (source : SourceText)
      (extracted : NKind) (variants : List (String → String))
  | enumerationAspect (address : Option ArticlePosition) (source : SourceText)
      (anchors : List Lean.Name) (extracted : NKind) (variants : List (String → String))
  | enumerationIntroduction (list : Lean.Name) (source : SourceText) (extracted : NKind)
  | discrepancy (extracted : NKind) (actor : String)

/-- The verifier owns this review. The syntax tree stores no projector.
The dependent type fixes the registry and stable source identity. -/
structure Review (E : Type) where
  registry : Registry E
  edition : E
  reference : Edition.Reference
  site : Site
  owner : Lean.Name
  effects : List Lean.Name
  kind : NKind
  project : {s : Selected registry site.identity} → Cursor s → NKind → Option Norm
  scope : ComparisonScope

/-- Exact independently selected comparison text, while the parent remains
the authoritative corpus pin. -/
def Review.source (review : Review E) : SourceText :=
  match review.scope with
  | .enumerationAt _ source _ _ | .enumerationAspect _ source _ _ _ |
    .enumerationIntroduction _ source _ => source
  | _ => review.site.source

/-- Independent enumerated meanings and every omitted-value negative use
the same actual values. A missing or empty list never certifies a model. -/
def enumerationAgrees [DecidableEq α] (actual expected : List α) : Bool :=
  decide (actual = expected) && (!expected.isEmpty &&
    expected.all (fun value => !decide (actual.Perm (expected.filter (· != value)))))

/-- The selected proof contract cannot accept a reordered or omitted row. -/
theorem enumerationAgrees_exact [DecidableEq α] (actual expected : List α)
    (accepted : enumerationAgrees actual expected = true) : actual = expected := by
  simp [enumerationAgrees] at accepted
  exact accepted.1

/-- Resolve the registered record once. Reconstruct only the selected
rows of the supplied author data and compare them to the certified program.
An untrusted article cannot borrow a review by using the same wording. -/
def Review.checkWithOccurrence [DecidableEq E] (review : Review E) (article : Article E Label Bindings) :
    Except Failure (Norm × Nat) := do
  let key := review.site.identity
  unless article.key review.owner == key do throw .wrongSource
  let some i := article.domain.ordinal? review.edition | throw .missingEvidence
  let [sentence] := (article.activeSentences i).filter (·.owner == review.owner) | throw .conflict
  -- Validate all declarations of the same logical owner, including overlap
  -- outside this selected point. Only the active source rows are realized.
  let variants := article.sentences.filter (·.owner == review.owner)
  let [entry] ← ({article with sentences := variants} : Article E Label Bindings).entries
      (fun _ _ => some review.site) | throw .invalidTree
  let site ← entry.declared review.edition
  let selected ← select review.registry review.site.identity (.unique review.edition review.reference)
  let rows ← realize sentence.rows i
  unless validate selected site rows do throw .wrongSource
  selected.auditLocal
  let some actual := modalities selected | throw .missingField
  unless !review.effects.isEmpty && review.effects.eraseDups == review.effects &&
      actual.length == review.effects.length &&
      review.effects.all (fun n => actual.contains (n, review.kind)) do throw .conflict
  let root ← query selected review.owner
  unless root.id + 1 == selected.record.tree.index.nodes.size do throw .wrongSource
  let checkParent : Except Failure Unit := do
    let .paragraph label := selected.record.site.address | throw .wrongSource
    let owners := (article.activeSentences i).filter fun sentence =>
      sentence.addresses.any fun window => window.1.contains i &&
        match window.2 with
        | .paragraph p | .sentence p _ _ => p == label
        | .article => false
    unless owners.length == 1 do throw .conflict
  let childAt := fun (address : ArticlePosition) (source : SourceText) => do
    checkParent
    let (child,actual) ← selected.structuralChildSource address
    unless source == actual do throw .wrongSource
    pure child
  let cursor ← match review.scope with
    | .enumerationAt address source _ _ => childAt address source
    | .enumerationAspect address source names _ _ => do
      let region ← match address with
        | some address => childAt address source
        | none => do
          unless source == selected.record.site.source do throw .wrongSource
          pure root.cursor
      let anchors ← names.mapM fun name => (query selected name).map (·.cursor)
      properAspect region anchors
    | .enumerationIntroduction name source _ => do
      checkParent
      let list ← query selected name
      let lead ← enumerationIntroduction root.cursor list.cursor
      unless source == lead do throw .wrongSource
      pure list.cursor
    | _ => pure root.cursor
  let some norm := review.project cursor review.kind | throw .missingField
  unless norm.kind == review.kind && norm.quote == review.source.quotation do throw .wrongSource
  return (norm,cursor.id)

/-- Ordinary callers keep the same checked source and comparison result. -/
def Review.check [DecidableEq E] (review : Review E) (article : Article E Label Bindings) :
    Except Failure Norm :=
  (review.checkWithOccurrence article).map Prod.fst

end CnLawNormVerify.ArticleAlignment
