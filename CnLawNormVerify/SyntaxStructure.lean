import CnLawNormVerify.Comparison
import CnLaw.Kernel.Syntax.Static
import CnLaw.Kernel.Syntax.Tree.Reading

/-! Advisory syntax checks use independent exact-edition Norm records and
compiler-owned phrase geometry. They do not infer an intended attachment from
a flat Norm, declare an interpretation correct, or change its legal effect. -/

namespace CnLawNormVerify.SyntaxStructure
open CnLaw CnLaw.LawSource CnLaw.Syntax NormSemanticsPilot

inductive Result where
  | agrees
  | differs
  | unavailable
  deriving DecidableEq, Repr

/-- A view of one verified selection. Node identifiers remain the indices of
the selected tree, including when a constituent has the same span as a child. -/
structure SentenceShape where
  private mk ::
  site : Static.Site
  spans : List ConstituentSpan

def SentenceShape.ofSelected {E G V : Type} {db : Static.Archive E G V}
    {key : ProvisionId} (s : Static.Selected db key) : SentenceShape := Id.run do
  let nodes := s.record.tree.index.nodes
  let mut parents : Array (Option Nat) := Array.replicate nodes.size none
  for i in [:nodes.size] do
    if let some node := nodes[i]? then
      for child in node.children do parents := parents.setIfInBounds child (some i)
  let mut spans := []
  for i in [:nodes.size] do
    if let some node := nodes[i]? then
      spans := ⟨i, parents[i]?.join, (node.first,node.stop), !node.children.isEmpty⟩ :: spans
  return ⟨s.record.site,spans⟩

private def findEvidence (snapshot : Snapshot) (source : SourceText)
    (projection : List SentenceShape) : Option (Norm × List ConstituentSpan) := do
  guard (!source.quotation.isEmpty)
  let rules ← match lookup source.provision snapshot with
    | .found rules | .foundThroughParent _ rules => some rules
    | _ => none
  let [rule] := rules.filter (·.quote == source.quotation) | none
  let [row] := projection.filter (·.site.source == source) | none
  return (rule, row.spans)

private def uniqueSpan? (sentence fragment : String) : Option SourceSpan := do
  guard (!fragment.isEmpty)
  let [start] := (List.range sentence.length).filter fun offset =>
    (sentence.drop offset).toString.startsWith fragment | none
  return (start, start + fragment.length)

/-- A Norm-extracted condition or exception must occupy a constituent. Missing,
unread, ambiguous, or non-verbatim evidence is not a structural mismatch. -/
def compareConstituents (snapshot : Snapshot) (source : SourceText)
    (projection : List SentenceShape) (role : ConditionRelation) : Result := Id.run do
  let some (norm, spans) := findEvidence snapshot source projection | return .unavailable
  let fragments := role.extractedText norm
  if fragments.isEmpty then return .unavailable
  let some expected := fragments.mapM (uniqueSpan? source.quotation) | return .unavailable
  return if expected.all (fun span => spans.any (·.span == span)) then .agrees else .differs

/-- An advisory result increases neither legal coverage nor confidence in
unattested attachments. -/
structure SentenceCheck where
  source : SourceText
  condition : Result
  exclusion : Result

/-- Read every compiled sentence in the supplied Norm edition. This batch
entry needs a snapshot and discovered projections, not callbacks per article. -/
def compareProjections (snapshot : Snapshot) (projection : List SentenceShape) :
    List SentenceCheck :=
  let sources := (projection.map (·.site.source)).eraseDups.filter fun source =>
    source.provision.edition == snapshot.edition && match source.provision.law with
    | .registered law => snapshot.acceptsLaw law
    | .pending .. => false
  sources.map fun source =>
    ⟨source, compareConstituents snapshot source projection .condition,
      compareConstituents snapshot source projection .exclusion⟩

/-- Supplied by an independent syntax review, not by the provision author.
The extracted fragment must designate the named Norm role. The target is the
entire intended sibling subtree, not just the first predicate's text. -/
structure ReviewedAttachment where
  role : ConditionRelation
  fragment : String
  target : String

/-- Check an explicitly reviewed immediate-parent relation in the compiled
tree. Punctuation or other siblings are allowed. No attachment is guessed
from a condition field alone, and ambiguous spans are not scored. -/
def compareAttachment (snapshot : Snapshot) (source : SourceText)
    (projection : List SentenceShape) (expectation : ReviewedAttachment) : Result := Id.run do
  let some (norm, spans) := findEvidence snapshot source projection | return .unavailable
  if !(expectation.role.extractedText norm).contains expectation.fragment then return .unavailable
  let some modifier := uniqueSpan? source.quotation expectation.fragment | return .unavailable
  let some target := uniqueSpan? source.quotation expectation.target | return .unavailable
  if !(modifier.2 ≤ target.1 || target.2 ≤ modifier.1) then return .unavailable
  return if spans.any (fun left => left.span == modifier && left.parent.isSome &&
      spans.any (fun right => right.span == target && left.parent == right.parent))
    then .agrees else .differs

/-- Check independent lexical grouping against the same source. Required
parts may sit below intermediate constituents; they must be proper spans of a
single enclosing constituent. Flat Norms do not supply these parts by inference. -/
def compareReviewedParts (snapshot : Snapshot) (source : SourceText)
    (projection : List SentenceShape) (whole : String) (parts : List String) : Result := Id.run do
  let some (_, spans) := findEvidence snapshot source projection | return .unavailable
  let some outer := uniqueSpan? source.quotation whole | return .unavailable
  -- A component can recur elsewhere in the same sentence. Resolve its span
  -- inside the named constituent before requiring uniqueness.
  let within := ((source.quotation.drop outer.1).take (outer.2 - outer.1)).toString
  let some inner := parts.mapM (uniqueSpan? within) | return .unavailable
  if inner.isEmpty || inner.any (· == (0, within.length)) then return .unavailable
  return if spans.any (fun row => row.phrase && row.span == outer) &&
      inner.all (fun span =>
        spans.any (·.span == (outer.1 + span.1, outer.1 + span.2)))
    then .agrees else .differs

end CnLawNormVerify.SyntaxStructure
