import CnLaw.Kernel.Syntax.Reference.Competition.Selected
import CnLaw.Kernel.Syntax.Reference.Terminology

/-! An optional discovery projection. Source selection and term resolution
never construct the catalogue or enumerate other editions. -/
namespace CnLaw.Syntax.Static

variable {E V : Type} {db : Archive E Label V} {key : ProvisionId} {s : Selected db key}

/-- The term owner is a stable legal provision, independent of its printed
number, the current edition and the namespace of the importing file. -/
def declarationId (owner : ProvisionId) (name : Lean.Name) : Terminology.TermId :=
  ⟨Lean.Name.str .anonymous owner.key ++ name⟩

/-- Count terminals once for the selected sentence. Branches occupy rows
but have no additional surface material. -/
private def tokenOffsets (selected : Selected db key) : Array Nat := Id.run do
  let mut count := 0
  let mut offsets := #[0]
  for node in selected.record.tree.index.nodes do
    if let .token _ := node.row.shape then count := count + 1
    offsets := offsets.push count
  return offsets

private def segment (offsets : Array Nat) (c : Cursor s) :
    Except Failure Terminology.SourceSegment := do
  let some first := offsets[c.node.start]? | throw .invalidTree
  let some last := offsets[c.id + 1]? | throw .invalidTree
  unless first < last do throw .invalidTree
  return ⟨first, last - first, c.spelling⟩

/-- A declaration may inherit a competition from one named descendant.
Only a direct checked citation can identify its external source. -/
def Cursor.inheritedTerm {registry : Registry E} [DecidableEq E]
    {selected : Selected registry key} (node : Cursor selected) :
    Except Failure Terminology.TermId := do
  let anchor ← node.readingAnchor
  if anchor.id == node.id then throw .wrongSource
  let [written] := anchor.node.row.grammar.references.filterMap
    (fun link => match link with | .exported name => some name | _ => none)
    | throw .missingField
  let citation ← anchor.resolve written
  return declarationId citation.targetKey citation.term

/-- Return only the defining spans. Independent interpretation certificates
and their offers are never inferred from the spelling or a shared head. -/
def Selected.declarations {registry : Registry E} [DecidableEq E]
    (selected : Selected registry key) :
    Except Failure (List Terminology.Entry) := do
  let offsets := tokenOffsets selected
  let mut entries : List Terminology.Entry := []
  for node in selected.record.tree.index.nodes do
    for name in node.row.exports do
      if name.isAnonymous then throw .wrongSource
      let t ← selected.term name
      let parts ← t.segments.mapM (segment offsets)
      let span ← match parts with
        | [] => segment offsets t.origin
        | first :: _ => pure ⟨first.firstToken, 0, String.join (parts.map (·.text))⟩
      let inherited ← if t.origin.node.row.grammar.references.any (fun
          | .inherited _ => true | _ => false) then do
        pure [← t.origin.inheritedTerm]
      else pure []
      entries := { term := declarationId key name, spelling := span.text
                   source := selected.record.site.source, firstToken := span.firstToken
                   tokenCount := span.tokenCount, declaresTerm := true, models := []
                   sourceSegments := parts, interpretationSources := inherited } :: entries
  return entries.reverse

/-- A reference is located on the citing sentence, even when it spells
the same text as the declaration. The target identity comes from the
validated source resolution, never from a repeated substring. -/
def Selected.termUses {registry : Registry E} [DecidableEq E]
    (selected : Selected registry key) : Except Failure (List Terminology.Entry) := do
  let offsets := tokenOffsets selected
  let mut entries : List Terminology.Entry := []
  for i in [:selected.record.tree.index.nodes.size] do
    let some c := Cursor.at? selected i | throw .invalidTree
    for link in c.node.row.grammar.references do
      let .exported name := link | continue
      let resolved ← c.resolve name
      let span ← segment offsets c
      entries := { term := declarationId resolved.targetKey resolved.term
                   spelling := span.text, source := selected.record.site.source
                   firstToken := span.firstToken, tokenCount := span.tokenCount
                   declaresTerm := false, models := [] } :: entries
  return entries.reverse

/-- Full discovery is explicit. Each occurrence retains its own source
and token position, while lookup can group printings of the same legal
identity. A date-like citation is never converted into an effective date. -/
def Article.discoverTerms {Time : Type} [DecidableEq E] [Hashable E]
    (a : Article E Label Bindings) (archive : Registry E)
    (windows : Edition.PreparedWindowLookup E Time) : Except Failure (List Terminology.Entry) := do
  let mut rows := #[]
  for (edition,i) in a.domain.editions.zipIdx do
    unless a.scope.contains i do continue
    let some ref := windows.referenceFor? edition | throw .missingEvidence
    unless ref.instrument == a.instrument && archive.reference edition == some ref do
      throw .wrongSource
    let recorded := windows.recordedWindows [edition]
    for sentence in a.sentences do
      unless sentence.scope.contains i do continue
      let id := a.key sentence.owner
      let selected ← archive.atEdition id edition
      for entry in ← selected.declarations do
        rows := rows.push { entry with
          printedProjection := some (Lean.Name.str .anonymous id.key)
          varyingTree := true
          recordedWindows := recorded }
  return rows.toList

/-- Publish offers only for the actual cited term on an occurrence whose
complete comparison bundle has been bound. Editorial descriptions and
contexts do not participate in the selection or change the candidates. -/
def Competition.termEntry {registry : Registry E} [DecidableEq E]
    {selected : Selected registry key} {c : Cursor selected} {T : Type}
    (contest : Competition c T)
    (descriptions : List (Lean.Name × String × Option LegalModel.RequiredEditionContext)) :
    Except Failure Terminology.Entry := do
  unless descriptions.map Prod.fst == contest.roster.keys do throw .conflict
  let [written] := c.node.row.grammar.references.filterMap
    (fun link => match link with | .exported name => some name | _ => none)
    | throw .missingField
  let cited ← c.resolve written
  let span ← segment (tokenOffsets selected) c
  let [node] := c.node.row.names | throw .conflict
  let models := descriptions.map fun (name,text,context) =>
    ({ declaration := name, proposal := text, requiredContext := context
       proofNode := some node
       comparedWith := contest.roster.keys.filter (· != name) } : Terminology.Offer)
  return { term := declarationId cited.targetKey cited.term
           spelling := span.text, source := selected.record.site.source
           firstToken := span.firstToken, tokenCount := span.tokenCount
           declaresTerm := false, models }

end CnLaw.Syntax.Static
