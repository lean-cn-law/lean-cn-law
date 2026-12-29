import CnLaw.Kernel.Syntax.Tree.Static
import CnLaw.Kernel.Syntax.Reference.AttachmentChoice

/-! Resolve a hypothetical attachment on the selected source. A proposal
about syntax provides no alternative rule for evaluating legal facts. -/
namespace CnLaw.Syntax.Static
variable {E V : Type} {db : Archive E Label V} {key : ProvisionId} {s : Selected db key}

structure AttachmentChoice (s : Selected db key) where
  private mk ::
  key : Lean.Name
  host : Cursor s
  groups : List (List (Cursor s))
  prior : List (Cursor s)
  target : Cursor s
  reason : String

def Selected.syntaxEndpoint (source : Selected db key) (name : Lean.Name)
    (allowTerms := false) : Except Failure (Cursor source) := do
  let mut found := none
  for i in [:source.record.tree.index.nodes.size] do
    let some node := Cursor.at? source i | throw .invalidTree
    let matchesTerm := allowTerms && node.node.row.exports.any fun term =>
      match term with
      | .str _ suffix => Lean.Name.mkSimple suffix == name
      | _ => false
    if matchesTerm || node.node.row.grammar.details.syntaxRef == some name then
      if found.isSome then throw .conflict
      found := some node
  let some endpoint := found | throw .missingField
  return endpoint

private def overlaps (a b : Cursor s) : Bool :=
  a.node.first < b.node.stop && b.node.first < a.node.stop

private def attach (host : Cursor s) (c : LocalSyntaxCandidate) :
    Except Failure (AttachmentChoice s) := do
  let some name := c.key | throw .missingField
  if name.isAnonymous || c.reason.trimAscii.isEmpty then throw .missingEvidence
  let find := fun ref => s.syntaxEndpoint ref true
  let groups ← if c.modifiers.isEmpty then pure [[host]] else
    c.modifiers.mapM fun refs => refs.mapM find
  let prior ← c.fromTargets.mapM find
  let target ← find c.target
  unless prior.length == groups.length && prior.any (fun c =>
    c.node.first != target.node.first || c.node.stop != target.node.stop) do throw .wrongSource
  let mut seen := [target]
  for group in groups, old in prior do
    if group.isEmpty then throw .missingField
    let mut stop := none
    for part in group do
      if stop.any (· != part.node.first) || overlaps old part || seen.any (overlaps part) then
        throw .wrongSource
      stop := some part.node.stop
      seen := part :: seen
  return ⟨name,host,groups,prior,target,c.reason⟩

def Selected.attachments (source : Selected db key) :
    Except Failure (List (AttachmentChoice source)) := do
  let mut result := []
  let mut keys := []
  for i in [:source.record.tree.index.nodes.size] do
    let some host := Cursor.at? source i | throw .invalidTree
    for candidate in host.node.row.grammar.details.syntaxCandidates do
      let choice ← attach host candidate
      if keys.contains choice.key then throw .conflict
      keys := choice.key :: keys
      result := choice :: result
  return result.reverse

def Selected.selectSyntaxModel {Model Input Output : Type} (source : Selected db key)
    (request : Option Lean.Name) (defaultModel : Model) {observe : Model → Input → Output}
    (alternatives : List (SyntaxModelAlternative defaultModel observe)) :
    Except SyntaxSelectionError Model := do
  let some name := request | return defaultModel
  SyntaxModelAlternative.selectFromKeys (source.attachments.toOption.map fun cs => cs.map (·.key))
    name defaultModel alternatives

end CnLaw.Syntax.Static
