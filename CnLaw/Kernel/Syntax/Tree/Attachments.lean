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

/-- A request can resolve several local syntax endpoints and their incoming
claims without rescanning the selected sentence for each link. -/
structure SyntaxLinks (source : Selected db key) where
  private mk ::
  endpoints : Std.TreeMap Lean.Name (List Nat) Lean.Name.cmp
  appositionClaims : List (Nat × ConfirmedApposition)

/-- Query the already certified named index, but only the specific names
declared as structural endpoints on that actual node. A semantic model
name sharing the node does not inherit endpoint authority. -/
private def namedSyntaxEndpoints (index : Index Label V) (name : Lean.Name) : List Nat :=
  let owner := index.nodes.back?.bind (·.row.names.head?)
  let namedExact := index.named[name]?
  let namedScoped := if name.getPrefix.isAnonymous then
    owner.bind (fun o => index.named[o ++ name]?)
  else none
  ([namedExact,namedScoped].filterMap id).filter fun i =>
    (index.nodes[i]?).any fun node =>
      node.row.grammar.details.syntaxRefs.any fun anchorName =>
        anchorName == name || owner.any (fun o => o ++ anchorName == name)

def Selected.syntaxLinks (source : Selected db key) (allowTerms := false) :
    Except Failure (SyntaxLinks source) := do
  let mut endpoints : Std.TreeMap Lean.Name (List Nat) Lean.Name.cmp := {}
  let mut claims := []
  let index := source.record.tree.index
  for i in [:index.nodes.size] do
    let some node := Cursor.at? source i | throw .invalidTree
    let details := node.node.row.grammar.details
    let terms := if allowTerms then node.node.row.exports.filterMap (fun term =>
      match term with | .str _ suffix => some (Lean.Name.mkSimple suffix) | _ => none) else []
    -- Native structural aliases are already in Index.named. Only aliases
    -- absent at this exact position and optional term spellings need entries.
    let remaining := details.syntaxRefs.filter fun name => !(namedSyntaxEndpoints index name).contains i
    for name in (remaining ++ terms).eraseDups do
      endpoints := endpoints.insert name (i :: endpoints.getD name [])
    if let some edge := details.confirmedApposition then claims := (i,edge) :: claims
  return ⟨endpoints,claims.reverse⟩

def SyntaxLinks.endpoint (links : SyntaxLinks s) (name : Lean.Name) : Except Failure (Cursor s) := do
  match (links.endpoints.getD name [] ++ namedSyntaxEndpoints s.record.tree.index name).eraseDups with
  | [] => throw .missingField
  | [id] =>
    let some node := Cursor.at? s id | throw .invalidTree
    return node
  | _ => throw .conflict

def Selected.syntaxEndpoint (source : Selected db key) (name : Lean.Name)
    (allowTerms := false) : Except Failure (Cursor source) := do
  (← source.syntaxLinks allowTerms).endpoint name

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
