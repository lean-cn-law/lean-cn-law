import CnLaw.Kernel.Syntax.Query.SourceQueries.Bindings

/-! Source queries: predicates. -/
namespace CnLaw.Syntax

open CnLaw.Organization
open Objects (ObjectId)

private def ClauseTree.argumentBinding? (node : ClauseTree Component)
    (role : UD.DepRel) (source : GornAddress) : Option SourceArgumentBinding := do
  if [.csubj, .ccomp, .xcomp].contains role then
    -- An open complement may realize a verbal phrase; an actual
    -- complement is kept as a whole, including any inner subject.
    guard (node.value.cat.linguistic == some .S ||
      (role == .xcomp && node.value.cat.linguistic == some (.lex .VERB)))
    if role == .xcomp && node.children.isEmpty && node.value.cat.linguistic == some (.lex .VERB) then
      return ⟨role, source, .dependent (sourceBindingOf source node.value), [], none⟩
    return ⟨role, source, .clause (sourceBindingOf source node.value), [], none⟩
  let adpositional := [.obl, .advmod].contains role &&
    node.value.cat.linguistic == some (.lex .ADP)
  let projection := if adpositional then node.adpositionalProjection? .obl else none
  -- The same immediate grammar projection supplies both actual source
  -- occurrences; the nominal reader below does not repeat this selection.
  let adposition : Option (GornAddress × Option (SourceBinding (Option ObjectId))) := do
    let some selected := projection | none
    let some head := node.children[selected.headIndex]? | none
    let path := source * (⟨[selected.headIndex]⟩ : GornAddress)
    return (path, sourceBindingOf path head.value)
  let nominal : Option (GornAddress × ClauseTree Component) :=
    if adpositional then do
      let some selected := projection | none
      let some argument := node.children[selected.complementIndex]? | none
      return (source * ⟨[selected.complementIndex]⟩, argument)
    else if [.nsubj, .obj, .iobj, .obl].contains role then some (source, node)
    else none
  -- An adverbial clause or a non-nominal modifier can still be represented
  -- as a dependent; it does not invent a nominal reference.
  guard (!adpositional || projection.isSome || (role == .advmod && !(node.children.any (·.value.cat.dependency == some .obl))))
  if !([.nsubj, .obj, .iobj, .obl].contains role) && nominal.isNone then
    return ⟨role, source, .dependent (ClauseTree.directModifierBinding? node source), [], adposition⟩
  let some (origin, nominal) := nominal | none
  let resolved ← ClauseTree.nominalArgumentBindings? nominal
  guard (!resolved.members.isEmpty)
  return ⟨role, source, .nominal (resolved.members.map (·.rebase origin)),
    resolved.geometry.map (·.rebase origin), adposition⟩

private def predicateArgumentRole (role : UD.DepRel) : Bool :=
  decide role.IsCore || [.obl, .advmod, .amod, .nmod, .acl, .advcl, .aux].contains role

/-- A genuine group modality is a typed, identified source payload, not
an object, arbitrary semantic model, or second lexical action. -/
private def projectionModality? (label : PhraseStructure.Tree.Label
    (ClauseCategory Component) (CnLaw.LegalModel.SourceComponent Component)) (path : GornAddress) :
    Option (SourceBinding CnLaw.NKind) := do
  let [payload] := label.cat.payloads | none
  guard (payload.identity.isNone && payload.referent.isNone)
  let binding ← sourceBindingOf path label
  binding.projectMeaning? fun meaning => match meaning with
    | .modality kind => some kind
    | _ => none

/-- One head projection chain, with every traversed layer kept so its
actual marked dependents are not dropped. Only a unique unmarked
verbal child can carry the head onward; an independent semantic sibling,
an overt lexical head, or an attached embedded clause is not transparent. -/
private def ClauseTree.predicateProjectionLayers (origin : ClauseTree Component) :
    List (GornAddress × ClauseTree Component) :=
  let rec walk (fuel : Nat) (current : ClauseTree Component) : List (GornAddress × ClauseTree Component) :=
    match fuel with
    | 0 => [(⟨[]⟩, current)]
    | fuel + 1 =>
      let label := current.value
      let sentence := label.cat.linguistic == some .S
      let eligible := sentence || (label.cat.linguistic == some (.lex .VERB) &&
        (label.cat.payloads.isEmpty || (projectionModality? label ⟨[]⟩).isSome))
      let nested := current.children.zipIdx.filter (fun (child, _) =>
        child.value.cat.linguistic == some (.lex .VERB) && child.value.cat.dependency.isNone &&
        !child.children.isEmpty &&
        (match child.value with | .phrase _ .adjunction => false | _ => true))
      let chain := if eligible then
        match nested with
        | [(next, index)] =>
          if current.children.zipIdx.all (fun (sibling, i) =>
            i == index || (sibling.value.cat.dependency.any predicateArgumentRole) ||
              (sibling.children.isEmpty && sibling.value.cat.payloads.isEmpty && sibling.value.cat.fields.isEmpty &&
                ([some (.lex .PART), some (.lex .PUNCT)].contains sibling.value.cat.linguistic ||
                  -- The connective belongs to this actual conjunct; it is
                  -- not an independent predicate or a lexical qualification.
                  (label.cat.dependency == some .conj &&
                    sibling.value.cat.linguistic == some (.lex .CCONJ) &&
                    sibling.value.cat.dependency == some .cc) ||
                  -- An explicitly marked grammatical support verb carries
                  -- the independently interpreted content projection, not
                  -- another action. A bound lexical verb is never transparent.
                  (sibling.value.cat.linguistic == some (.lex .VERB) &&
                    sibling.value.cat.dependency == some .compound))))
          then (walk fuel next).map (fun (localPath, layer) => (⟨[index]⟩ * localPath, layer))
          else []
        | _ => []
        else []
      (⟨[]⟩, current) :: chain
  -- Visit the unique selected projection chain, not all unrelated
  -- content subtrees. The input tree's height bounds every descent.
  walk (origin.height + 1) origin

/-- The same checked predicate-head and conjunct edges govern subject
inheritance within a main or explicitly controlled predicate projection. -/
private def ClauseTree.predicateProjectionPath (tree : ClauseTree Component)
    (fromPath path : GornAddress) : Bool :=
  path.depth ≥ fromPath.depth && path.take fromPath.depth == fromPath &&
    (List.range (path.depth - fromPath.depth)).all fun offset => Id.run do
      let depth := fromPath.depth + offset
      let parentPath := path.take depth
      let childPath := path.take (depth + 1)
      let some index := childPath.toList.getLast? | return false
      let some (parent : ClauseTree Component) := tree.subtreeAt parentPath | return false
      let projected := (ClauseTree.predicateProjectionLayers parent).any
        (fun (localPath, _) => localPath.toList == [index])
      if projected then return true
      unless parent.value.cat.linguistic == some (.lex .VERB) do return false
      let some view := (ClauseTree.layout parent).tree? ((ClauseTree.components parent).map (·.text)) | return false
      let some layout := Tree.coordinationLayout? view | return false
      return layout.members.contains index && layout.shared.all (fun (_, mode) => mode == .distributive)

/-- An author may settle genuine implicit-subject control at the actual
nonfinite clause boundary. The ordinary projection path remains independent:
a detached, finite, nominal or overt-subject construction cannot use this mark. -/
private def ClauseTree.controlledProjection? (tree : ClauseTree Component)
    (clause path : GornAddress) : Option GornAddress := do
  let candidates := (List.range (path.depth - clause.depth)).filterMap fun offset => do
    let root := path.take (clause.depth + offset + 1)
    match tree.subtreeAt root with
    | some node =>
      if node.value.cat.note.any PhraseReview.controlledSubject then some (root, node) else none
    | none => none
  let [(root, node)] := candidates | none
  guard (node.value.cat.linguistic == some (.lex .VERB) &&
    ([some .xcomp, some .advcl] : List (Option UD.DepRel)).contains node.value.cat.dependency &&
    !(node.children.any (fun child => [some .nsubj, some .csubj].contains child.value.cat.dependency)))
  -- Each intervening nonfinite verbal/adpositional projection belongs
  -- to this enclosing clause. A nominal or finite host is not a controller.
  guard ((List.range (root.depth - clause.depth - 1)).all fun offset => Id.run do
    let some host := tree.subtreeAt (root.take (clause.depth + offset + 1)) | return false
    return [some (.lex .VERB), some (.lex .ADP)].contains host.value.cat.linguistic &&
      !([some .ccomp, some .csubj, some .acl, some .obj, some .iobj, some .nmod].contains host.value.cat.dependency) &&
      !(host.children.any (fun child => [some .nsubj, some .csubj].contains child.value.cat.dependency)))
  guard (tree.predicateProjectionPath root path)
  return root

/-- A clause's overt subject belongs to its predicate projection. A nested
member can inherit it only along actual head-projection steps, validated
native conjunct edges, or an explicitly interpreted nonfinite controller. -/
private def ClauseTree.governingSubjectClause? (tree : ClauseTree Component)
    (path : GornAddress) (origin : ClauseTree Component) : Option GornAddress := do
  let clause ← tree.enclosingClauseAt? path
  if path == clause then return ← tree.coordinatedClauseSubject? path
  guard (path.depth > clause.depth)
  if path.depth == clause.depth + 1 && origin.value.cat.dependency.isNone then return clause
  guard (tree.predicateProjectionPath clause path || (tree.controlledProjection? clause path).isSome)
  return clause

/-- Resolve named dependent roles at an actual predicate occurrence.
A modal head can bind a typed legal effect instead of an ObjectId.
An overt subject in its own clause is independent of the subjects of
embedded clauses; an oblique argument retains its role and source. -/
private def ClauseTree.predicateFrameWithHeadAt? (tree : ClauseTree Component) (path : GornAddress)
    (chosenHead : Option GornAddress) : Option SourcePredicateFrame := do
  let some origin := tree.subtreeAt path | none
  let sentence := origin.value.cat.linguistic == some .S
  guard (sentence || [some (.lex .VERB), some (.lex .ADJ), some (.lex .ADP)].contains origin.value.cat.linguistic)
  let copulas := origin.children.filter (·.value.cat.dependency == some .cop)
  guard (copulas.length ≤ 1 && copulas.all (fun child =>
    [some (.lex .AUX), some (.lex .VERB)].contains child.value.cat.linguistic))
  -- A language need not print a copula. A genuine overt subject and
  -- exactly one unmarked nominal/adjectival predicate license the same
  -- actual predicate geometry, without inventing a lexical verb.
  let zeroCopular := sentence && copulas.isEmpty &&
    (origin.children.filter (fun child => child.value.cat.dependency == some .nsubj)).length == 1 &&
    (origin.children.filter (fun child => child.value.cat.dependency.isNone &&
      (child.value.cat.isNominalConstituent || child.value.cat.linguistic == some (.lex .ADJ)))).length == 1 &&
    !(origin.children.any fun child => child.value.cat.dependency.isNone &&
      [some (.lex .VERB),some (.lex .ADP)].contains child.value.cat.linguistic)
  let copular := sentence && (!copulas.isEmpty || zeroCopular)
  let layers := if copular then [(path, origin)] else
    ((ClauseTree.predicateProjectionLayers origin).map fun (localPath, layer) => (path * localPath, layer))
  let some (nodePath, node) := layers.getLast? | none
  let eligible : ClauseTree Component → Bool := fun child =>
    child.value.cat.dependency.isNone &&
      (if copular then
        (child.value.cat.isNominalConstituent || child.value.cat.linguistic == some (.lex .ADJ))
       else if node.value.cat.linguistic == some (.lex .ADP) then
         child.value.cat.linguistic == some (.lex .ADP)
       else [some (.lex .VERB), some (.lex .ADJ)].contains child.value.cat.linguistic) &&
      (!child.value.cat.fields.isEmpty || !child.value.cat.payloads.isEmpty)
  let nominalHead : Option SourceNominalMember ← if copular then do
    let projections := node.children.zipIdx.filter fun (child, _) =>
      child.value.cat.dependency.isNone &&
        (child.value.cat.isNominalConstituent || child.value.cat.linguistic == some (.lex .ADJ))
    let [(part, index)] := projections | none
    if part.value.cat.isNominalConstituent then
      let resolved ← ClauseTree.nominalArgumentBindings? part
      let [member] := resolved.geometry | none
      guard member.headBinding.isSome
      pure (some (member.rebase (nodePath * (⟨[index]⟩ : GornAddress))))
    else pure none
  else pure none
  let heads := node.children.filter eligible
  let directLexical := heads.filter (·.children.isEmpty)
  let selected : Option (GornAddress × Option (SourceBinding (Option ObjectId))) ← match chosenHead with
    | none => do
      -- A single-frame query cannot silently select the first member of
      -- a coordinated lexical head. Plural queries use the verified paths.
      guard (!(node.children.any (fun child => child.value.cat.dependency == some .conj &&
        [some (.lex .VERB), some (.lex .ADJ)].contains child.value.cat.linguistic)))
      pure none
    | some head => do
      guard (!copular && head.depth == nodePath.depth + 1 && head.take nodePath.depth == nodePath)
      let some index := head.toList.getLast? | none
      let view ← (ClauseTree.layout node).tree? ((ClauseTree.components node).map (·.text))
      let layout ← Tree.coordinationLayout? view
      guard (layout.members.contains index &&
        layout.shared.all (fun (_, mode) => mode == .distributive))
      let some child := node.children[index]? | none
      guard (child.children.isEmpty &&
        [some (.lex .VERB), some (.lex .ADJ)].contains child.value.cat.linguistic)
      let binding := sourceBindingOf head child.value
      guard (binding.isSome || (child.value.cat.fields.isEmpty && child.value.cat.payloads.isEmpty))
      pure (some (head, binding))
  let candidate : Option (SourceBinding (Option ObjectId)) :=
    if let some (_, binding) := selected then binding
    else if let some member := nominalHead then member.headBinding
    else if !copular && node.value.cat.linguistic == some (.lex .VERB) &&
        directLexical.isEmpty then do
      -- An explicit model on the whole predicate is authoritative
      -- when there is no bound lexical head. A named subordinate
      -- coordination is not itself the governing predicate.
      let own := (sourceBindingOf nodePath node.value).filter
        (fun b => b.value.isSome || b.referent.isSome)
      if let some bound := own then return bound
      else
        let head ← ClauseTree.uniqueSourceHead? node eligible
        return head.rebase nodePath
    else do
      let head ← ClauseTree.uniqueSourceHead? node eligible
      return head.rebase nodePath
  -- A grammatical carrier has an actual source location but need not
  -- manufacture a semantic declaration or ObjectId. Never choose it as
  -- a fallback for multiple or invalid bound heads.
  let headSource : GornAddress ← match selected, candidate with
    | some (head, _), _ => some head
    | none, some binding => some binding.source
    | none, none => do
      guard (!copular && heads.isEmpty)
      let some (index, _) := ClauseTree.uniqueSourceChild? node (fun child =>
        child.children.isEmpty && child.value.cat.dependency.isNone &&
        [some (.lex .VERB), some (.lex .ADJ)].contains child.value.cat.linguistic &&
        child.value.cat.fields.isEmpty && child.value.cat.payloads.isEmpty) | none
      pure (nodePath * (⟨[index]⟩ : GornAddress))
  let mut arguments : List SourceArgumentBinding := []
  if let some clause := tree.governingSubjectClause? path origin then
    let some surrounding := tree.subtreeAt clause | none
    for (child, index) in surrounding.children.zipIdx do
      if let some role := child.value.cat.dependency then
        if [.nsubj, .csubj].contains role then
          let argument ← ClauseTree.argumentBinding? child role (clause * ⟨[index]⟩)
          guard (!(arguments.any (·.role == role)))
          arguments := arguments ++ [argument]
  for (layerPath, layer) in layers do
    for (child, index) in layer.children.zipIdx do
      if let some role := child.value.cat.dependency then
        if predicateArgumentRole role || (copular && role == .cop) then
          let argument ← ClauseTree.argumentBinding? child role (layerPath * ⟨[index]⟩)
          if decide role.IsCore then guard (!(arguments.any (·.role == role)))
          arguments := arguments ++ [argument]
  let scopeBindings := layers.filterMap (fun (layerPath, layer) => projectionModality? layer.value layerPath)
  return ⟨path, headSource, candidate, arguments, nominalHead, scopeBindings⟩

/-- Resolve a unique grammatical predicate without guessing a coordinated
member from token order. The plural source resolver uses the same function. -/
def ClauseTree.predicateFrameAt? (tree : ClauseTree Component) (path : GornAddress) :
    Option SourcePredicateFrame :=
  tree.predicateFrameWithHeadAt? path none

/-- A marked dependent of a nominal head's own projection. The head may
carry an independent typed meaning instead of an object identity. Do not
borrow a content clause from a different nominal or change legal effect. -/
private def ClauseTree.nominalMemberDependentsFrom? (actual : ClauseTree Component)
    (argument : SourceArgumentBinding) (member : SourceBinding (Option ObjectId))
    (role : UD.DepRel) : Option (List GornAddress) := do
  guard (actual.value.cat.dependency == some argument.role && argument.bindings.contains member)
  let [geometry] := argument.nominalStructure.filter (·.headBinding == some member) | none
  guard (geometry.headSource == member.source)
  return geometry.dependentAddresses role

/-- Public queries may receive an arbitrary candidate binding. Resolve
and check it against the actual argument once; internal frame construction
already owns the freshly derived binding and need not repeat this walk. -/
def ClauseTree.nominalMemberDependents? (tree : ClauseTree Component)
    (argument : SourceArgumentBinding) (member : SourceBinding (Option ObjectId))
    (role : UD.DepRel) : Option (List GornAddress) := do
  let some actual := tree.subtreeAt argument.source | none
  let resolved ← ClauseTree.argumentBinding? actual argument.role argument.source
  guard (resolved == argument)
  ClauseTree.nominalMemberDependentsFrom? actual resolved member role

def ClauseTree.predicateFrameFor? (tree : ClauseTree Component) (key : Lean.Name) :
    Option SourcePredicateFrame := do
  let some (path, _) := tree.fieldOccurrence? key | none
  tree.predicateFrameAt? path

def ClauseTree.predicateFrame (tree : ClauseTree Component) (key : Lean.Name)
    (valid : (tree.predicateFrameFor? key).isSome = true) : SourcePredicateFrame :=
  (tree.predicateFrameFor? key).get valid

/-- The normative effect of an explicitly modeled source predicate.
The type/role checks on the realized tree reject missing or multiple
modality sources rather than defaulting to a legal effect. -/
def ClauseTree.predicateModalityFor? (tree : ClauseTree Component) (key : Lean.Name) :
    Option CnLaw.NKind :=
  (tree.predicateFrameFor? key).bind SourcePredicateFrame.modality?

def ClauseTree.predicateModality (tree : ClauseTree Component) (key : Lean.Name)
    (valid : (tree.predicateModalityFor? key).isSome = true) : CnLaw.NKind :=
  (tree.predicateModalityFor? key).get valid

/-- The coordinated source predicate reader is independent of declaration
names. Both named phrases and structural item locations use the same
native coordination and per-member frame resolution. -/
def ClauseTree.predicateExtentFrames? (tree : ClauseTree Component)
    (path : GornAddress) (coordinated : Bool) : Option (List SourcePredicateFrame) :=
  let rec readAt (fuel : Nat) (extent : GornAddress) (requiresGroup : Bool) :
      Option (List SourcePredicateFrame) := do
    match fuel with
    | 0 => none
    | fuel + 1 =>
      let some (part : ClauseTree Component) := tree.subtreeAt extent | none
      let layers := ClauseTree.predicateProjectionLayers part
      let some (localPath, node) := layers.getLast? | none
      let group := extent * localPath
      -- An explicit clause link supplies two actual clause occurrences.
      -- Contrast is not itself a positive conjunct or a condition.
      if let some (.contrast, some support, some focus) := node.value.cat.link then
        guard (support != focus)
        let some supporting := node.children[support]? | none
        let some focal := node.children[focus]? | none
        guard ([some .S, some (.lex .VERB)].contains supporting.value.cat.linguistic &&
          [some .S, some (.lex .VERB)].contains focal.value.cat.linguistic)
        guard (node.children.zipIdx.all fun (child, index) =>
          index == support || index == focus ||
            (child.children.isEmpty && child.value.cat.payloads.isEmpty && child.value.cat.fields.isEmpty &&
              [some (.lex .CCONJ), some (.lex .PUNCT)].contains child.value.cat.linguistic))
        let left ← readAt fuel (group * ⟨[support]⟩) false
        let right ← readAt fuel (group * ⟨[focus]⟩) false
        return if support < focus then left ++ right else right ++ left
      let view ← (ClauseTree.layout node).tree? ((ClauseTree.components node).map (·.text))
      match Tree.coordinationLayout? view with
      | none =>
        guard (!requiresGroup)
        guard (!(node.children.any (fun child => child.value.cat.dependency == some .conj &&
          [some (.lex .VERB), some (.lex .ADJ)].contains child.value.cat.linguistic)))
        (tree.predicateFrameAt? extent).map (fun frame => [frame])
      | some layout =>
        guard (layout.shared.all fun (_, mode) => mode == .distributive)
        let some members := layout.members.mapM (fun index =>
          (node.children[index]?).map (index, ·)) | none
        if members.all (fun (_, child) => child.children.isEmpty) then
          -- A shared local argument is already read at the lexical group.
          layout.members.mapM fun index =>
            tree.predicateFrameWithHeadAt? extent (some (group * ⟨[index]⟩))
        else do
          -- Lexical and phrasal members share the one source resolver.
          -- A locally modal phrase is not forced to borrow another member's
          -- auxiliary. Only a dependent of a validated enclosing projection
          -- or the actual distributive group is projected to every member.
          let frames ← members.mapM fun (index, child) =>
            if child.children.isEmpty then
              (tree.predicateFrameWithHeadAt? group (some (group * ⟨[index]⟩))).map fun frame => [frame]
            else readAt fuel (group * ⟨[index]⟩) false
          let sharedLayers ← layers.dropLast.mapM fun (path, layer) =>
            layer.children.zipIdx.filterMapM fun (child, index) => do
              if let some role := child.value.cat.dependency then
                if predicateArgumentRole role then
                  return some (← ClauseTree.argumentBinding? child role (extent * path * ⟨[index]⟩))
              pure none
          let shared ← layout.shared.filterMapM fun (index, _) => do
            let some child := node.children[index]? | none
            if let some role := child.value.cat.dependency then
              if predicateArgumentRole role then
                return some (← ClauseTree.argumentBinding? child role (group * ⟨[index]⟩))
            pure none
          let shared := sharedLayers.flatten ++ shared
          frames.flatten.mapM fun frame => do
            let args := (frame.arguments ++ shared).eraseDups
            guard (((args.filter fun arg => decide arg.role.IsCore).map (·.role)).eraseDups.length ==
              (args.filter fun arg => decide arg.role.IsCore).length)
            let scopeBindings := layers.filterMap (fun (p, layer) => projectionModality? layer.value (extent * p))
            return { frame with arguments := args, scopedModalities := (scopeBindings ++ frame.scopedModalities).eraseDups }
  readAt (tree.height + 1) path coordinated

def ClauseTree.predicateFramesAt? (tree : ClauseTree Component) (path : GornAddress) :
    Option (List SourcePredicateFrame) :=
  tree.predicateExtentFrames? path true

/-- A condition can be an actual qualified nominal, an actual
predication, or an independently bound atomic object. The case provider
sees the selected structure and cannot replace its arguments. -/
inductive SourceConditionContent where
  | atomic
  | nominal (frame : SourceNominalFrame)
  | predicate (frame : SourcePredicateFrame)
  deriving BEq

structure SourceConditionBinding where
  binding : SourceBinding ObjectId
  role : UD.DepRel
  content : SourceConditionContent
  governed : List (SourceBinding ObjectId) := []
  deriving BEq

private def ClauseTree.conditionNominalProjection? (tree : ClauseTree Component)
    (binding : SourceBinding ObjectId) (address : GornAddress) : Option SourceNominalFrame :=
  ((List.range (binding.source.depth + 1)).map binding.source.take |>.filter
    (fun parent => parent.depth ≥ address.depth)).findSome? fun parent => do
      let some part := tree.subtreeAt parent | none
      let resolved ← ClauseTree.nominalArgumentBindings? part
      let [frame] := (resolved.frames.map (·.rebase parent)).filter (·.headBinding == binding) | none
      return frame

/-- The actual nominal attachment, not the enclosing norm or an
unrelated ancestor, gives an explicitly selected modifier its owner.
A local nominal can appear in several ancestor projections; all such
views identify the same source occurrence. -/
private def ClauseTree.nominalConditionSources (tree : ClauseTree Component)
    (binding : SourceBinding ObjectId) : List SourceConditionBinding := Id.run do
  let ancestors := (List.range binding.source.depth).reverse.map binding.source.take
  let candidates : List SourceNominalAttachment := ancestors.flatMap fun parent =>
    if let some part := tree.subtreeAt parent then
      if part.value.cat.isNominalConstituent then
        ((ClauseTree.nominalFrames part |>.getD []).map (·.rebase parent)).flatMap (·.ordinaryAttachments)
      else []
    else []
  let results := candidates.eraseDups.filterMap fun edge => do
    match edge.facet with
    | .bound modifier =>
      guard (modifier == binding.optionalObject)
      let content := match tree.conditionNominalProjection? binding edge.attachment with
        | some nominal => .nominal nominal
        | none => .atomic
      return (⟨binding, edge.role, content, [edge.governed]⟩ : SourceConditionBinding)
    | .predication _ =>
      guard (binding.source.take edge.attachment.depth == edge.attachment)
      let frames ← tree.predicateExtentFrames? edge.attachment false
      -- Resolve the actual condition against exactly one member of the
      -- existing source predicate extent, never the first conjunct.
      let [actual] := frames.filterMap (fun frame => do
        if frame.headSource == binding.source && frame.headBinding == some binding.optionalObject then
          return (⟨binding, edge.role, .predicate frame, [edge.governed]⟩ : SourceConditionBinding)
        let [argument] := frame.arguments.filter (fun arg =>
          arg.bindings.contains binding.optionalObject) | none
        return (⟨binding, argument.role, .predicate frame, [edge.governed]⟩ : SourceConditionBinding)) | none
      return actual
  return results.eraseDups

def ClauseTree.conditionSource? (tree : ClauseTree Component) (key : Lean.Name) :
    Option SourceConditionBinding := do
  let (path, object) ← tree.conditionObjectAt? key
  let some node := tree.subtreeAt path | none
  let binding ← (sourceBindingOf path node.value).bind SourceBinding.object?
  guard (binding.value == object)
  -- Only an actual native nominal-modifier edge can establish its owner.
  -- Conditions on an argument of the modifier remain independent.
  let hasModifier := ((List.range (path.depth + 1)).map path.take).any fun parent =>
    (tree.subtreeAt parent).any (fun part => part.value.cat.dependency.any
      (fun role => [UD.DepRel.nmod, .compound, .amod, .acl].contains role))
  if hasModifier then
    match tree.nominalConditionSources binding with
    | [] => pure ()
    | first :: rest =>
      -- The established shared attachment graph can bind one actual
      -- modifier to several distinct governed occurrences. Aggregate only
      -- the identical source binding, role and content; differing
      -- interpretations remain unresolved.
      guard (rest.all fun qualified =>
        qualified.binding == first.binding && qualified.role == first.role &&
          qualified.content == first.content)
      return {first with governed := (first.governed ++ rest.flatMap (·.governed)).eraseDups}
  let (role, address) ← tree.conditionAttachment? key [.nsubj, .csubj, .obj, .iobj, .advmod, .advcl]
  tree.checkConditionArgument? key role address
  let ancestors := (List.range (path.depth + 1)).map path.take |>.filter
    (fun parent => parent.depth ≥ address.depth)
  if let some frame := tree.conditionNominalProjection? binding address then
    return ⟨binding, role, .nominal frame, []⟩
  let predicate := ancestors.findSome? fun parent => do
    let frame ← tree.predicateFrameAt? parent
    guard (frame.headSource == path && frame.headBinding == some binding.optionalObject)
    return frame
  if let some frame := predicate then return ⟨binding, role, .predicate frame, []⟩
  return ⟨binding, role, .atomic, []⟩

/-- Case providers receive actual condition bindings and frames; the
same condition evaluator retains its observations and pending facts. -/
structure SourceConditionEvidence where
  observe : SourceConditionBinding → FactStatus

instance [ObservedConditionInput Input] : ConditionEvidence.{u} SourceConditionEvidence Input where
  reader source _ key := do
    let bound ← source.conditionSource? key
    return fun facts => facts.observe bound
  input source _ observations := ObservedConditionInput.fromObservations source observations


/-- A selected actual sentence supplies its native root frames on demand. A stale
reading cannot validate a different sentence; no other edition is constructed. -/
def NativeSentenceSource.predicateFrames? (source : NativeSentenceSource) :
    Option (List SourcePredicateFrame) := do
  guard (source.hasSelectedProvision && source.tree.matchesReading source.reading)
  source.tree.predicateExtentFrames? ⟨[]⟩ false

/-- Each actual nominal modality owns its own grammatical content.
The governing frame already identifies its holder and source assertion.
No author needs to enumerate roles or reconstruct a tuple of effects. -/
structure SourceNormativePosition where
  modality : SourceBinding CnLaw.NKind
  contents : List SourcePredicateFrame
  deriving BEq

/-- An actual predicative nominal qualifier is attached to its own
argument member, not automatically a normative action or a rule trigger. -/
structure SourceNominalPredication where
  target : SourceBinding (Option ObjectId)
  role : UD.DepRel
  predicate : SourcePredicateFrame
  deriving BEq

/-- One actual restrictive predicate group of a nominal occurrence.
Group polarity applies to the whole locally attached predicate, not to
the surrounding legal rule or to a different nominal member. -/
structure SourceNominalPredicateGroup where
  target : SourceBinding (Option ObjectId)
  role : UD.DepRel
  attachment : GornAddress
  grouping : ConditionGrouping
  predicates : List SourcePredicateFrame

/-- Use the actual local relative attachment and the existing condition
algebra. Unsupported nested grouping is not flattened silently. -/
def ClauseTree.nominalPredicateGroup? (tree : ClauseTree Component)
    (target : SourceBinding (Option ObjectId)) (role : UD.DepRel)
    (attachment : GornAddress) : Option SourceNominalPredicateGroup := do
  guard ([UD.DepRel.acl,.amod].contains role)
  let some node := tree.subtreeAt attachment | none
  guard (node.value.cat.dependency == some role)
  let predicates ← tree.predicateExtentFrames? attachment false
  guard (!predicates.isEmpty)
  -- A grouped argument is not a nested predicate operation. Inspect only
  -- the actual head projection, not descendants belonging to its arguments.
  guard (predicates.all fun frame =>
    (List.range (frame.headSource.depth - attachment.depth)).all fun offset =>
      (tree.subtreeAt (frame.headSource.take (attachment.depth + offset + 1))).any fun child =>
        child.value.cat.conditionGrouping.isNone)
  return ⟨target,role,attachment,node.value.cat.conditionGrouping.getD .all,predicates⟩

def SourceNominalPredicateGroup.evaluate (group : SourceNominalPredicateGroup)
    (observe : SourcePredicateFrame → FactStatus) : FactStatus :=
  match group.predicates.map observe with
  | [] => .undetermined
  | first :: rest => group.grouping.evaluate first rest

structure SourceTemporalNominalPremise where
  source : SourceBinding CnLaw.PredicativeNominalContent
  contents : List SourcePredicateFrame
  deriving BEq

structure SourceNormativeFrame where
  governing : SourcePredicateFrame
  positions : List SourceNormativePosition
  qualifyingPredications : List SourceNominalPredication
  temporalPremises : List SourceTemporalNominalPremise := []
  deriving BEq

/-- Read marked predicative qualifications of actual core nominal
arguments through the same local/shared attachment resolver used by
nominal normative positions. Never borrow another member's predicate. -/
private def ClauseTree.qualifyingPredications? (tree : ClauseTree Component)
    (frame : SourcePredicateFrame) (alreadyContent : List GornAddress) :
    Option (List SourceNominalPredication) := do
  let mut qualifications : List SourceNominalPredication := []
  for arg in frame.arguments do
    -- Concrete objects, categories and independently typed meanings all
    -- retain the same actual governed occurrence and attachment geometry.
    for member in arg.nominalStructure do
      for attachment in member.attachments do
        if let some (.predication _) := attachment.facet then
          unless attachment.appositionScope.isSome || alreadyContent.contains attachment.attachment do
            let governed ← attachment.governed
            let group ← tree.nominalPredicateGroup? governed attachment.role attachment.attachment
            -- The legacy flattened view has conjunction semantics only.
            -- A negative/disjunctive group must use the grouped query.
            guard (group.grouping = .all)
            qualifications := qualifications ++ (group.predicates.filter fun predicate =>
              !alreadyContent.contains predicate.source).map fun predicate =>
                ⟨governed, attachment.role, predicate⟩
  return qualifications

private def ClauseTree.normativeQualifications? (tree : ClauseTree Component)
    (frame : SourcePredicateFrame) (positions : List SourceNormativePosition)
    (premises : List SourceTemporalNominalPremise := []) :
    Option (List SourceNominalPredication) := do
  let contents := positions.flatMap (·.contents) ++ premises.flatMap (·.contents)
  let frames := (frame :: contents).eraseDups
  let qualifications ← frames.mapM (fun predicate =>
    tree.qualifyingPredications? predicate (contents.map (·.source)))
  return qualifications.flatten.eraseDups

/-- Both nominal modalities and explicitly interpreted conduct nouns
obtain content from the same actual nominal attachment geometry. -/
private def ClauseTree.nominalContentPredicates? (tree : ClauseTree Component)
    (argument : SourceArgumentBinding) (member : SourceBinding (Option ObjectId)) :
    Option (List SourcePredicateFrame) := do
  let some argumentNode := tree.subtreeAt argument.source | none
  let paths ← ClauseTree.nominalMemberDependentsFrom? argumentNode argument member .acl
  guard (!paths.isEmpty)
  let contents ← paths.mapM (fun path => tree.predicateExtentFrames? path false)
  return contents.flatten

/-- Read temporal content from the same actual nominal geometry as
normative conduct. A marked event-time nominal must be an actual
oblique or adverbial dependent; a relative qualifier alone is not a
temporal premise. -/
def ClauseTree.temporalNominalPremises? (tree : ClauseTree Component)
    (frame : SourcePredicateFrame) : Option (List SourceTemporalNominalPremise) := do
  let mut premises := []
  for argument in frame.arguments do
    for member in argument.bindings do
      if member.meaning == some (.predicativeContent .duringEvent) then
        guard ([UD.DepRel.obl, .advmod].contains argument.role)
        -- Independent temporal adjuncts are conjunctive. Do not flatten a
        -- coordinated member or an explicitly non-conjunctive scope.
        guard (argument.bindings.length == 1)
        guard ((List.range (member.source.depth - frame.source.depth + 1)).all fun offset =>
          (tree.subtreeAt (member.source.take (frame.source.depth + offset))).any fun node =>
            node.value.cat.conditionGrouping.isNone ||
            node.value.cat.conditionGrouping == some .all)
        let actual ← member.projectMeaning? fun meaning => match meaning with
          | .predicativeContent value => some value
          | _ => none
        let contents ← tree.nominalContentPredicates? argument member
        premises := premises ++ [⟨actual, contents⟩]
  return premises

/-- Only an independent typed ascription on the governing head can turn
mentioned nominal modalities into an asserted normative position. Read
all actual nominal members and their actual content, never a sibling's
content or a convenient inner predicate. -/
private def ClauseTree.ascribedPositions? (tree : ClauseTree Component) (frame : SourcePredicateFrame) :
    Option (List SourceNormativePosition) := do
  let head ← frame.headBinding
  guard (head.meaning == some (.ascription .ascribes))
  let directModalities := frame.meaningBindingsAt .aux (fun value => match value with
    | .modality kind => some kind
    | _ => none)
  guard directModalities.isEmpty
  let [holder] := frame.arguments.filter (fun argument => [.nsubj, .csubj].contains argument.role) | none
  guard (!holder.bindings.isEmpty)
  let argument ← frame.argumentAt? .obj
  let .nominal members := argument.value | none
  guard (!members.isEmpty)
  let positions ← members.mapM fun member => do
    let modality ← member.projectMeaning? (fun value => match value with
      | .modality kind => some kind
      | _ => none)
    let contents ← tree.nominalContentPredicates? argument member
    return (⟨modality, contents⟩ : SourceNormativePosition)
  return positions

def ClauseTree.normativeAscriptionFor? (tree : ClauseTree Component) (key : Lean.Name) :
    Option SourceNormativeFrame := do
  let frame ← tree.predicateFrameFor? key
  let positions ← tree.ascribedPositions? frame
  let premises ← tree.temporalNominalPremises? frame
  let qualifiers ← tree.normativeQualifications? frame positions premises
  return ⟨frame, positions, qualifiers, premises⟩

/-- Derive the normative content from one already resolved governing
predicate. Explicitly interpreted eventive nominals can realize the
content of a marked modality, but ordinary relative qualifications do
not. Ambiguous mixtures of direct clauses and nominal conduct are
rejected rather than silently dropping a source. -/
def ClauseTree.normativeFrameFrom? (tree : ClauseTree Component)
    (frame : SourcePredicateFrame) : Option SourceNormativeFrame := do
  let positions : List SourceNormativePosition ← if frame.headBinding.any (fun head => head.meaning == some (.ascription .ascribes)) then
      tree.ascribedPositions? frame
    else do
      let modality ← frame.modalityBinding?
      let clauses := frame.arguments.filter (fun argument => [.xcomp, .ccomp].contains argument.role)
      let nominalContents := frame.arguments.filterMap fun argument => do
        let .nominal members := argument.value | none
        if members.any (fun member => member.meaning == some (.predicativeContent .conduct)) then
          some (argument, members)
        else none
      let contents ← if nominalContents.isEmpty then do
          let contents ← clauses.mapM (fun argument => tree.predicateExtentFrames? argument.source false)
          pure (if contents.isEmpty then [frame] else contents.flatten)
        else do
          guard clauses.isEmpty
          let [(argument, members)] := nominalContents | none
          guard (argument.role == .obj)
          guard (members.all (fun member => member.meaning == some (.predicativeContent .conduct)))
          let contents ← members.mapM (tree.nominalContentPredicates? argument)
          pure contents.flatten
      pure [⟨modality, contents⟩]
  let premises ← tree.temporalNominalPremises? frame
  let qualifiers ← tree.normativeQualifications? frame positions premises
  return ⟨frame, positions, qualifiers, premises⟩

/-- Resolve the actual source occurrence exactly once. -/
def ClauseTree.normativeFrameFor? (tree : ClauseTree Component) (key : Lean.Name) :
    Option SourceNormativeFrame := do
  let frame ← tree.predicateFrameFor? key
  tree.normativeFrameFrom? frame

def ClauseTree.normativeFrame (tree : ClauseTree Component) (key : Lean.Name)
    (valid : (tree.normativeFrameFor? key).isSome = true) : SourceNormativeFrame :=
  (tree.normativeFrameFor? key).get valid

/-- A caller supplies factual qualification and occurrence observations;
actual modality, holder, and content paths come only from the source.
Applicability and actual exercise/fulfillment are reported separately. -/
structure NormativeAscriptionCase where
  scope : FactStatus
  subject : QualifiedNominalEvidence
  observe : SourceBinding CnLaw.NKind → SourcePredicateFrame → FactStatus

def SourceQuery.validatedNormativeFrame
    [ConditionEvidence.{u} Facts Input]
    (query : SourceQuery Component (RulePair.Rule (FactStatus × Input) SourceNormativeFrame FactStatus))
    (scope : FactStatus) (facts : Facts) :
    Except ConditionError (FactStatus × SourceNormativeFrame) := do
  let some frame := query.tree.normativeFrameFor? query.name | throw .invalidScope
  unless frame == query.value.effect do throw .incompatibleEffects
  unless frame.temporalPremises.isEmpty do throw .invalidScope
  let conclusion ← query.tree.queryRule query.model query.field scope facts (agreement := none)
  return (conclusion.status, frame)

/-- A prohibition can safeguard a right or constrain a power. The link needs
its own dated evidence. Its procedural facts are routed by the subjects of
the actual source clauses, not by an author-provided argument list. -/
def RelationClaims.linkedProhibition {Instant : Type} {Component : Type u}
    (expected : NKind)
    (base : SourceQuery Component (RulePair.Rule (FactStatus × FactStatus) SourceNormativeFrame FactStatus))
    (banQuery : SourceQuery Component
      (RulePair.Rule (FactStatus × (BoundCondition → FactStatus)) (NKind × ObjectId) FactStatus))
    (evidence : RelationClaims.EvidenceAt Instant) (holder : ObjectId) :
    Except ConditionError (Except FactStatus (ObjectId × (NKind × ObjectId) ×
      (NKind × ObjectId) × (ObjectId → FactStatus))) := do
  let ban := banQuery.value
  let source := banQuery.tree
  let model := banQuery.model
  let field := banQuery.field
  unless banQuery.hasSelectedProvision && base.hasSelectedProvision &&
      source.matchesReading model.reading && base.tree.matchesReading base.reading do throw .invalidScope
  let some native := base.tree.normativeFrameFor? base.name | throw .invalidScope
  unless native == base.value.effect && native.temporalPremises.isEmpty do throw .incompatibleEffects
  let [position] := native.positions | throw .invalidScope
  let some interest := native.governing.subjectBinding?.bind (·.value) | throw .invalidScope
  let plan ← base.tree.compileBoundConditions (Facts := ObjectId → FactStatus)
  let [key] := plan.inputs | throw .invalidScope
  let some (categorySource, category) := base.tree.conditionObjectAt? key | throw .invalidScope
  -- A singular protected nominal must have the marked holder as its actual
  -- direct possessive/qualifying member. An unrelated subject or adjacent
  -- condition cannot be silently substituted as the protected interest.
  let some argument := native.governing.argumentAt? .nsubj | throw .invalidScope
  let [geometry] := argument.nominalStructure | throw .invalidScope
  let some head := geometry.headBinding | throw .invalidScope
  let [owner] := geometry.attachments.filter (fun edge =>
    edge.appositionScope.isNone && edge.role == .nmod &&
    edge.governed == some head && edge.governedSource == head.source) | throw .invalidScope
  let some (.bound holderBinding) := owner.facet | throw .invalidScope
  unless holderBinding.source == categorySource && holderBinding.value == some category &&
      head.value == some interest && position.contents == [native.governing] do
    throw .invalidScope
  let actorEvidence : ConditionEvidence (ObjectId → Objects.ObjectRef → FactStatus)
      (BoundCondition → FactStatus) := inferInstance
  let _ ← source.prepareConditions actorEvidence (sourceNode field.name)
  let key : ObjectId ← match expected with
    | .right => pure ⟨"relation.safeguards"⟩
    | .power => pure ⟨"relation.restricts"⟩
    | _ => throw ConditionError.incompatibleEffects
  unless position.modality.value == expected && ban.effect.1 == .prohibition do
    throw ConditionError.incompatibleEffects
  let scope := if evidence.hasUniqueMeaning interest && evidence.hasUniqueMeaning ban.effect.2 then
      ((evidence.answer key [(⟨"role.interest"⟩, interest),
        (⟨"role.prohibited-action"⟩, ban.effect.2),
        (⟨"role.holder-category"⟩, category)]).map FactStatus.ofBool).getD .undetermined
    else FactStatus.undetermined
  let identity :=
    ((evidence.classificationAt holder (.category Objects.RelationClaims.identitySystem category)).map
      FactStatus.ofBool).getD .undetermined
  let observed := fun event roles action =>
    ((evidence.answer action ((⟨"role.holder"⟩, holder) :: (⟨"role.event"⟩, event) :: roles)).map
      FactStatus.ofBool).getD .undetermined
  let (status, _) ← base.validatedNormativeFrame scope
    (fun kind : ObjectId => if kind == category then identity else .undetermined)
  return if status != .established then .error status else .ok
    (holder, (position.modality.value, interest), ban.effect, fun event =>
      let read := fun action org => match org with
        | .category system kind => observed event
            [(⟨"role.authoritySystem"⟩, system), (⟨"role.authority"⟩, kind)] action
        | .object id => observed event [(⟨"role.authorityObject"⟩, id)] action
        | .unidentified => .undetermined
      let result := source.queryRule model field
        (scope.and (identity.and (observed event [] ban.effect.2))) read
        (evidence := actorEvidence) (agreement := none)
      (result.toOption.map (·.status)).getD .undetermined)

instance [ConditionEvidence.{u} QualifiedNominalEvidence Input] : SourceQueryEvaluation.{u}
    (RulePair.Rule (FactStatus × Input) SourceNormativeFrame FactStatus)
    NormativeAscriptionCase (Except ConditionError (FactStatus × List (CnLaw.NKind × List FactStatus))) where
  evaluate query facts := do
    let (status, frame) ← query.validatedNormativeFrame facts.scope facts.subject
    return (status, frame.positions.map (fun position =>
      (position.modality.value, position.contents.map (facts.observe position.modality))))

/-- Select actual members either by their native dependency or the
independent thematic role interpreted on the real adpositional head.
The latter distinguishes e.g. a source provider from a circumstance
with the same grammatical adverbial dependency. -/
inductive NormativeMemberSelector where
  | dependency (role : UD.DepRel)
  | thematic (role : ArgumentStructure.ThetaRole)
  deriving BEq

def SourcePredicateFrame.membersFor? (frame : SourcePredicateFrame) (selector : NormativeMemberSelector) :
    Option (List (SourceBinding (Option ObjectId))) := do
  match selector with
  | .dependency role => frame.memberBindingsAt? role
  | .thematic role =>
    let [argument] := frame.arguments.filter (fun argument => argument.adposition.any (fun (_, head) =>
      head.any (fun binding => binding.meaning == some (.participantRole role)))) | none
    let .nominal members := argument.value | none
    return members

/-- A member case observes the actual nominal members in a requested
role of each normative content occurrence, not an author-owned operand
list. The common rule applicability remains distinct from performance. -/
structure NormativeMemberCase (Facts : Type) where
  scope : FactStatus
  facts : Facts
  selector : NormativeMemberSelector
  observe : SourceBinding CnLaw.NKind → SourcePredicateFrame → SourceBinding (Option ObjectId) → FactStatus

structure NormativeMemberReport where
  member : SourceBinding (Option ObjectId)
  status : FactStatus
  deriving BEq

/-- Every member observation uses the same validated selector and does
not synthesize an operand from its value or spelling. -/
def SourcePredicateFrame.observeMembers? (frame : SourcePredicateFrame)
    (selector : NormativeMemberSelector)
    (observe : SourceBinding (Option ObjectId) → Value) : Option (List Value) :=
  (frame.membersFor? selector).map (List.map observe)

def SourcePredicateFrame.memberReports? (frame : SourcePredicateFrame)
    (selector : NormativeMemberSelector)
    (observe : SourceBinding (Option ObjectId) → FactStatus) : Option (List NormativeMemberReport) :=
  frame.observeMembers? selector fun member => ⟨member, observe member⟩

/-- The same report projection is used by a generated rule and by an
actual native normative predicate. Applicability is established separately
from observations of performance. -/
def NormativeMemberCase.reports (facts : NormativeMemberCase Facts) (frame : SourceNormativeFrame) :
    Except ConditionError (List (CnLaw.NKind × List (List NormativeMemberReport))) :=
  frame.positions.mapM fun position => do
    let contents ← position.contents.mapM fun content => do
      let some reports := content.memberReports? facts.selector (facts.observe position.modality content) | throw .invalidScope
      return reports
    return (position.modality.value, contents)

instance [ConditionEvidence.{u} Facts Input] : SourceQueryEvaluation.{u}
    (RulePair.Rule (FactStatus × Input) SourceNormativeFrame FactStatus) (NormativeMemberCase Facts)
    (Except ConditionError (FactStatus × List (CnLaw.NKind × List (List NormativeMemberReport)))) where
  evaluate query facts := do
    let (status, frame) ← query.validatedNormativeFrame facts.scope facts.facts
    return (status, ← facts.reports frame)

/-- Read lexical and supported predicative facets of the actual nominal
frame. Both condition evidence and native holder qualification use this
same projection. Unresolved predicate arguments are not omitted. -/
private def ClauseTree.qualifiedNominalFacets? (tree : ClauseTree Component)
    (frame : SourceNominalFrame) : Option (List ObjectId) := do
  let predicates ← frame.predications.mapM fun edge => do
    guard (edge.governed.source == frame.headBinding.source)
    let group ← tree.nominalPredicateGroup? edge.governed.optionalObject edge.role edge.attachment
    guard (group.grouping = .all)
    let facets ← group.predicates.mapM fun predicate => do
      let action ← predicate.predicate
      guard (predicate.arguments.all (fun arg => [.advmod, .amod, .nmod].contains arg.role))
      let facets ← predicate.arguments.mapM fun argument => do
        guard (!argument.bindings.isEmpty)
        argument.bindings.mapM (·.value)
      return action :: facets.flatten
    return facets.flatten
  return frame.qualifiers ++ predicates.flatten


/-- A condition bound to a concrete nominal retains its exact local head
and actual qualifications. -/
def ClauseTree.qualifiedNominalAt (tree : ClauseTree Component) (key : Lean.Name) :
    Option (ObjectId × List ObjectId) := do
  let (path, object) ← tree.conditionObjectAt? key
  let some head := tree.subtreeAt path | none
  guard (head.value.cat.isNominalConstituent)
  guard (head.value.cat.dependency.isNone)
  let index ← path.toList.getLast?
  let parentPath : GornAddress := ⟨path.toList.dropLast⟩
  let some parent := tree.subtreeAt parentPath | none
  let [localFrame] ← ClauseTree.nominalFrames parent | none
  guard (localFrame.headBinding.source == ⟨[index]⟩ && localFrame.head == object)
  let frame := localFrame.rebase parentPath
  return (object, ← tree.qualifiedNominalFacets? frame)

def QualifiedNominalEvidence.observeQualified (facts : QualifiedNominalEvidence)
    (object : ObjectId) (modifiers : List ObjectId) : FactStatus :=
  if modifiers.isEmpty then facts.unqualified facts.participant object
  else FactStatus.all (modifiers.map (facts.qualified facts.participant object))

/-- Use the common actual condition compiler for the qualified head and
its independently checked object facets, including supported predicative
facets; an unresolved predication cannot masquerade as unqualified. -/
instance [ObservedConditionInput Input] : ConditionEvidence QualifiedNominalEvidence Input where
  reader source _ key := do
    let (object, modifiers) ← source.qualifiedNominalAt key
    return fun facts => facts.observeQualified object modifiers
  input source _ observations := ObservedConditionInput.fromObservations source observations


/-- An independently interpreted instrument introduces actual clausal
means. The interpretation is on the source adposition, not on an
unrelated predicate or a word-spelling convention. -/
structure SourceInstrumentalPathway where
  marker : SourceBinding ArgumentStructure.ThetaRole
  source : GornAddress
  complement : GornAddress
  predicates : List SourcePredicateFrame
  deriving BEq

/-- Project actual instrumental clausal arguments from the governing
frame, using the shared adpositional head/complement and predicate extent
readers. Keep each path and each constituent's own actual participants. -/
def ClauseTree.instrumentalPathways? (tree : ClauseTree Component)
    (governing : SourcePredicateFrame) : Option (List SourceInstrumentalPathway) := do
  let mut pathways : List SourceInstrumentalPathway := []
  for argument in governing.arguments do
    if argument.role != .advcl then continue
    let some (node : ClauseTree Component) := tree.subtreeAt argument.source | none
    if node.value.cat.linguistic != some (.lex .ADP) then continue
    let hasInstrument := node.children.any fun child =>
      (sourceBindingOf ⟨[]⟩ child.value).any fun binding =>
        binding.meaning == some (.participantRole .instrument)
    if !hasInstrument then continue
    let some selected := node.adpositionalProjection? .xcomp | none
    let some head := node.children[selected.headIndex]? | none
    let headPath := argument.source * ⟨[selected.headIndex]⟩
    let marker ← (sourceBindingOf headPath head.value).bind (fun binding =>
      binding.projectMeaning? fun meaning => match meaning with
        | .participantRole .instrument => some ArgumentStructure.ThetaRole.instrument
        | _ => none)
    let complement := argument.source * ⟨[selected.complementIndex]⟩
    let frames ← tree.predicateExtentFrames? complement false
    guard (!frames.isEmpty)
    pathways := pathways ++ [⟨marker,argument.source,complement,frames⟩]
  return pathways

/-- Resolve shared scope from the very same attachment graph, relative
to the selected realization. An enclosing modifier never becomes an
independent condition solely because the syntax permits attachment. -/
def ClauseTree.sharedPredicateScopesAt (tree : ClauseTree Component) (path : GornAddress) :
    List GornAddress := Id.run do
  let some view := tree.layout.tree? (tree.components.map (·.text)) | return []
  return view.sharedAdjunctAttachments.filterMap fun edge =>
    if edge.distribution == .distributive && edge.target == path.toList then
      some ⟨edge.source⟩ else none

def ClauseTree.predicateFramesFor? (tree : ClauseTree Component) (key : Lean.Name) :
    Option (List SourcePredicateFrame) := do
  let some (path, _) := tree.fieldOccurrence? key | none
  tree.predicateFramesAt? path

/-- Resolve the grammatical predicate occurrences of each actual numbered
item. Keep an unresolved item in its own position rather than borrowing a
predicate from the neighboring item or assuming an open grant. -/
def ClauseTree.numberedPredicateItemsAt? (tree : ClauseTree Component) (path : GornAddress) :
    Option (List (GornAddress × String × Option (List SourcePredicateFrame))) := do
  let some items := tree.numberedItemsAt? path | none
  return items.map fun (itemPath, label, _) =>
    (itemPath, label, tree.predicateExtentFrames? itemPath false)

def ClauseTree.predicateFrames (tree : ClauseTree Component) (key : Lean.Name)
    (valid : (tree.predicateFramesFor? key).isSome = true) : List SourcePredicateFrame :=
  (tree.predicateFramesFor? key).get valid

/-- A local root frame is the same source resolver at the empty path. -/
def ClauseTree.localPredicateFrame? (tree : ClauseTree Component) : Option SourcePredicateFrame :=
  tree.predicateFrameAt? ⟨[]⟩

/-- Direct coordination of predications uses the same member observation
as a normative position, while the separately interpreted modality and
rule applicability are not inferred from a grammatical role. -/
structure PredicateMemberCase where
  party : ObjectId
  selector : NormativeMemberSelector
  observe : SourcePredicateFrame → SourceBinding (Option ObjectId) → FactStatus
  /-- None selects the party's actual actions. Some assesses every source
  member under the supplied applicability scope, retaining negated rows. -/
  scope : Option FactStatus := none

private def PredicateMemberCase.assess (facts : PredicateMemberCase)
    (frames : List SourcePredicateFrame) :
    Except ConditionError (List (SourcePredicateFrame × List NormativeMemberReport)) := do
  let mut reports := []
  for frame in frames do
    let some holder := frame.subjectBinding?.bind (·.value) | throw .invalidScope
    if holder == facts.party || facts.scope.isSome then
      let status := Observation.partyScope (facts.scope.getD .established) holder facts.party
      let some members := frame.memberReports? facts.selector
        (fun member => status.and (facts.observe frame member)) | throw .invalidScope
      reports := reports ++ [(frame, members)]
  return reports

def SourceQuery.validatedPredicateFrames (query : SourceQuery Component (List SourcePredicateFrame)) :
    Except ConditionError (List SourcePredicateFrame) := do
  unless query.hasSelectedProvision && query.tree.matchesReading query.reading do throw .invalidScope
  let some frames := query.tree.predicateFramesFor? (sourceNode query.name) | throw .invalidScope
  unless frames == query.value do throw .invalidScope
  return frames

def SourceQuery.validatedPredicateFrame (query : SourceQuery Component SourcePredicateFrame) :
    Except ConditionError SourcePredicateFrame := do
  unless query.hasSelectedProvision && query.tree.matchesReading query.reading do throw .invalidScope
  let some frame := query.tree.predicateFrameFor? (sourceNode query.name) | throw .invalidScope
  unless frame == query.value do throw .invalidScope
  return frame

/-- An unconditioned source projection may not bypass a marked inherited
condition or a condition inside any actual argument. This check is shared
by source contracts with different grammatical participant shapes. -/
def ClauseTree.unconditionedNativeFrame? (tree : ClauseTree Component)
    (frame : SourcePredicateFrame) : Option Unit := do
  -- A supporting conditional clause may lie outside the member's own
  -- constituent. Never bypass it through the unconditioned native contract.
  for depth in List.range (frame.source.depth + 1) do
    let some ancestor := tree.subtreeAt (frame.source.take depth) | none
    guard (ancestor.value.cat.conditionSubject.isNone)
    guard (not (ancestor.value.cat.link.any (fun link => match link with
      | (.conditional, _, _) => true
      | _ => false)))
  let roots := (frame.source :: frame.arguments.map (·.source)).eraseDups
  for root in roots do
    let some part := tree.subtreeAt root | none
    guard (part.positionedSubtrees.all (fun (_, node) => node.value.cat.conditionInput.isNone &&
      node.value.cat.conditionSubject.isNone))
  return ()

/-- This native holder contract is for an actual singular qualified
nominal subject, with no independent source conditions. If a selected
predicate owns or inherits marked conditions, use the generated
rule's condition plan instead of treating their absence from this
contract as established. -/
def ClauseTree.unconditionedNativeHolder? (tree : ClauseTree Component)
    (frame : SourcePredicateFrame) : Option (ObjectId × List ObjectId) := do
  tree.unconditionedNativeFrame? frame
  let subject ← frame.argumentAt? .nsubj
  guard (frame.argumentAt? .csubj |>.isNone)
  let [nominal] := subject.nominalFrames | none
  let [member] := subject.bindings | none
  guard (member == nominal.headBinding.optionalObject)
  return (nominal.head, ← tree.qualifiedNominalFacets? nominal)

instance : SourceQueryEvaluation SourcePredicateFrame (NormativeMemberCase QualifiedNominalEvidence)
    (Except ConditionError (FactStatus × List (CnLaw.NKind × List (List NormativeMemberReport)))) where
  localOccurrence := true
  evaluate query facts := do
    let actual ← query.validatedPredicateFrame
    let some (holder, modifiers) := query.tree.unconditionedNativeHolder? actual | throw .invalidScope
    let some frame := query.tree.normativeFrameFrom? actual | throw .invalidScope
    unless frame.temporalPremises.isEmpty do throw .invalidScope
    return (facts.scope.and (facts.facts.observeQualified holder modifiers), ← facts.reports frame)

instance : SourceQueryEvaluation (List SourcePredicateFrame) PredicateMemberCase
    (Except ConditionError (List (SourcePredicateFrame × List NormativeMemberReport))) where
  localOccurrence := true
  evaluate query facts := do
    facts.assess (← query.validatedPredicateFrames)

instance : SourceQueryEvaluation SourcePredicateFrame PredicateMemberCase
    (Except ConditionError (List (SourcePredicateFrame × List NormativeMemberReport))) where
  localOccurrence := true
  evaluate query facts := do
    facts.assess [← query.validatedPredicateFrame]

/-- A case that asks about actual participants and observed performance,
rather than treating the presence of a subject as proof of an individual
legal duty. Applicability belongs to the selected target; performance
observations remain separate for every actual subject occurrence. -/
structure PredicateParticipationCase where
  selector : NormativeMemberSelector
  applicable : SourcePredicateFrame → SourceBinding (Option ObjectId) → FactStatus
  performed : SourcePredicateFrame → SourceBinding (Option ObjectId) →
    SourceBinding (Option ObjectId) → FactStatus

/-- Observe each actual subject occurrence without turning a grammatical
participant into a separate duty. Both nominal members and their predicative
qualifications use this participant reader. -/
private def participantReports (subjects : List (SourceBinding (Option ObjectId)))
    (observe : SourceBinding (Option ObjectId) → FactStatus) : List NormativeMemberReport :=
  subjects.map fun subject => ⟨subject, observe subject⟩

structure PredicateParticipationReport where
  member : SourceBinding (Option ObjectId)
  applicability : FactStatus
  participants : List NormativeMemberReport
  deriving BEq

private def PredicateParticipationCase.assess (facts : PredicateParticipationCase)
    (frames : List SourcePredicateFrame) :
    Except ConditionError (List (SourcePredicateFrame × List PredicateParticipationReport)) :=
  frames.mapM fun frame => do
    let some subjects := frame.subjectBindings? | throw .invalidScope
    let some members := frame.observeMembers? facts.selector (fun member =>
      ({ member, applicability := facts.applicable frame member,
         participants := participantReports subjects (fun subject => facts.performed frame subject member) } :
         PredicateParticipationReport)) | throw .invalidScope
    return (frame, members)

instance : SourceQueryEvaluation (List SourcePredicateFrame) PredicateParticipationCase
    (Except ConditionError (List (SourcePredicateFrame × List PredicateParticipationReport))) where
  localOccurrence := true
  evaluate query facts := do
    facts.assess (← query.validatedPredicateFrames)

instance : SourceQueryEvaluation SourcePredicateFrame PredicateParticipationCase
    (Except ConditionError (List (SourcePredicateFrame × List PredicateParticipationReport))) where
  localOccurrence := true
  evaluate query facts := do
    facts.assess [← query.validatedPredicateFrame]

/-- A conditional rule's applicability is selected by its actual condition
plan. Participation evidence remains independent of that result; the case
provider cannot substitute its own rule applicability. -/
structure RuleParticipationCase (Facts : Type) where
  scope : FactStatus
  evidence : Facts
  selector : NormativeMemberSelector
  performed : SourcePredicateFrame → SourceBinding (Option ObjectId) →
    SourceBinding (Option ObjectId) → FactStatus

/-- Single-target conditional participation uses the same actual source
predicate and participant assessment as the ordinary frame query. The
whole rule's applicability may not be attributed to several independent
targets; that requires a separately scoped member rule. -/
instance [ConditionEvidence.{u} Facts Input] : SourceQueryEvaluation.{u}
    (RulePair.Rule (FactStatus × Input) Effect FactStatus) (RuleParticipationCase Facts)
    (Except ConditionError (ConditionalConclusion Effect ×
      List (SourcePredicateFrame × List PredicateParticipationReport))) where
  localOccurrence := true
  evaluate query facts := do
    let key := sourceNode query.name
    unless query.hasSelectedProvision && query.tree.matchesReading query.reading do throw .invalidScope
    let some (path, part) := query.tree.fieldOccurrence? key | throw .missingRoot
    let some binding := sourceBindingOfNamed path key part.value | throw .invalidScope
    unless binding.value.isNone && binding.referent.isNone && binding.meaning.isNone do throw .invalidScope
    let answer ← query.tree.queryRule query.model query.field facts.scope facts.evidence (agreement := none)
    let some frame := query.tree.predicateFrameFor? key | throw .invalidScope
    let some [_] := frame.membersFor? facts.selector | throw .invalidScope
    let assessment : PredicateParticipationCase :=
      ⟨facts.selector, fun _ _ => answer.status, facts.performed⟩
    return (answer, ← assessment.assess [frame])

/-- A predicative qualification supplies a separately observable source
occurrence. The caller supplies the factual interpretation of its link to the
governing action, not an author-programmed list of purposes or predicates. -/
structure PredicateQualificationCase where
  applicable : SourcePredicateFrame → SourceNominalPredication → FactStatus
  performed : SourcePredicateFrame → SourceBinding (Option ObjectId) →
    SourceNominalPredication → FactStatus

structure PredicateQualificationReport where
  qualification : SourceNominalPredication
  applicability : FactStatus
  participants : List NormativeMemberReport
  deriving BEq

private def PredicateQualificationCase.assess (facts : PredicateQualificationCase)
    (tree : ClauseTree Component) (frames : List SourcePredicateFrame) :
    Except ConditionError (List (SourcePredicateFrame × List PredicateQualificationReport)) := do
  frames.mapM fun frame => do
    let some subjects := frame.subjectBindings? | throw .invalidScope
    let some qualifications := tree.qualifyingPredications? frame [] | throw .invalidScope
    return (frame, qualifications.map fun qualification =>
      { qualification, applicability := facts.applicable frame qualification,
        participants := participantReports subjects (fun subject => facts.performed frame subject qualification) })

instance : SourceQueryEvaluation SourcePredicateFrame PredicateQualificationCase
    (Except ConditionError (List (SourcePredicateFrame × List PredicateQualificationReport))) where
  localOccurrence := true
  evaluate query facts := do
    facts.assess query.tree [← query.validatedPredicateFrame]

instance : SourceQueryEvaluation (List SourcePredicateFrame) PredicateQualificationCase
    (Except ConditionError (List (SourcePredicateFrame × List PredicateQualificationReport))) where
  localOccurrence := true
  evaluate query facts := do
    facts.assess query.tree (← query.validatedPredicateFrames)


/-- Factual evidence for a governed clausal content. The actual subject,
content and explicitly marked dependent predicates come from the selected
source. `qualify` interprets the participants of that actual content; their
coordination alone does not impose a universal or existential legal test. -/
structure ConditionalClausalCase where
  scope : FactStatus
  governing : SourcePredicateFrame → FactStatus
  qualify : SourcePredicateFrame → FactStatus
  condition : SourcePredicateFrame → List SourcePredicateFrame → FactStatus
  observed : SourcePredicateFrame → FactStatus

structure ConditionalClausalReport where
  content : SourcePredicateFrame
  applicability : FactStatus
  observation : FactStatus
  deriving BEq

/-- Resolve an explicitly marked condition only at a genuine dependent
of this grammatical content. A group marker retains all its actual members;
a lexical condition selects one matching head, never a neighboring clause. -/
private def ClauseTree.clausalConditionFrames? (tree : ClauseTree Component)
    (content : SourcePredicateFrame) (part : ClauseTree Component) (key : Lean.Name) :
    Option (List SourcePredicateFrame) := do
  let some (localPath, _) := part.fieldOccurrence? key | none
  let path := content.source * localPath
  let [argument] := content.arguments.filter (fun arg =>
    arg.source.depth ≤ path.depth && path.take arg.source.depth == arg.source &&
    ![.nsubj, .csubj, .obj, .iobj].contains arg.role) | none
  let frames ← tree.predicateExtentFrames? argument.source false
  if path == argument.source then return frames
  let [frame] := frames.filter (fun frame => frame.source == path || frame.headSource == path) | none
  return [frame]

private def ConditionalClausalCase.assess (facts : ConditionalClausalCase)
    (tree : ClauseTree Component) (governor : SourcePredicateFrame) :
    Except ConditionError (List ConditionalClausalReport) := do
  let clauses := governor.arguments.filter (fun arg => [.ccomp, .xcomp].contains arg.role)
  if clauses.isEmpty then throw .invalidScope
  let general := facts.scope.and (facts.governing governor)
  let reports ← clauses.mapM fun clause => do
    let some contents := tree.predicateExtentFrames? clause.source false | throw .invalidScope
    contents.mapM fun content => do
      let some (part : ClauseTree Component) := tree.subtreeAt content.source | throw .invalidScope
      let plan ← ClauseTree.compileCondition (Facts := Unit) part fun key => do
        let conditions ← tree.clausalConditionFrames? content part key
        return fun _ => facts.condition content conditions
      return ({ content, applicability := (general.and (facts.qualify content)).and (plan.evaluate ()), observation := facts.observed content } : ConditionalClausalReport)
  return reports.flatten

instance : SourceQueryEvaluation SourcePredicateFrame ConditionalClausalCase
    (Except ConditionError (List ConditionalClausalReport)) where
  localOccurrence := true
  evaluate query facts := do
    facts.assess query.tree (← query.validatedPredicateFrame)

/-- Observe the lexical qualifications of the actual member occurrence,
or its bare head when there is no qualification. Relative predicates have
their own independent observation and are not evaluated as lexical facts. -/
def Observation.predicateMemberQualifications (frame : SourcePredicateFrame)
    (member : SourceBinding (Option ObjectId))
    (observe : ObjectId → ObjectId → ObjectId → FactStatus) : FactStatus := Id.run do
  let some action := frame.predicate | return .undetermined
  let some target := member.value | return .undetermined
  let [selected] := (frame.arguments.flatMap (·.nominalStructure)).filter
    (fun nominal => nominal.headBinding == some member) | return .undetermined
  let some nominal := selected.lexicalFrame? | return .undetermined
  let facets := nominal.qualifiers
  if facets.isEmpty then return observe action target target
  return FactStatus.all (facets.map (observe action target))

end CnLaw.Syntax
