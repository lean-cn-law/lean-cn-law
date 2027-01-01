import Lean
import CnLaw.Kernel.Syntax.Tree.Relation
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Kernel.Syntax.Artifact.Codec

/-! Optional review-only export. Consume one independently verified static
selection. No legal judgment, case evidence or localized text belongs here. -/
namespace CnLawNormVerify.ReviewSyntaxFacts

open Lean CnLaw CnLaw.Syntax CnLaw.Syntax.Static

private def dependencyCode : UD.DepRel → String
  | .acl => "acl"
  | .advcl => "advcl"
  | .advmod => "advmod"
  | .amod => "amod"
  | .appos => "appos"
  | .aux => "aux"
  | .case => "case"
  | .cc => "cc"
  | .ccomp => "ccomp"
  | .clf => "clf"
  | .compound => "compound"
  | .conj => "conj"
  | .cop => "cop"
  | .csubj => "csubj"
  | .dep => "dep"
  | .det => "det"
  | .discourse => "discourse"
  | .dislocated => "dislocated"
  | .expl => "expl"
  | .fixed => "fixed"
  | .flat => "flat"
  | .goeswith => "goeswith"
  | .iobj => "iobj"
  | .list => "list"
  | .mark => "mark"
  | .nmod => "nmod"
  | .nsubj => "nsubj"
  | .nummod => "nummod"
  | .obj => "obj"
  | .obl => "obl"
  | .orphan => "orphan"
  | .parataxis => "parataxis"
  | .punct => "punct"
  | .reparandum => "reparandum"
  | .root => "root"
  | .vocative => "vocative"
  | .xcomp => "xcomp"

private def categoryCode : PhraseStructure.Cat → String
  | .S => "S"
  | .lex .NOUN => "NOUN"
  | .lex .PROPN => "PROPN"
  | .lex .VERB => "VERB"
  | .lex .AUX => "AUX"
  | .lex .ADJ => "ADJ"
  | .lex .DET => "DET"
  | .lex .NUM => "NUM"
  | .lex .ADV => "ADV"
  | .lex .PRON => "PRON"
  | .lex .ADP => "ADP"
  | .lex .CCONJ => "CCONJ"
  | .lex .SCONJ => "SCONJ"
  | .lex .INTJ => "INTJ"
  | .lex .PART => "PART"
  | .lex .X => "X"
  | .lex .SYM => "SYM"
  | .lex .PUNCT => "PUNCT"

private def distributionCode : AdjunctDistribution → String
  | .distributive => "distributive"
  | .collective => "collective"
  | .unresolved => "unresolved"


private inductive ArgumentRole where
  | subject | object | indirectObject | oblique | complement | modality | modifier
  | condition | qualification | exception
  | lexicalManner | relativeSubject | relativeObject | relativeOblique
  | directedActor | directedRecipient | duringScope | duringActor | duringEvent
  deriving DecidableEq

private def ArgumentRole.code : ArgumentRole → String
  | .subject => "subject"
  | .object => "object"
  | .indirectObject => "indirectObject"
  | .complement => "complement"
  | .condition => "predicateCondition"
  | .qualification => "predicateQualification"
  | .exception => "predicateException"
  | .oblique => "oblique"
  | .modality => "modality"
  | .modifier => "modifier"
  | .lexicalManner => "lexicalManner"
  | .relativeSubject => "relativeSubject"
  | .relativeObject => "relativeObject"
  | .relativeOblique => "relativeOblique"
  | .directedActor => "directedActor"
  | .directedRecipient => "directedRecipient"
  | .duringScope => "duringScope"
  | .duringActor => "duringActor"
  | .duringEvent => "duringEvent"

private structure Segment where
  id : Nat
  first : Nat
  stop : Nat
  text : String
  deriving DecidableEq

private def segment {E : Type} {db : Registry E} {key : ProvisionId} {s : Selected db key} (c : Cursor s) : Segment :=
  ⟨c.id,c.node.first,c.node.stop,c.spelling⟩

private inductive FactKind where
  | syntacticCategory (category : PhraseStructure.Cat)
  | coordination
  | dependency (role : UD.DepRel)
  | sharedAdjunct (distribution : AdjunctDistribution)
  | sharedPredicateAdjunct
  | targetMembers
  | targetModifier (predicate : Nat)
  | targetAdjunct (predicate : Nat) (multiple : Bool)
  | predicate
  | argument (role : ArgumentRole)
  | nominalQualifier (role : UD.DepRel)
  | conditionGroup (group : ConditionGrouping)
  | conditionInput
  | scope (useKind : Use)
  | printedAddress (address : LawSource.ArticlePosition)
  | termReuse (term : Name) (site : Site) (origin : Segment) (parts : List Segment)
  | declaredBinding (identity : Option CnLaw.Objects.ObjectId) (reference : Option CnLaw.Objects.ObjectRef)
  | declaredMeaning (value : SourceAtomicMeaning)
  | definitionOrigin (steps : List ModelTraceStep)
  | relativePredicate
  | directedAction
  | sharedArgument
  deriving DecidableEq

private structure Fact where
  node : Nat
  kind : FactKind
  targets : List Nat := []
  deriving DecidableEq

private def groupingCode : ConditionGrouping → String
  | .all => "all"
  | .any => "any"
  | .not operand => "not:" ++ groupingCode operand

private def useCode : Use → String
  | .premise => "premise"
  | .exception => "exception"
  | .independent => "independent"

-- The codec already serializes every constructor and its exact value. This
-- tag selects only a display label; it is not a second semantic decoder.
private def meaningCode : SourceAtomicMeaning → String
  | .operation _ => "operation"
  | .simpleEffect _ => "simpleEffect"
  | .linking _ => "linking"
  | .orientation _ => "orientation"
  | .boolean _ => "boolean"
  | .quantifier _ => "quantifier"
  | .quantity _ => "quantity"
  | .quantityMagnitude _ => "quantityMagnitude"
  | .indefiniteCardinality _ => "indefiniteCardinality"
  | .quantityUnit _ => "quantityUnit"
  | .relationalEffect .. => "relationalEffect"
  | .relationDirection _ => "relationDirection"
  | .modality _ => "modality"
  | .ascription _ => "ascription"
  | .legalBasis _ => "legalBasis"
  | .normativeTrigger _ => "normativeTrigger"
  | .participantRole _ => "participantRole"
  | .enumerationExtent _ => "enumerationExtent"
  | .appositionReading _ => "appositionReading"
  | .predicativeContent _ => "predicativeContent"
  | .referentConstraint _ => "referentConstraint"
  | .numericComparison _ => "numericComparison"
  | .ratioRole _ => "ratioRole"
  | .ratioFraction _ => "ratioFraction"
  | .ratioBoundary _ => "ratioBoundary"
  | .ratioThreshold _ => "ratioThreshold"
  | .denominatorBase _ => "denominatorBase"
  | .viewpoint _ => "viewpoint"
  | .phase _ => "phase"
  | .lexicalModifier _ => "lexicalModifier"
  | .eventTimeRelation _ => "eventTimeRelation"
  | .lawIdentity _ => "lawIdentity"
  | .ordinalIndex _ => "ordinalIndex"

  | .linguisticModalForce _ => "linguisticModalForce"
  | .linguisticModalFlavor _ => "linguisticModalFlavor"

private def FactKind.code : FactKind → String × Option String
  | .syntacticCategory category => ("syntacticCategory",some (categoryCode category))
  | .coordination => ("coordination",none)
  | .dependency role => ("dependency",some (dependencyCode role))
  | .sharedAdjunct mode => ("sharedAdjunct",some (distributionCode mode))
  | .sharedPredicateAdjunct => ("sharedAdjunct",some "distributive")
  | .targetMembers => ("targetMembers",none)
  | .targetModifier _ => ("targetModifier",none)
  | .targetAdjunct _ true => ("sharedAdjunct",some "distributive")
  | .targetAdjunct _ false => ("scopedAdjunct",some "singleTarget")
  | .predicate => ("predicate",none)
  | .argument role => ("argument",some role.code)
  | .nominalQualifier role => ("nominalQualifier",some (dependencyCode role))
  | .conditionGroup group => ("conditionGroup",some (groupingCode group))
  | .conditionInput => ("conditionInput",none)
  | .scope useKind => ("scope",some (useCode useKind))
  | .printedAddress address => ("declaredAddress",some address.key)
  | .termReuse .. => ("termReuse",none)
  | .declaredBinding .. => ("declaredBinding",none)
  | .declaredMeaning value => ("declaredMeaning",some (meaningCode value))
  | .definitionOrigin _ => ("definitionOrigin",none)
  | .relativePredicate => ("relativePredicate",none)
  | .directedAction => ("directedAction",none)
  | .sharedArgument => ("sharedArgument",some "object")

variable {E : Type} {db : Registry E} {key : ProvisionId}

/-- Derive source paths once, including distinct same-span ancestor nodes.
No quotation search and no new grammar rules. -/
private def paths (s : Selected db key) : Except Failure (Array (Option (List Nat))) := do
  let nodes := s.record.tree.index.nodes
  unless nodes.size > 0 do throw .invalidTree
  let mut result : Array (Option (List Nat)) := (Array.replicate nodes.size none).setIfInBounds (nodes.size-1) (some [])
  for index in [:nodes.size] do
    let id := nodes.size-index-1
    let some node := nodes[id]? | throw .invalidTree
    let some path := result[id]?.join | throw .invalidTree
    for (child, offset) in node.children.zipIdx do
      unless child < id && (result[child]?.join).isNone do throw .invalidTree
      result := result.setIfInBounds child (some (path ++ [offset]))
  return result

private def sourceJson (s : Selected db key) : Json :=
  let site := s.record.site
  let src := site.source
  Json.mkObj [
    ("registration",toJson "registered"),("law",toJson s.ref.instrument),
    ("edition",toJson s.ref.key),("articleKey",toJson src.provision.article.key),
    ("paragraph",toJson src.provision.paragraph),("quotation",toJson src.quotation),
    ("identity",toJson site.identity.key),("position",Json.mkObj [
      ("corpusId",toJson site.position.corpusId),("sha256",toJson site.position.sha256),
      ("articleKey",toJson site.position.article.key),("path",toJson site.position.path)])]

private def view (s : Selected db key) : Except Failure (Json × Json) := do
  let mut rendered : Array Json := #[]
  let mut shapes : Array Json := #[]
  for (node,id) in s.record.tree.index.nodes.toList.zipIdx do
    let g := node.row.grammar
    let fields := [("nodeId",toJson id),("first",toJson node.first),("stop",toJson node.stop)] ++
      (if g.facets.isEmpty then [] else [("scopeFacets",Json.arr
        (g.facets.map fun f => Json.mkObj [("label",toJson f.label),("description",toJson f.description)]).toArray)]) ++
      (if g.details.scope.isEmpty then [] else [("scope",toJson g.details.scope)])
    let extras := if g.readings.isEmpty && g.details.syntaxCandidates.isEmpty then [] else
      [("review",Json.arr ((g.readings.map fun x => toJson x.reason) ++
        (g.details.syntaxCandidates.map fun x => toJson x.reason)).toArray)]
    match node.row.shape with
    | .token text =>
      shapes := shapes.push (.arr #[.str "token",.str text])
      rendered := rendered.push (Json.mkObj ([("text",toJson text)] ++ fields ++ extras))
    | .branch _ =>
      let some children := node.children.mapM (fun c => rendered[c]?) | throw .invalidTree
      let some childShapes := node.children.mapM (fun c => shapes[c]?) | throw .invalidTree
      shapes := shapes.push (.arr #[.str "phrase",.arr childShapes.toArray])
      rendered := rendered.push (Json.mkObj ([("children",Json.arr children.toArray)] ++ fields ++ extras))
  let some tree := rendered.back? | throw .invalidTree
  let some shape := shapes.back? | throw .invalidTree
  return (tree,shape)

/-- Every relation comes from the same generic selected-source readers.
Missing/conflicting predicate or nominal geometry supplies no inferred fact. -/
private def facts [DecidableEq E] (s : Selected db key) : List Fact := Id.run do
  let mut out : List Fact := []
  let mut verbalGroups : List (Nat × List (Cursor s)) := []
  let mut distributedPredicates : List (Nat × Nat) := []
  let mut boundModifiers : List (Nat × Nat × Nat) := []
  for i in [:s.record.tree.index.nodes.size] do
    let some c := Cursor.at? s i | continue
    let row := c.node.row
    let g := row.grammar
    out := {node := i,kind := .syntacticCategory g.category} :: out
    if let some role := g.dependency then out := {node := i,kind := .dependency role} :: out
    if let some group := c.coordination then
      out := {node := i,kind := .coordination,targets := group.members.map (·.id)} :: out
      if g.category == .lex .VERB then verbalGroups := (i,group.members) :: verbalGroups
    -- A shared modifier may belong to a wrapper around the actual
    -- coordination. Reuse the same checked projection as nominal/argument
    -- selection; emit it only from its own attachment host, never once
    -- for every outer projection that happens to reach the same group.
    if let some group := c.universalGroup.orElse (fun _ => c.projectedGroup) then
      for modifier in group.modifiers do
        unless modifier.parent?.any (·.id == i) do continue
        let mode := modifier.node.row.grammar.distribution
        let targets := if mode == .distributive then group.members.map (·.id) else [i]
        out := {node := modifier.id,kind := .sharedAdjunct mode,targets} :: out
    if let some group := row.group then
      out := {node := i,kind := .conditionGroup group} :: out
    if row.input.isSome then out := {node := i,kind := .conditionInput} :: out
    if row.use != .premise then out := {node := i,kind := .scope row.use} :: out
    if let some address := g.address then out := {node := i,kind := .printedAddress address} :: out
    for link in g.references do
      if let .exported written := link then
        if let .ok cite := c.resolve written then
          out := {node := i, kind := .termReuse cite.term cite.target.record.site (segment cite.origin) (cite.segments.map segment)} :: out
    -- Only an actual local value or alias is a declaration at this occurrence.
    -- Do not project a child's payload onto every ancestor, or borrow a citing
    -- target's payload as a new local declaration.
    if row.value.isSome || g.references.any (fun link => match link with | .alias .. => true | _ => false) then
      if let .ok values := c.semanticPayloadsWithOrigin then
        for resolved in values do
          let value := resolved.value
          unless resolved.steps.isEmpty do
            out := {node := i,kind := .definitionOrigin resolved.steps} :: out
          if value.identity.isSome || value.referent.isSome then
            out := {node := i,kind := .declaredBinding value.identity value.referent} :: out
          if let some meaning := value.meaning then
            out := {node := i,kind := .declaredMeaning meaning} :: out
    -- The existing embedded-frame reader owns the scope of an ACL; in
    -- particular a subjectless relative never borrows the matrix actor.
    if g.dependency == some .acl then
      if let .ok frames := c.relativePredications then
        for frame in frames do
          out := {node := frame.predicate.id,kind := .relativePredicate,targets := [c.id]} :: out
          let roles : List (ArgumentRole × List (Cursor s)) := [(.relativeSubject,frame.subject.toList),(.relativeObject,frame.object.toList),(.relativeOblique,frame.obliques)]
          for (role,targets) in roles do
            unless targets.isEmpty do
              out := {node := frame.predicate.id,kind := .argument role,targets := targets.map (·.id)} :: out
    -- A numbered power has its own already checked authority reader. Do not
    -- route its subordinate predicates into an ordinary matrix argument.
    if let some address := g.address then
      if let some list := c.parent? then
        if let .ok power := list.powerItem address then
          for index in [power.item.node.start:power.item.id] do
            let some leaf := Cursor.at? s index | continue
            if !leaf.node.children.isEmpty then continue
            let some name := leaf.node.row.names.head? | continue
            if let .ok action := power.action name then
              out := {node := action.action.id,kind := .predicate} :: out
              let roles : List (ArgumentRole × List (Cursor s)) :=
                [(.subject,power.subject.toList),(.modality,[power.modality]),
                 (.condition,action.conditions),(.qualification,action.qualifications),
                 (.exception,action.prohibitions)]
              for (role,targets) in roles do
                unless targets.isEmpty do
                  out := {node := action.action.id, kind := .argument role, targets := targets.map (·.id)} :: out
              for a in action.arguments do
                let role := match a.node.row.grammar.dependency with
                  | some .obj => ArgumentRole.object
                  | some .iobj => .indirectObject
                  | some .obl => .oblique
                  | some .ccomp | some .xcomp => .complement
                  | _ => .modifier
                out := {node := action.action.id,kind := .argument role,targets := [a.id]} :: out
    if c.predicativeLeaf then
      if let .ok p := c.predicateContentFor none then
        out := {node := i,kind := .predicate} :: out
        for modifier in p.distributed do
          if modifier.node.row.grammar.distribution == .distributive then
            distributedPredicates := (modifier.id,i) :: distributedPredicates
        let roles : List (ArgumentRole × List (Cursor s)) :=
          [(.subject,p.subject.toList),(.object,p.object.toList),(.oblique,p.obliques),
           (.modality,p.modal.toList),(.modifier,p.distributed)]
        for (role,targets) in roles do
          unless targets.isEmpty do
            out := {node := i,kind := .argument role,targets := targets.map (·.id)} :: out
        -- Actual member-bound modifiers may be shared by different objects
        -- of one predicate. Preserve the selected member and governing
        -- predicate, never infer expansion from the object spelling.
        if let some object := p.object then
          if let .ok targets := p.targets then
            if targets.all (fun t => object.node.start ≤ t.member.id && t.member.id ≤ object.id) then
              out := {node := i,kind := .targetMembers,targets := targets.map (·.member.id)} :: out
              for target in targets do
                let modifiers := (target.modifiers.filter fun m =>
                  m.node.row.grammar.distribution == .distributive).map (·.id) |>.eraseDups
                unless modifiers.isEmpty do
                  out := {node := target.member.id,kind := .targetModifier i,targets := modifiers} :: out
                  for modifier in modifiers do
                    boundModifiers := (modifier,i,target.member.id) :: boundModifiers
        -- A recipient/time declaration is displayed only after the same
        -- directed-action reader validates the complete actual roles.
        if !p.obliques.isEmpty then
          if let .ok a := p.directedAction then
            out := {node := i,kind := .directedAction} :: out
            if let some actor := p.subject then
              out := {node := i,kind := .argument .directedActor,targets := [actor.id]} :: out
            out := {node := i,kind := .argument .directedRecipient,targets := [a.addressee.id]} :: out
            if let some period := a.during then
              out := {node := i,kind := .argument .duringScope,targets := [period.source.id]} :: out
              out := {node := i,kind := .argument .duringActor,targets := [period.actorSource.id]} :: out
              out := {node := i,kind := .argument .duringEvent,targets := [period.eventSource.id]} :: out
      else if let .ok p := c.openComplement then
        -- Controlled purpose/instrument predicates have their own exact
        -- source scope. The existing open-complement reader rejects an
        -- absent or mismatched controller; do not borrow matrix roles.
        out := {node := i,kind := .predicate} :: out
        for modifier in p.distributed do
          if modifier.node.row.grammar.distribution == .distributive then
            distributedPredicates := (modifier.id,i) :: distributedPredicates
        let roles : List (ArgumentRole × List (Cursor s)) :=
          [(.subject,p.subject.toList),(.object,[p.object]),(.oblique,p.obliques),
           (.modifier,p.distributed)]
        for (role,targets) in roles do
          unless targets.isEmpty do
            out := {node := i,kind := .argument role,targets := targets.map (·.id)} :: out
    -- Nominal qualifiers are only projected through the actual common nominal
    -- spine, never merely from the surface role of a sibling.
    if [.lex .NOUN,.lex .PROPN,.lex .PRON,.lex .NUM].contains g.category &&
        !c.node.children.isEmpty &&
        (g.adjunction || g.dependency.isSome ||
          !(c.parent?.any fun p => [.lex .NOUN,.lex .PROPN,.lex .PRON,.lex .NUM].contains
            p.node.row.grammar.category)) then
      if let .ok (head,attached) := c.nominalStructure then
        for modifier in attached do
          if let some relation := modifier.node.row.grammar.dependency then
            out := {node := modifier.id,kind := .nominalQualifier relation,targets := [head.id]} :: out
  -- A checked predicate projection may share a modifier across actual
  -- predicate leaves even when its host does not itself have direct nominal
  -- or verbal coordination layout (a common object, modal, or clause boundary
  -- may be present). Invert only the already validated p.distributed edges.
  -- This does not expand a single predicate to guessed members of its object.
  for marker in (distributedPredicates.map Prod.fst).eraseDups do
    if out.any (fun f => f.node == marker && decide (f.kind = .sharedAdjunct .distributive)) then continue
    let predicates := ((distributedPredicates.filter (·.1 == marker)).map Prod.snd).reverse.eraseDups
    if predicates.length > 1 then
      out := {node := marker,kind := .sharedPredicateAdjunct,targets := predicates} :: out
  -- An already established direct group or predicate distribution has
  -- priority. Only one governing predicate may support a target scope.
  -- A lone effective member is a scoped attachment, not a plural group.
  for marker in (boundModifiers.map Prod.fst).eraseDups do
    if out.any (fun f => f.node == marker &&
        (decide (f.kind = .sharedAdjunct .distributive) || decide (f.kind = .sharedPredicateAdjunct))) then continue
    let links := boundModifiers.filter (·.1 == marker)
    let [predicate] := (links.map (·.2.1)).eraseDups | continue
    let targets := (links.map (·.2.2)).reverse.eraseDups
    unless targets.isEmpty do
      out := {node := marker,kind := .targetAdjunct predicate (decide (targets.length > 1)),targets} :: out
  -- Group only predicates already proved to have the exact same object
  -- occurrence. The distinct actual coordination members own the predicate
  -- scope; equal words or equal semantic object keys cannot supply this edge.
  -- Read the existing lexical manner projection once per actual validated
  -- ordinary, numbered or relative predicate, without a second parser.
  let predicates := ((out.filter fun f => decide (f.kind = .predicate) || decide (f.kind = .relativePredicate)).map (·.node)).eraseDups
  for id in predicates do
    if let some c := Cursor.at? s id then
      if let .ok manners := c.lexicalMannerEdges true then
        unless manners.isEmpty do
          out := {node := id,kind := .argument .lexicalManner,targets := manners.map (·.attachment)} :: out
  let objectFacts := out.filter fun f => decide (f.kind = .argument .object)
  for (group,members) in verbalGroups do
    let relevant := objectFacts.filter fun f => members.any (fun m => m.node.start ≤ f.node && f.node ≤ m.id)
    let targets := (relevant.flatMap (·.targets)).eraseDups
    for target in targets do
      let predicates := ((relevant.filter (·.targets.contains target)).map (·.node)).eraseDups
      let owners := members.filter fun m => predicates.any (fun id => m.node.start ≤ id && id ≤ m.id)
      if owners.length > 1 then
        out := {node := group,kind := .sharedArgument,targets := target :: predicates.reverse} :: out
  return out.reverse.eraseDups

private def segmentJson (s : Segment) : Json :=
  Json.mkObj [("nodeId",toJson s.id),("first",toJson s.first),("stop",toJson s.stop),("text",toJson s.text)]

private def referenceJson : CnLaw.Objects.ObjectRef → Json
  | .object id => Json.mkObj [("kind",toJson "object"),("key",toJson id.key)]
  | .category system kind => Json.mkObj [("kind",toJson "category"),("system",toJson system.key),("key",toJson kind.key)]
  | .unidentified => Json.mkObj [("kind",toJson "unidentified")]

private def modelTraceCode : ModelTraceKind → String
  | .atom => "atom"
  | .unchangedAlias => "unchangedAlias"
  | .identityAlias => "identityAlias"
  | .specificAlias => "specificAlias"
  | .categoryAlias _ => "categoryAlias"
  | .categoryDeclaration => "categoryDeclaration"
  | .categorySystem => "categorySystem"
  | .citation => "citation"

private def originEvidenceJson (e : Evidence) : Except Failure Json := do
  let site := e.site
  let some key := site.source.provision.registeredKey? | throw .wrongSource
  return Json.mkObj [("sourceKey",toJson key),("identity",toJson site.identity.key),("quotation",toJson site.source.quotation),("name",toJson e.name.toString),("nodeId",toJson e.id),("first",toJson e.first),("stop",toJson e.stop),("position",Json.mkObj [("corpusId",toJson site.position.corpusId),("sha256",toJson site.position.sha256),("articleKey",toJson site.position.article.key),("path",toJson site.position.path)])]

private def modelTraceJson (step : ModelTraceStep) : Except Failure Json := do
  let evidence ← match step.evidence with
    | none => pure Json.null
    | some actual => originEvidenceJson actual
  let system := match step.kind with | .categoryAlias system => some system.toString | _ => none
  return Json.mkObj [("owner",toJson step.owner.key),("name",toJson step.name.toString),("kind",toJson (modelTraceCode step.kind)),("target",toJson (step.target.map Name.toString)),("targetOwner",toJson (step.targetOwner.map (·.key))),("system",toJson system),("selectedEvidence",evidence)]

private def factJson (positions : Array (Option (List Nat))) (f : Fact) : Except Failure Json := do
  let some path := positions[f.node]?.join | throw .invalidTree
  let some targets := f.targets.mapM (fun n => positions[n]?.join) | throw .invalidTree
  let (kind,mode) := f.kind.code
  let extra : List (String × Json) ← match f.kind with
    | .sharedPredicateAdjunct => pure [("basis",toJson "predicateProjection")]
    | .targetAdjunct predicate _ | .targetModifier predicate => do
      let some predicatePath := positions[predicate]?.join | throw .invalidTree
      pure [("basis",toJson "targetProjection"),("predicateId",toJson predicate),
        ("predicatePath",toJson predicatePath)]
    | .termReuse term site origin parts => do
      let some registered := site.source.provision.registeredKey? | throw .wrongSource
      let spelling := if parts.isEmpty then origin.text else String.join (parts.map (·.text))
      pure [("reuse",Json.mkObj [("kind",toJson "termReuse"),("termId",toJson term.toString),
        ("term",toJson spelling),("registeredSource",toJson registered),("originNode",toJson origin.id),
        ("originSpan",segmentJson origin),("segments",toJson (parts.map segmentJson)),
        ("quotation",toJson site.source.quotation),("identity",toJson site.identity.key),
        ("position",Json.mkObj [("corpusId",toJson site.position.corpusId),
          ("sha256",toJson site.position.sha256),("articleKey",toJson site.position.article.key),
          ("path",toJson site.position.path)])])]
    | .declaredBinding identity reference => pure [("binding",Json.mkObj [("identity",toJson (identity.map (·.key))),("reference",(reference.map referenceJson).getD .null)])]
    | .declaredMeaning value => pure [("meaning",toJson value)]
    | .definitionOrigin steps => do
      let rows ← steps.mapM modelTraceJson
      pure [("definitionTrace",toJson rows)]
    | _ => pure []
  return Json.mkObj ([("kind",toJson kind),("mode",toJson mode),("nodeId",toJson f.node),
    ("path",toJson path),("targetIds",toJson f.targets),("targets",toJson targets)] ++ extra)

/-- The producer and renderer share the very same selected source/shape and
source pin, including exact node IDs. This is a review display, not evidence
of a norm or an independently authenticated extraction. -/
def reviewRow [DecidableEq E] (s : Selected db key) : Except Failure Json := do
  let source := sourceJson s
  let some sourceKey := s.record.site.source.provision.registeredKey? | throw .wrongSource
  let paths ← paths s
  let (tree,shape) ← view s
  let rows ← (facts s).mapM (factJson paths)
  let bundle := Json.mkObj [("schema",toJson (2 : Nat)),("sourceKey",toJson sourceKey),
    ("source",source),("quotation",toJson s.record.site.source.quotation),("shape",shape),
    ("facts",toJson rows)]
  return Json.mkObj [("source",source),("tree",tree),("grammarReview",bundle)]

/-- Single reference selection. A time-driven caller obtains choice from
the shared WindowIndex; no history replay or alternate default is allowed. -/
def reviewAt [DecidableEq E] (db : Registry E) (key : ProvisionId) (choice : Edition.WindowLookup E) :
    Except Failure Json := do
  reviewRow (← select db key choice)

def emitAt [DecidableEq E] (db : Registry E) (key : ProvisionId) (choice : Edition.WindowLookup E) : IO Unit := do
  match reviewAt db key choice with
  | .ok row => IO.println row.compress
  | .error issue => throw (IO.userError s!"review source unavailable: {reprStr issue}")

end CnLawNormVerify.ReviewSyntaxFacts
