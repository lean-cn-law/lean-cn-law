import Lean
import CnLaw.Kernel.Syntax.Tree.Predication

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

private def distributionCode : AdjunctDistribution → String
  | .distributive => "distributive"
  | .collective => "collective"
  | .unresolved => "unresolved"


private inductive ArgumentRole where
  | subject | object | indirectObject | oblique | complement | modality | modifier
  | condition | qualification | exception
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

private inductive FactKind where
  | coordination
  | dependency (role : UD.DepRel)
  | sharedAdjunct (distribution : AdjunctDistribution)
  | predicate
  | argument (role : ArgumentRole)
  | nominalQualifier (role : UD.DepRel)
  | conditionGroup (group : ConditionGrouping)
  | conditionInput
  | scope (useKind : Use)
  | printedAddress (address : LawSource.ArticlePosition)
  | termReuse (term : Name) (site : Site) (origin : Nat) (spelling : String)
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

private def FactKind.code : FactKind → String × Option String
  | .coordination => ("coordination",none)
  | .dependency role => ("dependency",some (dependencyCode role))
  | .sharedAdjunct mode => ("sharedAdjunct",some (distributionCode mode))
  | .predicate => ("predicate",none)
  | .argument role => ("argument",some role.code)
  | .nominalQualifier role => ("nominalQualifier",some (dependencyCode role))
  | .conditionGroup group => ("conditionGroup",some (groupingCode group))
  | .conditionInput => ("conditionInput",none)
  | .scope useKind => ("scope",some (useCode useKind))
  | .printedAddress address => ("declaredAddress",some address.key)
  | .termReuse .. => ("termReuse",none)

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
  for i in [:s.record.tree.index.nodes.size] do
    let some c := Cursor.at? s i | continue
    let row := c.node.row
    let g := row.grammar
    if let some role := g.dependency then out := {node := i,kind := .dependency role} :: out
    if let some group := c.coordination then
      out := {node := i,kind := .coordination,targets := group.members.map (·.id)} :: out
      for modifier in group.modifiers do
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
          -- A discontinuous occurrence must retain its own multiple ranges,
          -- not claim a single contiguous quotation.
          if cite.segments.isEmpty then
            out := {node := i, kind := .termReuse cite.term cite.target.record.site cite.origin.id cite.origin.spelling} :: out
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
        let roles : List (ArgumentRole × List (Cursor s)) :=
          [(.subject,p.subject.toList),(.object,p.object.toList),(.oblique,p.obliques),
           (.modality,p.modal.toList),(.modifier,p.distributed)]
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
  return out.reverse.eraseDups

private def factJson (positions : Array (Option (List Nat))) (f : Fact) : Except Failure Json := do
  let some path := positions[f.node]?.join | throw .invalidTree
  let some targets := f.targets.mapM (fun n => positions[n]?.join) | throw .invalidTree
  let (kind,mode) := f.kind.code
  let extra : List (String × Json) ← match f.kind with
    | .termReuse term site origin spelling => do
      let some registered := site.source.provision.registeredKey? | throw .wrongSource
      pure [("reuse",Json.mkObj [("kind",toJson "termReuse"),("termId",toJson term.toString),
        ("term",toJson spelling),("registeredSource",toJson registered),("originNode",toJson origin),
        ("quotation",toJson site.source.quotation),("identity",toJson site.identity.key),
        ("position",Json.mkObj [("corpusId",toJson site.position.corpusId),
          ("sha256",toJson site.position.sha256),("articleKey",toJson site.position.article.key),
          ("path",toJson site.position.path)])])]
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
