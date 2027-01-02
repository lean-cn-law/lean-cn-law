import CnLawNormVerify.StaticPositions
import CnLaw.Kernel.Syntax.Compiler.StaticRoster
import CnLawNormVerify.MeaningReferences
import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Tree.Adposition
import CnLaw.Kernel.Syntax.Tree.Coordination
import CnLaw.Kernel.Syntax.Tree.Locations
import CnLawNormVerify.CheckedSentence
import CnLaw.Kernel.Metadata.Declarations
import Lean.Meta.Eval
import Lean.Meta.Reduce
import Lean.Meta.PPGoal

/-! 仅供生成器使用：从已编译的模型环境取得标记声明，不分析 Lean 源文件。 -/
open Lean CnLaw CnLaw.LawSource CnLaw.LegalModel

private def identityFields : LawIdentity → List (String × Json)
  | .registered id => [("registration", toJson "registered"), ("law", toJson id), ("title", toJson "")]
  | .pending key title => [("registration", toJson "pending"), ("law", toJson key), ("title", toJson title)]

/-- Keep old numeric JSON for ordinary/inserted identifiers. Dotted identifiers
use the full printed string, so a legacy numeric reader cannot treat them
as ordinary or inserted articles. -/
def articleJson (id : ArticleId) : Json :=
  match id.numberedParts? with
  | some (base, _) => toJson base
  | none => toJson id.key

def articleSuffixJson (id : ArticleId) : Json :=
  toJson (id.numberedParts?.map Prod.snd |>.getD 0)


-- Keep the four existing projections together so the interpreter compiles
-- one expression per direct model. No model value leaves the projection.
private structure ReadingMetadata where
  provision : Provision
  quotation : String
  supporting : List SourceText
  completeness : Option Bool

private def readingMetadata {α : Type} (m : LegalModel α) : ReadingMetadata :=
  ⟨m.provision, m.quotation, m.supporting, m.readingCompleteness⟩

/-- Resolve an independent test reader to its actual compiled production
selection. Unsupported expressions and ambiguous history inputs fail closed. -/
unsafe def discoverCheckedReader (decl : Name) : MetaM Json := do
  let env ← getEnv
  let info ← getConstInfo decl
  if info.type.isAppOf ``CnLawNormVerify.CheckedSentence.Binding then
    let some value := info.value? | throwError "Missing binding: {decl}"
    let body := value.consumeMData
    unless body.isAppOf ``CnLawNormVerify.CheckedSentence.Binding.mk do
      throwError "Expected a direct reviewed article binding: {decl}"
    let some article := body.getAppArgs[1]?.bind Expr.constName? |
      throwError "Expected a named production article: {decl}"
    unless CnLaw.Syntax.Static.Lower.staticArticleTag.hasTag env article do
      throwError "Expected a registered static article: {article}"
    let some idx := env.getModuleIdxFor? article | throwError "Missing owner: {article}"
    let expr ← Meta.mkAppM ``CnLawNormVerify.CheckedSentence.Binding.describeWithCoverage #[mkConst decl]
    let some (owner,key,source,contract,address,occurrence,introduction,spans) ← Meta.evalExpr
        (Option (Name × String × SourceText × String × Option String × Option Nat × Bool × List (Nat × Nat)))
        (← Meta.inferType expr) expr | throwError "Unverified static reader: {decl}"
    let p := source.provision
    return Json.mkObj (identityFields p.law ++ [
      ("kind", toJson "checked_reader"), ("declaration", toJson decl.toString),
      ("module", toJson env.header.moduleNames[idx.toNat]!.toString),
      ("article", articleJson p.article), ("suffix", articleSuffixJson p.article),
      ("paragraph", toJson p.paragraph), ("quotation", toJson source.quotation),
      ("reader", toJson owner.toString), ("edition", toJson p.edition),
      ("staticKey", toJson key), ("staticArticle", toJson article.toString),
      ("contract", toJson contract)] ++ (address.toList.map fun a => ("staticAddress",toJson a)) ++
      (occurrence.toList.map fun n => ("staticOccurrence",toJson n)) ++
      (if introduction then [("staticIntroduction",toJson true)] else []) ++
      (if spans.isEmpty then [] else [("certifiedSpans", .arr (spans.toArray.map fun (a,b) =>
        .arr #[toJson a,toJson b]))]))
  let model := decl
  let some (.defnInfo defn) := env.find? model | throwError "Missing definition: {model}"
  unless defn.type.isAppOf ``LegalModel do throwError "Expected LegalModel: {model}"
  let body := defn.value.consumeMData
  let selection := if body.isAppOf ``Option.get then body.getAppArgs[1]!.consumeMData else body
  let some fn := selection.getAppFn.constName? | throwError "Unsupported selection: {model}"
  let history := fn == ``Versioned.ruleAt || fn == ``Versioned.ruleAt?
  let (origin, reader) ← if history then do
      let [key] := selection.getAppArgs.toList.filterMap fun arg => do
        let id ← arg.constName?
        let c ← env.find? id
        guard (c.type.isAppOf ``Versioned)
        return id
        | throwError "Expected one versioned input: {model}"
      pure (key, key)
    else do
      throwError "Unsupported checked reader: {model}"
  let some idx := env.getModuleIdxFor? origin | throwError "Missing owner: {origin}"
  let metadataExpr ← Meta.mkAppM ``readingMetadata #[mkConst model]
  let reading ← Meta.evalExpr ReadingMetadata (mkConst ``ReadingMetadata) metadataExpr
  let p := reading.provision
  let mut fields := identityFields p.law ++
    [("kind", toJson "checked_reader"), ("declaration", toJson decl.toString),
     ("module", toJson env.header.moduleNames[idx.toNat]!.toString),
     ("article", articleJson p.article), ("suffix", articleSuffixJson p.article),
     ("paragraph", toJson p.paragraph), ("quotation", toJson reading.quotation),
     ("reader", toJson reader.toString), ("edition", toJson p.edition)]
  if fn == ``Versioned.ruleAt? then
    let some (.defnInfo versioned) := env.find? reader | throwError "Missing history: {reader}"
    let [root] := versioned.value.getUsedConstants.toList.filter fun n =>
      n.getString! == "model" && env.getModuleIdxFor? n == some idx &&
      env.contains (n.getPrefix.str "syntax")
      | throwError "Missing or ambiguous selected tree: {reader}"
    fields := ("selected", toJson root.getPrefix.toString) :: fields
  return Json.mkObj fields

-- Keep the size of generated expressions bounded for large modules.
-- A single interpreter compilation can evaluate several projections in
-- their original declaration order, even when the model types differ.
private unsafe def evalRows (α : Type) (type : Expr) (rows : Array Expr) : MetaM (Array α) := do
  let mut values := #[]
  for start in [0:rows.size:32] do
    let chunk := rows.extract start (min (start + 32) rows.size)
    let compiled ← Meta.mkListLit type chunk.toList
    let result ← Meta.evalExpr (List α) (mkApp (mkConst ``List [0]) type) compiled
    unless result.length == chunk.size do
      throwError "NormVerify discovery returned an incomplete batch"
    values := values ++ result.toArray
  return values

/-- AI: Keep positions from the proof of exact concatenation. A literal
writtenToken carries only a String. It cannot certify a semantic binding. -/
private unsafe def reviewPieces (decl : Name) (components : Expr) : MetaM (Array (String × Bool)) := do
  let mut pieces := #[]
  let mut xs := components
  repeat
    let node ← Meta.whnf xs
    if node.isAppOf ``List.nil then break
    unless node.isAppOf ``List.cons do
      throwError "Cannot read ordered components for {decl}"
    let head := node.getAppArgs[1]!
    let spelling ← Meta.whnf (.proj ``SourceComponent 0 head)
    let text ← match spelling with
      | .lit (.strVal s) => pure s
      | _ => Meta.evalExpr String (mkConst ``String) spelling
    let v ← Meta.whnf (.proj ``SourceComponent 3 head)
    let bound ← do
      if v.isAppOf ``ReviewTypeBinding.term || v.isAppOf ``ReviewTypeBinding.reducedTerm ||
          v.isAppOf ``ReviewTypeBinding.termWithExamples then
        let ty ← Meta.whnf v.getAppArgs[0]!
        pure (!ty.isConstOf ``String && !ty.isConstOf ``Unit)
      else if v.isAppOf ``ReviewTypeBinding.polymorphicTerm ||
          v.isAppOf ``ReviewTypeBinding.alternativePolymorphicTerm ||
          v.isAppOf ``ReviewTypeBinding.polymorphicTermWithExamples then
        let name ← Meta.evalExpr Name (mkConst ``Name) v.getAppArgs[0]!
        pure ((← getEnv).contains name)
      else
        pure (v.isAppOf ``ReviewTypeBinding.termAtType ||
          v.isAppOf ``ReviewTypeBinding.reducedTermAtType ||
          v.isAppOf ``ReviewTypeBinding.termInContext || v.isAppOf ``ReviewTypeBinding.referent ||
          v.isAppOf ``ReviewTypeBinding.clauseEnd)
    pieces := pieces.push (text, bound)
    xs := node.getAppArgs[2]!
  return pieces

open CnLaw.Syntax.Static

/-- A closed-class grammatical marker can carry actual source mapping
without inventing an independent legal term. Credit only its explicit
native dependency on an appropriate immediate constituent, not a bare
token, an arbitrary annotation, or its spelling. This is coverage of
the written structure, not independent verification of a legal effect. -/
private def nominalMarkerHost (cat : Label) : Bool :=
  [.lex .NOUN, .lex .PROPN, .lex .PRON, .lex .NUM].contains cat.category

private def clauseMarkerHost (cat : Label) : Bool :=
  [.S, .lex .VERB, .lex .ADJ].contains cat.category

/-- Read immediate attachment directly from the certified selected source
index. There is no reconstruction of a second, legacy review tree. -/
private def structuralMarkers (tree : Prepared Label Bindings) :
    Except Failure (Std.TreeSet Nat) := do
  let mut covered : Std.TreeSet Nat := {}
  for parent in tree.index.nodes do
    let p := parent.row.grammar
    let children ← parent.children.mapM fun id =>
      match tree.index.nodes[id]? with
      | some child => pure child
      | none => throw .invalidTree
    let labels := children.map (·.row.grammar)
    let nominalChild := labels.any fun child => nominalMarkerHost child &&
      child.dependency != some .case && child.dependency != some .mark
    let clauseChild := labels.any fun child => clauseMarkerHost child &&
      child.dependency != some .case && child.dependency != some .mark
    let projection := if [some .nmod, some .obl, some .advmod].contains p.dependency then
        CnLaw.Syntax.AdpositionalProjection.fromCategories?
          (fun c => some c.category) Label.dependency p labels .obl
      else none
    let pos := fun (label : Label) => match label.category with
      | .S => UD.UPOS.VERB
      | .lex pos => pos
    let projectedParent := pos p
    let coordinatedParent := if [UD.UPOS.PROPN, .PRON].contains projectedParent then
        UD.UPOS.NOUN else projectedParent
    let terminal := fun (child : Occurrence Label Bindings) => match child.row.shape with
      | .token _ => some child.row.grammar.category
      | .branch _ => none
    let layout := if [UD.UPOS.NOUN, .VERB, .ADJ, .ADV, .ADP, .NUM].contains coordinatedParent then
        CnLaw.Syntax.CoordinationLayout.fromChildren? terminal
          (fun child => child.row.grammar.adjunction && (terminal child).isNone)
          (·.row.grammar.dependency) (·.row.grammar.distribution)
          (children.map fun child => (child, CnLaw.Syntax.coordinationCompatible
            coordinatedParent (pos child.row.grammar)))
      else none
    let separators := match layout with
      | none => []
      | some group =>
        let indexed : Array (Occurrence Label Bindings) := children.toArray
        (group.members.zip group.members.tail).filterMap fun (left, right) =>
          -- Adjacent intervals are disjoint; inspect each actual separator once.
          let connectors : List (Occurrence Label Bindings × Nat) :=
            ((indexed.extract (left + 1) right).toList.zipIdx).filter fun entry =>
              terminal entry.1 == some (PhraseStructure.Cat.lex UD.UPOS.CCONJ)
          match connectors with
          | [(part, j)] =>
            if [none, some UD.DepRel.cc].contains part.row.grammar.dependency then some (left + 1 + j) else none
          | _ => none
    for ((id, child), index) in (parent.children.zip children).zipIdx do
      let .token _ := child.row.shape | continue
      let cat := child.row.grammar
      let adpositionalMarker := projection.any fun actual =>
        index == actual.headIndex ||
          (cat.dependency == some .case && [.lex .PART, .lex .ADP].contains cat.category)
      let independentlyMarked := match cat.dependency with
        | some .case =>
          [.lex .PART, .lex .ADP].contains cat.category &&
          nominalMarkerHost p && nominalChild &&
          [some .nmod, some .obl, some .obj, some .iobj, some .nsubj, some .appos].contains p.dependency
        | some .mark =>
          [.lex .PART, .lex .SCONJ].contains cat.category &&
          clauseMarkerHost p && clauseChild &&
          ([some .acl, some .advcl, some .ccomp, some .xcomp, some .csubj].contains p.dependency ||
            (p.category == .lex .ADJ && p.dependency == some .amod))
        | _ => false
      if adpositionalMarker || independentlyMarked || separators.contains index then
        covered := covered.insert id
  return covered

/-- Inventory only: exact token order comes from the same prepared tree;
a structural marker never substitutes for independent legal evidence. -/
private def sourcePieces (tree : Prepared Label Bindings) :
    Except Failure (Array (String × Bool)) := do
  let markers ← structuralMarkers tree
  let mut pieces := #[]
  for id in [:tree.index.nodes.size] do
    let some occurrence := tree.index.nodes[id]? | throw .invalidTree
    let row := occurrence.row
    let .token text := row.shape | continue
    -- Declared references are not automatically mapped by their spelling or
    -- annotation. Resolving aliases and exported terms needs the genuine
    -- selected registry with independent corpus pins. This inventory only
    -- has the authored tree, so those references remain unchecked here.
    let bound := row.value.any fun values => values.any fun value =>
      value.identity.isSome || value.referent.isSome || value.meaning.isSome
    pieces := pieces.push (text, bound || markers.contains id)
  return pieces

private def testMarker (tag : UD.UPOS) (role : Option UD.DepRel) : Program Label Bindings :=
  [{shape := .token "same", grammar := {category := .lex tag, dependency := role}}]

private def testHost (tag : PhraseStructure.Cat) (role : UD.DepRel)
    (children : List (Program Label Bindings)) : Program Label Bindings :=
  children.flatten ++ [{shape := .branch children.length, grammar := {category := tag, dependency := some role}}]

-- Use the production inventory on certified native source in every fixture.
private def structuralMarkerPieces (rows : Program Label Bindings) : List (String × Bool) :=
  ((certify rows).bind fun tree => (sourcePieces tree).toOption).map Array.toList |>.getD []

-- Execute the same checked-index function as discovery. These anonymous checks
-- are regression fixtures, not exported legal or mathematical theorems.
-- The same spelling and token category cannot create mapping on their own.
#guard structuralMarkerPieces (testHost (.lex .NOUN) .nmod
    [testMarker .NOUN none, testMarker .PART (some .case)]) == [("same", false), ("same", true)]
#guard structuralMarkerPieces (testHost (.lex .NOUN) .nmod
    [testMarker .NOUN none, testMarker .PART none]) == [("same", false), ("same", false)]
#guard structuralMarkerPieces (testHost (.lex .NOUN) .nmod
    [testMarker .VERB none, testMarker .PART (some .case)]) == [("same", false), ("same", false)]
#guard structuralMarkerPieces (testHost (.lex .VERB) .obj
    [testMarker .NOUN none, testMarker .PART (some .case)]) == [("same", false), ("same", false)]
#guard structuralMarkerPieces (testHost .S .advcl
    [testMarker .SCONJ (some .mark), testMarker .VERB none]) == [("same", true), ("same", false)]
#guard structuralMarkerPieces (testHost (.lex .ADJ) .amod
    [testMarker .ADJ none, testMarker .PART (some .mark)]) == [("same", false), ("same", true)]
#guard structuralMarkerPieces (testMarker .PART (some .case)) == [("same", false)]
#guard structuralMarkerPieces (testHost (.lex .NOUN) .obj
    [testMarker .NOUN none, testMarker .CCONJ none, testMarker .NOUN (some .conj)]) ==
    [("same", false), ("same", true), ("same", false)]
#guard structuralMarkerPieces (testHost (.lex .NOUN) .obj
    [testMarker .NOUN none, testMarker .CCONJ none, testMarker .NOUN (some .obj)]) ==
    [("same", false), ("same", false), ("same", false)]
#guard structuralMarkerPieces (testHost (.lex .NOUN) .obj
    [testMarker .NOUN none, testMarker .CCONJ none, testMarker .CCONJ none,
     testMarker .NOUN (some .conj)]) ==
    [("same", false), ("same", false), ("same", false), ("same", false)]
#guard structuralMarkerPieces (testHost (.lex .NOUN) .obj
    [testMarker .NOUN none, testMarker .CCONJ (some .obj), testMarker .NOUN (some .conj)]) ==
    [("same", false), ("same", false), ("same", false)]
#guard structuralMarkerPieces (testMarker .CCONJ none) == [("same", false)]

-- The actual adposition and its explicit case marker share a validated
-- nominal complement. The nominal itself needs its own semantic evidence.
#guard structuralMarkerPieces (testHost (.lex .ADP) .nmod
    [testMarker .ADP none, testMarker .NOUN (some .obl), testMarker .PART (some .case)]) ==
    [("same", true), ("same", false), ("same", true)]
-- No valid projection: competing heads, wrong complement, extra argument,
-- wrong host role, or a bare preposition all remain uncovered.
#guard structuralMarkerPieces (testHost (.lex .ADP) .nmod
    [testMarker .ADP none, testMarker .ADP none, testMarker .NOUN (some .obl),
      testMarker .PART (some .case)]) == [("same", false), ("same", false), ("same", false),
      ("same", false)]
#guard structuralMarkerPieces (testHost (.lex .ADP) .nmod
    [testMarker .ADP none, testMarker .NOUN (some .obj), testMarker .PART (some .case)]) ==
    [("same", false), ("same", false), ("same", false)]
#guard structuralMarkerPieces (testHost (.lex .ADP) .nmod
    [testMarker .ADP none, testMarker .NOUN (some .obl), testMarker .NOUN (some .nsubj),
      testMarker .PART (some .case)]) == [("same", false), ("same", false), ("same", false),
      ("same", false)]
#guard structuralMarkerPieces (testHost (.lex .ADP) .obj
    [testMarker .ADP none, testMarker .NOUN (some .obl), testMarker .PART (some .case)]) ==
    [("same", false), ("same", false), ("same", false)]
#guard structuralMarkerPieces (testHost (.lex .ADP) .nmod
    [testMarker .ADP none, testMarker .NOUN (some .obl), testMarker .PART none]) ==
    [("same", true), ("same", false), ("same", false)]
#guard structuralMarkerPieces (testMarker .ADP none) == [("same", false)]
#guard structuralMarkerPieces (testHost (.lex .VERB) .acl
    [testMarker .VERB none, testMarker .PART (some .mark)]) ==
    [("same", false), ("same", true)]
#guard structuralMarkerPieces (testHost (.lex .VERB) .acl
    [testMarker .VERB none, testMarker .PART none]) ==
    [("same", false), ("same", false)]

private def piecesJson (pieces : Array (String × Bool)) : Json :=
  .arr (pieces.map fun (text, bound) => .arr #[toJson text, toJson bound])

open CnLawNormVerify.StaticPositions

/-- Reuse the one cut's token inventory. Postorder prefix counts give each
addressed occurrence its exact slice without rerunning semantic traversal. -/
private structure ChildInventory where
  address : ArticlePosition
  quote : String
  pieces : Array (String × Bool)

private structure SentenceInventory where
  pieces : Array (String × Bool)
  children : Array ChildInventory

private def sentenceInventory (tree : Prepared Label Bindings) :
    Except Failure SentenceInventory := do
  let pieces ← sourcePieces tree
  let mut counts := #[0]
  let mut n := 0
  for node in tree.index.nodes do
    if let .token _ := node.row.shape then n := n + 1
    counts := counts.push n
  unless n == pieces.size do throw .invalidTree
  let mut children := #[]
  let characters := tree.index.text.toList.toArray
  for i in [:tree.index.nodes.size] do
    let some node := tree.index.nodes[i]? | throw .invalidTree
    let some address := node.row.grammar.address | continue
    let some start := counts[node.start]? | throw .invalidTree
    let some stop := counts[i+1]? | throw .invalidTree
    let selected := pieces.extract start stop
    let quote := String.join (selected.toList.map Prod.fst)
    let exact := String.ofList (characters.extract node.first node.stop).toList
    unless quote == exact do throw .wrongSource
    children := children.push ⟨address,quote,selected⟩
  return ⟨pieces,children⟩

private def positionsFor {E : Type} (article : CnLaw.Syntax.Static.Article E
    CnLaw.Syntax.Static.Label CnLaw.Syntax.Static.Bindings) (family : CnLaw.Edition.Family E) :=
  collect (fun _ _ _ => sentenceInventory) article family

private unsafe def realizedMappings (index : FamilyTable) (i : ModuleIdx)
    (recordRetained : String → Name → SourceText → MetaM Unit) : MetaM Unit := do
  let env ← getEnv
  for decl in CnLaw.Syntax.Static.Lower.StaticRoster.moduleArticles env i do
    unless CnLaw.Syntax.Static.Lower.StaticRoster.canonicalArticle env decl do
      throwError "Noncanonical static article {decl}"
    let info ← getConstInfo decl
    let some edition := info.type.getAppArgs[0]? | throwError "Missing article domain: {decl}"
    let #[family] := index.getD edition #[] | throwError "Missing or ambiguous edition family for {decl}"
    let expr ← Meta.mkAppM ``positionsFor #[mkConst decl,mkConst family]
    let result ← Meta.evalExpr (Except CnLaw.Syntax.Static.Failure (Array (Position SentenceInventory)))
      (← Meta.inferType expr) expr
    let .ok rows := result | throwError "Invalid source inventory for {decl}"
    for row in rows do
      let src := row.source
      let p := src.provision
      let modName := env.header.moduleNames[i]!.toString
      recordRetained modName row.owner src
      let parent := ArticlePosition.parse? p.paragraph
      let children := row.pieces.children.filterMap fun child => do
        let path ← parent >>= (structuralChildPath · child.address)
        return Json.mkObj [("address",toJson child.address.key),("paragraph",toJson path),
          ("quotation",toJson child.quote),("pieces",piecesJson child.pieces)]
      IO.println (Json.mkObj (identityFields p.law ++ [
        ("kind", toJson "realized_positions"), ("sentence", toJson row.owner.toString),
        ("staticKey", toJson row.key), ("declaration", toJson decl.toString),
        ("module", toJson modName), ("edition", toJson p.edition), ("article", articleJson p.article),
        ("suffix", articleSuffixJson p.article), ("paragraph", toJson p.paragraph),
        ("quotation", toJson src.quotation), ("staticChildren", .arr children),
        ("mappedText", Json.arr #[Json.mkObj [
          ("kind", toJson "ordered"), ("terms", Json.arr #[]), ("pieces", piecesJson row.pieces.pieces)]])])).compress

private unsafe def discoverNormVerifyCore (targetModules? : Option (List String))
    (recordRetained : String → Name → SourceText → MetaM Unit := fun _ _ _ => pure ())
    (includeReviewCandidates : Bool := false) : MetaM Unit := do
  let env ← getEnv
  let families ← indexedFamilies env
  for i in [:env.header.moduleNames.size] do
    if let some targets := targetModules? then
      unless targets.contains env.header.moduleNames[i]!.toString do
        continue
    realizedMappings families i recordRetained
    for decl in editionFamilyTag.ext.getModuleEntries env i do
      let names ← Meta.evalExpr (List CnLaw.Edition.NamedReference)
        (mkApp (mkConst ``List [0]) (mkConst ``CnLaw.Edition.NamedReference))
        (← Meta.mkAppM ``CnLaw.Edition.Family.namedReferences #[mkConst decl])
      let rows := names.map (fun n => Json.mkObj [("law", toJson n.reference.instrument),
        ("edition", toJson n.reference.key), ("title", toJson n.title)])
      IO.println (Json.mkObj [("module", toJson env.header.moduleNames[i]!.toString),
        ("declaration", toJson decl.toString), ("kind", toJson "edition_family"),
        ("names", toJson rows)]).compress
    let mut directModels : Array Name := #[]
    let mut mappings : Array (Name × Name) := #[]
    let mut projections : Array (Name × Name) := #[]
    let mut organizationActors : Array (Name × Name) := #[]
    let mut mappedText : Array (Name × Json) := #[]
    for decl in modelTag.ext.getModuleEntries env i do
      let info ← getConstInfo decl
      let ty ← Meta.whnf info.type
      if ty.isAppOf ``LegalModel then
        directModels := directModels.push decl
        continue
      if ty.isAppOf ``LegalModel.Versioned then
        let lineage ← Meta.evalExpr (List ReviewedProvisionChange)
          (mkApp (mkConst ``List [0]) (mkConst ``ReviewedProvisionChange))
          (← Meta.mkAppM ``LegalModel.Versioned.lineage #[mkConst decl])
        let endpoint := fun (p : PositionedSource) =>
          Json.mkObj (identityFields p.source.provision.law ++ [
            ("edition", toJson p.source.provision.edition),
            ("corpus", toJson p.position.corpusId), ("sha256", toJson p.position.sha256),
            ("article", articleJson p.position.article), ("suffix", articleSuffixJson p.position.article),
            ("path", toJson p.position.path), ("quotation", toJson p.source.quotation)])
        let changes := lineage.map fun change => Json.mkObj [
          ("event", toJson change.event.id), ("before", toJson (change.before.map endpoint)),
          ("after", toJson (change.after.map endpoint))]
        IO.println (Json.mkObj [("module", toJson env.header.moduleNames[i]!.toString),
          ("declaration", toJson decl.toString), ("kind", toJson "versioned_lineage"),
          ("changes", toJson changes)]).compress
      if ty.isAppOf ``OrderedSourceMapping && ty.getAppArgs[2]!.isConstOf ``ReviewTypeBinding &&
          info.value?.any (fun e => e.getUsedConstants.any (fun name => (versionedComponentsTag.getParam? env name).isSome)) then
        if let some target := ty.getAppArgs[1]!.constName? then
          mappedText := mappedText.push (target, Json.mkObj [("mapping",toJson decl.toString),
            ("kind",toJson "ordered"), ("terms", Json.arr #[]), ("pieces", piecesJson (← reviewPieces decl (.proj ``OrderedSourceMapping 0 (mkConst decl))))])
      if ty.isAppOf ``LegalModel.EnumerationMapping then
        if let some target := ty.getAppArgs.back?.bind Expr.constName? then
          mappings := mappings.push (target, decl)
          let terms ← Meta.evalExpr (List String) (mkApp (mkConst ``List [0]) (mkConst ``String))
            (← Meta.mkAppM ``LegalModel.EnumerationMapping.terms #[mkConst decl])
          mappedText := mappedText.push (target, Json.mkObj [("mapping",toJson decl.toString),
            ("kind",toJson "enumeration"),("terms",toJson terms)])
        continue

      if ty.isAppOf ``CnLaw.Organization.IdentityNames ||
          ty.isAppOf ``CnLaw.Organization.OrganizationReferences ||
          ty.isAppOf ``CnLaw.Organization.IdentityDistinction then
        let kind := if ty.isAppOf ``CnLaw.Organization.IdentityNames then "organization_mapping"
          else if ty.isAppOf ``CnLaw.Organization.OrganizationReferences then "organization_reference"
          else "organization_distinction"
        let target := ty.getAppArgs.back?.bind Expr.constName?
        if ty.isAppOf ``CnLaw.Organization.IdentityNames then
          if let some name := target then
            let terms ← Meta.evalExpr (List String) (mkApp (mkConst ``List [0]) (mkConst ``String))
              (← Meta.mkAppM ``CnLaw.Organization.IdentityNames.textTerms #[mkConst decl])
            mappedText := mappedText.push (name, Json.mkObj [("mapping",toJson decl.toString),
              ("kind",toJson "organization"),("terms",toJson terms)])
        IO.println (Json.mkObj [("module",toJson env.header.moduleNames[i]!.toString),
          ("declaration",toJson decl.toString),("kind",toJson kind),
          ("target",toJson (target.map Name.toString))]).compress
        continue

      let kind := match info with | .inductInfo _ => "model_type" | _ => "model"
      let row := Json.mkObj [("module", toJson env.header.moduleNames[i]!.toString),
        ("declaration", toJson decl.toString), ("kind", toJson kind)]
      IO.println row.compress
    for decl in organizationTag.ext.getModuleEntries env i do
      let ty ← Meta.whnf (← getConstInfo decl).type
      if ty.isAppOf ``CnLaw.Organization.IdentityNames then
        if let some target := ty.getAppArgs.back?.bind Expr.constName? then
          let actor ← Meta.evalExpr Bool (mkConst ``Bool)
            (← Meta.mkAppM ``CnLaw.Organization.IdentityNames.sourceSubject #[mkConst decl])
          if actor then organizationActors := organizationActors.push (target, decl)
    for decl in projectionTag.ext.getModuleEntries env i do
      let ty ← Meta.whnf (← getConstInfo decl).type
      if ty.isConstOf ``LegalModel.HistoricalQuotationProjection then
        let sources ← Meta.evalExpr (List SourceText)
          (mkApp (mkConst ``List [0]) (mkConst ``SourceText))
          (← Meta.mkAppM ``LegalModel.HistoricalQuotationProjection.sources #[mkConst decl])
        let anchors := sources.map fun source =>
          let p := source.provision
          Json.mkObj (identityFields p.law ++ [("edition",toJson p.edition),
            ("article",articleJson p.article),("suffix",articleSuffixJson p.article),
            ("paragraph",toJson p.paragraph),("quotation",toJson source.quotation)])
        IO.println (Json.mkObj [("module",toJson env.header.moduleNames[i]!.toString),
          ("declaration",toJson decl.toString),("kind",toJson "historical_projection"),
          ("sources",toJson anchors)]).compress
        continue
      if ty.isAppOf ``LegalModel.EnumerationProjection then
        if let some target := ty.getAppArgs.back?.bind Expr.constName? then
          projections := projections.push (target, decl)
    let names := sourceTag.ext.getModuleEntries env i
    let sources ← evalRows SourceText (mkConst ``SourceText) (names.map fun decl => mkConst decl)
    for decl in names, source in sources do
      let p := source.provision
      let row := Json.mkObj (identityFields p.law ++ [("module", toJson env.header.moduleNames[i]!.toString),
        ("declaration", toJson decl.toString), ("kind", toJson "source"),
        ("edition", toJson p.edition), ("article", articleJson p.article),
        ("suffix", articleSuffixJson p.article), ("paragraph", toJson p.paragraph), ("quotation", toJson source.quotation)])
      IO.println row.compress
    let readings ← evalRows ReadingMetadata (mkConst ``ReadingMetadata)
      (← directModels.mapM fun decl => Meta.mkAppM ``readingMetadata #[mkConst decl])
    for decl in directModels, reading in readings do
      let info ← getConstInfo decl
      let direct := true
      -- A direct list-valued model has the same comparison shape as a former scope binding.
      -- Classify by inferred type, not its declaration name or legal domain.
      let ty ← Meta.whnf info.type
      let meaning ← Meta.whnf ty.getAppArgs[0]!
      -- AI: Competing interpretations are reviewed by the candidate exporter, not
      -- counted as separate enacted Norm bindings merely because they share an anchor.
      -- Explicit typed comparison owners still pass through the unchanged inventory checks.
      if !includeReviewCandidates && meaning.isAppOf ``CnLaw.Interpretation.Candidate &&
          !(projections.any fun entry => entry.1 == decl) &&
          !(organizationActors.any fun entry => entry.1 == decl) then
        continue
      let listModel := meaning.isAppOf ``List
      -- Normalize type aliases even under List and qualify names so duplicate
      -- detection cannot be bypassed by a new spelling of the same type.
      let normalized ← Meta.reduceAll meaning
      let meaningType := (← withOptions (fun o => o.setBool `pp.fullNames true) (Meta.ppExpr normalized)).pretty
      let ⟨p, q, supporting, completeness⟩ := reading
      let readingState := match completeness with
        | none => "missing"
        | some false => "incomplete"
        | some true => "declared"
      let supportingJson := supporting.map fun source =>
        let p := source.provision
        Json.mkObj (identityFields p.law ++ [("module", toJson env.header.moduleNames[i]!.toString),
          ("edition", toJson p.edition), ("article", articleJson p.article), ("suffix", articleSuffixJson p.article),
          ("paragraph", toJson p.paragraph), ("quotation", toJson source.quotation)])
      -- Only the actual normative model body/type supplies legal coverage.
      -- An auxiliary review descriptor may contain arbitrary test inputs.
      let inventory ← modelMeaningReferenceInventory info
      let used := inventory.references
      let mut unresolvedProvenance := inventory.unresolved
      let mut modelRefs : Array Name := #[]
      let mut typeRefs : Array Name := #[]
      for ref in used do
        match env.find? ref with
        | some (.inductInfo _) =>
          if modelTag.hasTag env ref && !typeRefs.contains ref then
            typeRefs := typeRefs.push ref
        | some (.ctorInfo c) =>
          if modelTag.hasTag env c.induct && !typeRefs.contains c.induct then
            typeRefs := typeRefs.push c.induct
        | some (.defnInfo d) =>
          if modelTag.hasTag env ref && !modelRefs.contains ref then
            modelRefs := modelRefs.push ref
            for t in d.type.getUsedConstants do
              if modelTag.hasTag env t &&
                  (match env.find? t with | some (.inductInfo _) => true | _ => false) &&
                  !typeRefs.contains t then
                typeRefs := typeRefs.push t
        | _ => pure ()
      -- Marked record/inductive fields are part of the representation too.
      -- Follow only marked types, never treat a shared type as a duplicate judgment.
      let mut typeIndex := 0
      while typeIndex < typeRefs.size do
        let name := typeRefs[typeIndex]!
        if let some (.inductInfo induct) := env.find? name then
          for ctor in induct.ctors do
            if let some (.ctorInfo c) := env.find? ctor then
              for t in c.type.getUsedConstants do
                if modelTag.hasTag env t &&
                    (match env.find? t with | some (.inductInfo _) => true | _ => false) &&
                    !typeRefs.contains t then
                  typeRefs := typeRefs.push t
        typeIndex := typeIndex + 1
      -- A direct model may define its judgment inline, without a separately named function.
      if direct && modelRefs.isEmpty then
        modelRefs := #[decl]
        IO.println (Json.mkObj [("module", toJson env.header.moduleNames[i]!.toString),
          ("declaration", toJson decl.toString), ("kind", toJson "model")]).compress
      let mut coveredRefs := modelRefs
      let mut ci := 0
      while ci < coveredRefs.size do
        let ref := coveredRefs[ci]!
        ci := ci + 1
        if let some d := env.find? ref then
          -- A direct owner may be its own fallback; do not inspect it twice.
          let found ← if ref == decl then pure inventory else modelMeaningReferenceInventory d
          for issue in found.unresolved do
            unless unresolvedProvenance.contains issue do
              unresolvedProvenance := unresolvedProvenance.push issue
          for r in found.references do
            if modelTag.hasTag env r && !coveredRefs.contains r then
              if let some j := env.getModuleIdxFor? r then
                if env.header.moduleNames[j]! == env.header.moduleNames[i]! then
                  coveredRefs := coveredRefs.push r
      -- This is only the existing same-module discovery traversal of
      -- covered model references, never a legal proof or a claim about every
      -- transitive imported declaration.
      let provenance := Json.mkObj [
        ("inspectionScope", toJson ("sameModuleCoveredRefs" : String)),
        ("status", toJson (if unresolvedProvenance.isEmpty then "inspected" else "unresolved")),
        ("unresolved", .arr (unresolvedProvenance.map fun issue => Json.mkObj [
          ("declaration", toJson issue.declaration.toString), ("reason", toJson issue.reason.code)]))]
      let row := Json.mkObj (identityFields p.law ++ [("judgmentProvenance", provenance), ("coveredModels", toJson (coveredRefs.map Name.toString)), ("directModel", toJson direct), ("mappedText", toJson ((mappedText.filter (fun m => m.1 == decl)).map Prod.snd)), ("validityEvent", toJson (validityEventTag.hasTag env decl)), ("meaningType", toJson meaningType), ("reading", toJson readingState), ("normDeferralRequest", toJson (normVerificationDeferralTag.getParam? env decl)), ("models", toJson (modelRefs.map Name.toString)), ("enumerationMappings", toJson ((mappings.filter (fun m => m.1 == decl)).map (fun m => m.2.toString))), ("enumerationProjections", toJson ((projections.filter (fun m => m.1 == decl)).map (fun m => m.2.toString))), ("organizationActorProjections", toJson ((organizationActors.filter (fun m => m.1 == decl)).map (fun m => m.2.toString))), ("modelTypes", toJson (typeRefs.map Name.toString)), ("supporting", toJson supportingJson), ("module", toJson env.header.moduleNames[i]!.toString),
        ("declaration", toJson decl.toString), ("kind", toJson (if listModel then "scope" else "value")),
        ("edition", toJson p.edition), ("article", articleJson p.article),
        ("suffix", articleSuffixJson p.article), ("paragraph", toJson p.paragraph), ("quotation", toJson q)])
      IO.println row.compress

unsafe def discoverNormVerify : MetaM Unit :=
  discoverNormVerifyCore none

/-- Review evidence includes the actual declared candidate bindings without
counting them as enacted Norms in the ordinary verification inventory. -/
unsafe def discoverReviewBindings : MetaM Unit :=
  discoverNormVerifyCore none (includeReviewCandidates := true)


/-- 按指定模块名白名单输出已编译标记声明，同时保留完整导入环境以解析跨文件模型与类型引用。 -/
unsafe def discoverNormVerifyFor (targetModules : List String)
    (recordRetained : String → Name → SourceText → MetaM Unit := fun _ _ _ => pure ()) : MetaM Unit :=
  discoverNormVerifyCore (some targetModules) recordRetained
