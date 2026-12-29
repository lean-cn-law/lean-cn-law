import CnLawNormVerify.CheckedAspect
import CnLawNormVerify.MeaningReferences
import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Tree.Adposition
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
    let expr ← Meta.mkAppM ``CnLawNormVerify.CheckedSentence.Binding.describe #[mkConst decl]
    let some (owner,key,source) ← Meta.evalExpr (Option (Name × String × SourceText))
        (← Meta.inferType expr) expr | throwError "Unverified static reader: {decl}"
    let p := source.provision
    return Json.mkObj (identityFields p.law ++ [
      ("kind", toJson "checked_reader"), ("declaration", toJson decl.toString),
      ("module", toJson env.header.moduleNames[idx.toNat]!.toString),
      ("article", articleJson p.article), ("suffix", articleSuffixJson p.article),
      ("paragraph", toJson p.paragraph), ("quotation", toJson source.quotation),
      ("reader", toJson owner.toString), ("edition", toJson p.edition),
      ("staticKey", toJson key), ("staticArticle", toJson article.toString)])
  let aspect := info.type.isAppOf ``CnLawNormVerify.CheckedAspect.Aspect
  let some model := (if aspect then info.type.getAppArgs[1]?.bind Expr.constName? else some decl)
    | throwError "Expected a named reviewed model: {decl}"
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
  if aspect then
    let expr ← Meta.mkAppM ``CnLawNormVerify.CheckedAspect.describe #[toExpr decl.toString, mkConst decl]
    let description ← Meta.evalExpr Json (mkConst ``Json) expr
    let .ok terms := description.getObjVal? "terms" | throwError "Missing terms for {decl}"
    fields := ("terms", terms) :: fields
    unless history do fields := ("retained", toJson model.toString) :: fields
  else if fn == ``Versioned.ruleAt? then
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

/-- A closed-class grammatical marker can carry actual source mapping
without inventing an independent legal term. Credit only its explicit
native dependency on an appropriate immediate constituent, not a bare
token, an arbitrary annotation, or its spelling. This is coverage of
the written structure, not independent verification of a legal effect. -/
private def nominalMarkerHost (cat : CnLaw.Syntax.ReviewCategory) : Bool :=
  [some (.lex .NOUN), some (.lex .PROPN), some (.lex .PRON), some (.lex .NUM)].contains cat.linguistic

private def clauseMarkerHost (cat : CnLaw.Syntax.ReviewCategory) : Bool :=
  [some .S, some (.lex .VERB), some (.lex .ADJ)].contains cat.linguistic

private def structuralMarkerPieces (tree : CnLaw.Syntax.Tree) : List (String × Bool) :=
  let walk := tree.fold fun label children =>
    let visit := fun (parent : Option (CnLaw.Syntax.ReviewCategory × Bool × Bool × Bool)) =>
      match label with
      | .terminal cat text =>
        let bound := parent.any fun (p, nominalChild, clauseChild, adpositionalMarker) =>
          adpositionalMarker ||
          match cat.dependency with
          | some .case =>
            [some (.lex .PART), some (.lex .ADP)].contains cat.linguistic &&
            nominalMarkerHost p && nominalChild &&
            [some .nmod, some .obl, some .obj, some .iobj, some .nsubj, some .appos].contains p.dependency
          | some .mark =>
            [some (.lex .PART), some (.lex .SCONJ)].contains cat.linguistic &&
            clauseMarkerHost p && clauseChild &&
            ([some .acl, some .advcl, some .ccomp, some .xcomp, some .csubj].contains p.dependency ||
              (p.linguistic == some (.lex .ADJ) && p.dependency == some .amod))
          | _ => false
        [(text, bound)]
      | other =>
        let p := other.cat
        let nominalChild := children.any fun child => nominalMarkerHost child.1 &&
          child.1.dependency != some .case && child.1.dependency != some .mark
        let clauseChild := children.any fun child => clauseMarkerHost child.1 &&
          child.1.dependency != some .case && child.1.dependency != some .mark
        -- A direct preposition or case marker is structural evidence only
        -- in a checked adpositional projection with an actual nominal
        -- complement and an appropriate native attachment. Use the same
        -- head/complement resolver as the actual typed source tree.
        let projection := if [some .nmod, some .obl, some .advmod].contains p.dependency then
            CnLaw.Syntax.AdpositionalProjection.fromCategories?
              CnLaw.Syntax.ReviewCategory.linguistic CnLaw.Syntax.ReviewCategory.dependency
              p (children.map Prod.fst) .obl
          else none
        children.zipIdx.flatMap fun (child, index) =>
          let marker := projection.any fun actual =>
            index == actual.headIndex ||
              (child.1.dependency == some .case &&
                [some (.lex .PART), some (.lex .ADP)].contains child.1.linguistic)
          child.2 (some (p, nominalChild, clauseChild, marker))
    (label.cat, visit)
  (walk.2 none)

private def testMarker (tag : UD.UPOS) (role : Option UD.DepRel) : CnLaw.Syntax.Tree :=
  PhraseStructure.Tree.terminal { linguistic := some (.lex tag), dependency := role } "same"

private def testHost (tag : PhraseStructure.Cat) (role : UD.DepRel)
    (children : List CnLaw.Syntax.Tree) : CnLaw.Syntax.Tree :=
  PhraseStructure.Tree.node { linguistic := some tag, dependency := some role } children

-- The same spelling and token category cannot create mapping on their own.
example : structuralMarkerPieces (testHost (.lex .NOUN) .nmod
    [testMarker .NOUN none, testMarker .PART (some .case)]) == [("same", false), ("same", true)] := by decide
example : structuralMarkerPieces (testHost (.lex .NOUN) .nmod
    [testMarker .NOUN none, testMarker .PART none]) == [("same", false), ("same", false)] := by decide
example : structuralMarkerPieces (testHost (.lex .NOUN) .nmod
    [testMarker .VERB none, testMarker .PART (some .case)]) == [("same", false), ("same", false)] := by decide
example : structuralMarkerPieces (testHost (.lex .VERB) .obj
    [testMarker .NOUN none, testMarker .PART (some .case)]) == [("same", false), ("same", false)] := by decide
example : structuralMarkerPieces (testHost .S .advcl
    [testMarker .SCONJ (some .mark), testMarker .VERB none]) == [("same", true), ("same", false)] := by decide
example : structuralMarkerPieces (testHost (.lex .ADJ) .amod
    [testMarker .ADJ none, testMarker .PART (some .mark)]) == [("same", false), ("same", true)] := by decide
example : structuralMarkerPieces (testMarker .PART (some .case)) == [("same", false)] := by decide

-- The actual adposition and its explicit case marker share a validated
-- nominal complement. The nominal itself needs its own semantic evidence.
example : structuralMarkerPieces (testHost (.lex .ADP) .nmod
    [testMarker .ADP none, testMarker .NOUN (some .obl), testMarker .PART (some .case)]) ==
    [("same", true), ("same", false), ("same", true)] := by decide
-- No valid projection: competing heads, wrong complement, extra argument,
-- wrong host role, or a bare preposition all remain uncovered.
example : structuralMarkerPieces (testHost (.lex .ADP) .nmod
    [testMarker .ADP none, testMarker .ADP none, testMarker .NOUN (some .obl),
      testMarker .PART (some .case)]) == [("same", false), ("same", false), ("same", false),
      ("same", false)] := by decide
example : structuralMarkerPieces (testHost (.lex .ADP) .nmod
    [testMarker .ADP none, testMarker .NOUN (some .obj), testMarker .PART (some .case)]) ==
    [("same", false), ("same", false), ("same", false)] := by decide
example : structuralMarkerPieces (testHost (.lex .ADP) .nmod
    [testMarker .ADP none, testMarker .NOUN (some .obl), testMarker .NOUN (some .nsubj),
      testMarker .PART (some .case)]) == [("same", false), ("same", false), ("same", false),
      ("same", false)] := by decide
example : structuralMarkerPieces (testHost (.lex .ADP) .obj
    [testMarker .ADP none, testMarker .NOUN (some .obl), testMarker .PART (some .case)]) ==
    [("same", false), ("same", false), ("same", false)] := by decide
example : structuralMarkerPieces (testHost (.lex .ADP) .nmod
    [testMarker .ADP none, testMarker .NOUN (some .obl), testMarker .PART none]) ==
    [("same", true), ("same", false), ("same", false)] := by decide
example : structuralMarkerPieces (testMarker .ADP none) == [("same", false)] := by decide
example : structuralMarkerPieces (testHost (.lex .VERB) .acl
    [testMarker .VERB none, testMarker .PART (some .mark)]) ==
    [("same", false), ("same", true)] := by decide
example : structuralMarkerPieces (testHost (.lex .VERB) .acl
    [testMarker .VERB none, testMarker .PART none]) ==
    [("same", false), ("same", false)] := by decide

private def withStructuralCoverage (tree : CnLaw.Syntax.Tree)
    (pieces : Array (String × Bool)) : MetaM (Array (String × Bool)) := do
  let structural := (structuralMarkerPieces tree).toArray
  unless structural.map Prod.fst == pieces.map Prod.fst do
    throwError "Structural source pieces differ from the checked tree"
  return pieces.zipWith (fun (text, bound) (_, structural) => (text, bound || structural)) structural

private def piecesJson (pieces : Array (String × Bool)) : Json :=
  .arr (pieces.map fun (text, bound) => .arr #[toJson text, toJson bound])

open CnLaw.Syntax.Static in
private def sourcePieces (tree : Prepared Label Bindings) :
    Except Failure (Array (String × Bool)) := do
  let mut stack : List CnLaw.Syntax.Tree := []
  let mut pieces := #[]
  for row in tree.rows do
    let cat : CnLaw.Syntax.ReviewCategory :=
      { linguistic := some row.grammar.category, dependency := row.grammar.dependency }
    match row.shape with
    | .token text =>
      stack := PhraseStructure.Tree.terminal cat text :: stack
      let bound := row.value.any fun values => values.any fun value =>
        value.identity.isSome || value.referent.isSome || value.meaning.isSome
      pieces := pieces.push (text,bound)
    | .branch n =>
      stack := PhraseStructure.Tree.node cat (stack.take n).reverse :: stack.drop n
  let [root] := stack | throw .invalidTree
  let markers := (structuralMarkerPieces root).toArray
  unless markers.map Prod.fst == pieces.map Prod.fst do throw .invalidTree
  return pieces.zipWith (fun (text,bound) (_,marker) => (text, bound || marker)) markers

private structure StaticPosition where
  owner : Name
  key : String
  source : SourceText
  pieces : Array (String × Bool)

/- Printed positions are inventory, not independent witnesses. Coverage
can force all cuts here without affecting production point selection. -/
open CnLaw.Syntax.Static in
private def positionsFor {E : Type} (article : Article E Label Bindings)
    (family : CnLaw.Edition.Family E) : Except Failure (Array StaticPosition) := do
  letI := article.domain.equal
  unless article.instrument == family.instrument &&
      family.registered.map Prod.fst == article.domain.editions do throw .wrongSource
  let mut rows := #[]
  for sentence in article.sentences do
    let changes ← article.plan sentence
    let mut cache : Std.TreeMap Nat (Array (String × Bool)) := {}
    for ((edition, named), i) in family.registered.zipIdx do
      unless article.scope.contains i && sentence.scope.contains i do continue
      let [(_,number)] := sentence.numbers.filter (·.1.contains i) | throw .conflict
      let [(_,address)] := sentence.addresses.filter (·.1.contains i) | throw .conflict
      let (cut, tree) ← changes.segmentAt edition
      let pieces ← match cache[cut]? with
        | some pieces => pure pieces
        | none => sourcePieces tree
      cache := cache.insert cut pieces
      let src := SourceText.inEdition named.reference number address.key tree.index.text
      rows := rows.push ⟨article.symbols ++ sentence.owner, (article.key sentence.owner).key, src, pieces⟩
  return rows

private abbrev FamilyTable := Std.HashMap Expr (Array Name)

/-- Build the domain index once per scan, also for a filtered owner set. -/
private def indexedFamilies (env : Environment) : MetaM FamilyTable := do
  let mut index : FamilyTable := {}
  for j in [:env.header.moduleNames.size] do
    for family in editionFamilyTag.ext.getModuleEntries env j do
      let ty := (← getConstInfo family).type
      unless ty.isAppOf ``CnLaw.Edition.Family do continue
      let some edition := ty.getAppArgs[0]? | continue
      index := index.insert edition ((index.getD edition #[]).push family)
  return index

private unsafe def realizedMappings (index : FamilyTable) (i : ModuleIdx)
    (recordRetained : String → Name → SourceText → MetaM Unit) : MetaM Unit := do
  let env ← getEnv
  for decl in CnLaw.Syntax.Static.Lower.staticArticleTag.ext.getModuleEntries env i do
    let info ← getConstInfo decl
    let some edition := info.type.getAppArgs[0]? | throwError "Missing article domain: {decl}"
    let #[family] := index.getD edition #[] | throwError "Missing or ambiguous edition family for {decl}"
    let expr ← Meta.mkAppM ``positionsFor #[mkConst decl,mkConst family]
    let result ← Meta.evalExpr (Except CnLaw.Syntax.Static.Failure (Array StaticPosition))
      (← Meta.inferType expr) expr
    let .ok rows := result | throwError "Invalid source inventory for {decl}"
    for row in rows do
      let src := row.source
      let p := src.provision
      let modName := env.header.moduleNames[i]!.toString
      recordRetained modName row.owner src
      IO.println (Json.mkObj (identityFields p.law ++ [
        ("kind", toJson "realized_positions"), ("sentence", toJson row.owner.toString),
        ("staticKey", toJson row.key), ("declaration", toJson decl.toString),
        ("module", toJson modName), ("edition", toJson p.edition), ("article", articleJson p.article),
        ("suffix", articleSuffixJson p.article), ("paragraph", toJson p.paragraph),
        ("quotation", toJson src.quotation), ("mappedText", Json.arr #[Json.mkObj [
          ("kind", toJson "ordered"), ("terms", Json.arr #[]), ("pieces", piecesJson row.pieces)]])])).compress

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
      let used ← modelMeaningReferences info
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
          for r in ← modelMeaningReferences d do
            if modelTag.hasTag env r && !coveredRefs.contains r then
              if let some j := env.getModuleIdxFor? r then
                if env.header.moduleNames[j]! == env.header.moduleNames[i]! then
                  coveredRefs := coveredRefs.push r
      let row := Json.mkObj (identityFields p.law ++ [("coveredModels", toJson (coveredRefs.map Name.toString)), ("directModel", toJson direct), ("mappedText", toJson ((mappedText.filter (fun m => m.1 == decl)).map Prod.snd)), ("validityEvent", toJson (validityEventTag.hasTag env decl)), ("meaningType", toJson meaningType), ("reading", toJson readingState), ("normDeferralRequest", toJson (normVerificationDeferralTag.getParam? env decl)), ("models", toJson (modelRefs.map Name.toString)), ("enumerationMappings", toJson ((mappings.filter (fun m => m.1 == decl)).map (fun m => m.2.toString))), ("enumerationProjections", toJson ((projections.filter (fun m => m.1 == decl)).map (fun m => m.2.toString))), ("organizationActorProjections", toJson ((organizationActors.filter (fun m => m.1 == decl)).map (fun m => m.2.toString))), ("modelTypes", toJson (typeRefs.map Name.toString)), ("supporting", toJson supportingJson), ("module", toJson env.header.moduleNames[i]!.toString),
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
