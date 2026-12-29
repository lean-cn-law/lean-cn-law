import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry
import CnLaw.Kernel.Syntax.Reference.Selected
import CnLaw.Kernel.Syntax.Tree.Nominal

open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects

edition_family for registered "fixture-edition-windows" titled "合成版本夹具" where
  enacted ("2000-01-01", 20000101)
  amended ("2003-03-29", 20030329)
  amended ("2004-03-14", 20040314)
  amended ("2018-03-11", 20180311)

private abbrev Input := Article Edition Label Bindings

private def twoEditions : List Edition := [.amended2004, .amended2018]

-- The synthetic corpus is deliberately separate from the author command.
private def fixture (a : Input) (print : Lean.Name → Edition → Option (ArticleId × String × String)) :
    Option (Registry Edition) := do
  let pin := fun (id : ProvisionId) (e : Edition) => do
    let sentence ← a.sentences.find? fun s => a.key s.owner == id
    let ref ← editionFamily.reference? e
    let (number,paragraph,text) ← print sentence.owner e
    return (⟨id,⟨"fixture","digest",number,[← paragraph.toNat?]⟩,.paragraph paragraph,
      LawSource.SourceText.inEdition ref number paragraph text⟩ : Site)
  (registry editionFamily.reference? (fun id ref => do
    let e ← articleOrdinals.editions.find? fun e => editionFamily.reference? e == some ref
    pin id e) pin [a]).toOption

namespace IndexShadow

-- The phrase keyword must not reserve ordinary Lean identifiers.
#guard (let collect := fun (x : Nat) => x + 1; collect 1) == 2

-- Neither author namespace owns the archive of the registered edition family.
private def articleSentenceIndex : CnLaw.LawSource.PrintedSentenceIndex := ⟨"fixture-edition-windows", []⟩
private def varied.articleSentenceIndex : CnLaw.LawSource.PrintedSentenceIndex := ⟨"fixture-edition-windows", []⟩

formalized_article archived retained_from .amended2004 where
  | S anchorClause source 4 "1"
    | NOUN "列明事项" =>
        model marker : ObjectId := ⟨"anchor"⟩ =>
          { explanation := "只核对地址。", value := .term marker }
    | PUNCT "。"
  | S varied source 4 "1" ({ conclusion := "档案定位", scopeNote := "测试" })
    | NOUN "例示平等"
    | PUNCT "、" through .amended2004
    | NOUN "团结"
    | PUNCT "、" through .amended2004
    | NOUN as qualities
      | NOUN "互助" =>
          model aid : CnLaw.Objects.ObjectId := ⟨"aid"⟩ =>
            { explanation := "旧版已有。", value := .term aid }
      | ADJ "和谐" .conj retained_from .amended2018 =>
          model harmony : CnLaw.Objects.ObjectId := ⟨"harmony"⟩ =>
            { explanation := "新版新增。" }
    | NOUN "关系"
    | PUNCT "。"

  | S laterOnly source 4 "2" retained_from .amended2018
    | NOUN "另列事项" => model laterMarker : ObjectId := ⟨"later"⟩ => { explanation := "另有生效范围。", value := .term laterMarker }
    | PUNCT "。"

private def indexChecks : Option Bool := do
  let db ← fixture archived fun owner e => do
    guard (twoEditions.contains e)
    if owner == `anchorClause then return (4,"1","列明事项。")
    else if owner == `varied then
      return (4,"1", if e == .amended2018 then "例示平等团结互助和谐关系。" else "例示平等、团结、互助关系。")
    else if owner == `laterOnly && e == .amended2018 then return (4,"2","另列事项。")
    else none
  let key := archived.key `varied
  for e in twoEditions do
    let s ← (db.atEdition key e).toOption
    let q ← (query s `varied.qualities).toOption
    let members := q.cursor.coordination.map (·.members) <|> q.cursor.children
    let ids ← (← members).mapM Cursor.identity
    guard (s.record.site.source.provision.paragraph == "1" &&
      ids == (if e == .amended2018 then [⟨"aid"⟩,⟨"harmony"⟩] else [⟨"aid"⟩]))
    if e == .amended2018 then
      let h ← (query s `varied.harmony).toOption
      let row := h.node.row
      let wrong := {row with grammar := {row.grammar with dependency := some .obj}}
      let changed ← certify (s.record.tree.rows.set h.id wrong)
      guard (q.cursor.coordination.isSome && changed.index.text == s.record.tree.index.text &&
        !validate s s.record.site changed.rows)
    else guard ((query s `varied.harmony).toOption.isNone && q.cursor.coordination.isNone)
  let index := articlePreparedWindows.windowIndex twoEditions
  let read := fun e => (db.atEdition key e).toOption.map (·.record.tree.index.text)
  guard (index.queryAt? read 20040313 == none &&
    index.queryAt? read 20040314 == some "例示平等、团结、互助关系。" &&
    index.queryAt? read 20180310 == some "例示平等、团结、互助关系。" &&
    index.queryAt? read 20180311 == some "例示平等团结互助和谐关系。")
  return (db.atEdition (archived.key `anchorClause) .amended2004).toOption.isSome &&
    (db.atEdition (archived.key `laterOnly) .amended2004).toOption.isNone &&
    (db.atEdition (archived.key `laterOnly) .amended2018).toOption.isSome

#guard indexChecks == some true
end IndexShadow

namespace ReorderedModifiers

-- Definitions remain active in a distinct source sentence in both editions.
-- The changing printings cite those stable identities; an expired definition
-- cannot silently be resurrected merely because its name is still present.
formalized_article reordered retained_from .amended2004 where
  | S origins source 4 "2"
    | ADJ "平等" export_term equal => { explanation := "第一项。" }
    | NOUN "团结" export_term unity => { explanation := "第二项。" }
    | NOUN "互助" export_term aid => { explanation := "第三项。" }
    | ADJ "和谐" export_term harmony => { explanation := "第四项。" }
    | PUNCT "。"
  | S qualities source 4 "1"
    | NOUN
      | NOUN .adjunction retained_from .amended2004 through .amended2004
        | ADJ "平等" => use_term origins.equal => { explanation := "第一项。" }
        | NOUN "团结" .conj => use_term origins.unity => { explanation := "第二项。" }
        | NOUN "互助" .conj => use_term origins.aid => { explanation := "第三项。" }
        | ADJ "和谐" .conj => use_term origins.harmony => { explanation := "第四项。" }
      | NOUN .adjunction retained_from .amended2018
        | ADJ "平等" => use_term origins.equal => { explanation := "第一项。" }
        | NOUN "互助" .conj => use_term origins.aid => { explanation := "第二项。" }
        | NOUN "团结" .conj => use_term origins.unity => { explanation := "第三项。" }
        | ADJ "和谐" .conj => use_term origins.harmony => { explanation := "第四项。" }
      | NOUN "关系"
    | PUNCT "。"

private def evidenceAt (e : Edition) : String :=
  if e == .amended2004 then "平等团结互助和谐关系。" else "平等互助团结和谐关系。"

private def ordered : Option Bool := do
  let db ← fixture reordered fun owner e => do
    guard (twoEditions.contains e)
    if owner == `origins then return (4,"2","平等团结互助和谐。")
    else if owner == `qualities then return (4,"1",evidenceAt e)
    else none
  let source := reordered.key `origins
  let key := reordered.key `qualities
  let active := reordered.domain.editions.filter fun e =>
    (reordered.domain.ordinal? e).any reordered.scope.contains
  guard (active == twoEditions)
  for e in twoEditions do
    let definition ← (db.atEdition source e).toOption
    let selected ← (db.atEdition key e).toOption
    let defs ← definition.declarations.toOption
    let uses ← selected.termUses.toOption
    let root ← (query selected `qualities).toOption
    let some [noun,_] := root.cursor.children | none
    let some [modifier,_] := noun.children | none
    guard (modifier.node.row.grammar.adjunction)
    let ids := fun (names : List Lean.Name) => names.map fun name => declarationId source (`origins ++ name)
    let expected := if e == .amended2004 then [`equal,`unity,`aid,`harmony] else [`equal,`aid,`unity,`harmony]
    guard (defs.all (·.declaresTerm) && uses.all (!·.declaresTerm) &&
      defs.map (·.term) == ids [`equal,`unity,`aid,`harmony] &&
      uses.map (·.term) == ids expected && uses.map (·.firstToken) == [0,1,2,3] &&
      selected.record.site.source.quotation == evidenceAt e &&
      selected.record.tree.index.text == evidenceAt e)
  return true

#guard ordered == some true

end ReorderedModifiers

namespace QualifiedNominalWindows

open CnLaw.Objects in
formalized_article qualifiedArticle retained_from .amended2004 where
  | S qualifiedScope source 17 "1"
      ({ conclusion := "版次所列类别", scopeNote := "通用名词修饰模型" })
    | NOUN as base
      | ADJ "普通" .amod => model baseQualifier : ObjectId := ⟨"fixture.baseQualifier"⟩ =>
          { explanation := "已有的限定" }
      | NOUN "人员" => model baseHead : ObjectId := ⟨"fixture.baseHead"⟩ =>
          { explanation := "已有对象" }
    | NOUN retained_from .amended2018
      | PUNCT "、"
      | NOUN as extension
        | ADJ "特殊" .amod => model extraQualifier : ObjectId := ⟨"fixture.extraQualifier"⟩ =>
            { explanation := "后续版次的限定" }
        | NOUN "人员" => model extraHead : ObjectId := ⟨"fixture.extraHead"⟩ =>
            { explanation := "后续版次的对象" }
    | PUNCT "。"

private def checkNominal : Option Bool := do
  let db ← fixture qualifiedArticle fun owner e => do
    guard (owner == `qualifiedScope && twoEditions.contains e)
    return (17,"1",if e == .amended2018 then "普通人员、特殊人员。" else "普通人员。")
  let key := qualifiedArticle.key `qualifiedScope
  for e in twoEditions do
    let s ← (db.atEdition key e).toOption
    let base ← (query s `qualifiedScope.base).toOption
    let head ← base.cursor.nominalHead.toOption
    guard (head.identity == some ⟨"fixture.baseHead"⟩)
    if e == .amended2018 then
      let extra ← (query s `qualifiedScope.extension).toOption
      let head ← extra.cursor.nominalHead.toOption
      let qualifiers ← (extra.cursor.nominalDependents (· == .amod)).toOption
      guard (head.identity == some ⟨"fixture.extraHead"⟩ &&
        qualifiers.map Cursor.identity == [some ⟨"fixture.extraQualifier"⟩])
      let qualifier ← (query s `qualifiedScope.extraQualifier).toOption
      let row := qualifier.node.row
      let rows := s.record.tree.rows.set qualifier.id
        {row with grammar := {row.grammar with dependency := some .obj}}
      let changed ← certify rows
      guard (changed.index.text == s.record.tree.index.text && !validate s s.record.site rows)
    else guard ((query s `qualifiedScope.extension).toOption.isNone)
  return true
#guard checkNominal == some true

end QualifiedNominalWindows

namespace PredicateWindows

open CnLaw.Objects in
formalized_article predicateArticle retained_from .amended2004 where
  | S predicateScope source 18 "1"
      ({ conclusion := "按版次选择谓词", scopeNote := "实际谓词和开放补足" })
    | NOUN "原有事项" => model existing : ObjectId := ⟨"fixture.existing"⟩ =>
        { explanation := "原有对象" }
    | VERB retained_from .amended2018 as later
      | VERB "需要" => model necessary : ObjectId := ⟨"fixture.necessary"⟩ =>
          { explanation := "支配补足语" }
      | VERB "办理" .xcomp => model action : ObjectId := ⟨"fixture.action"⟩ =>
          { explanation := "开放补足语" }
    | PUNCT "。"

private def checkPredicate : Option Bool := do
  let db ← fixture predicateArticle fun owner e => do
    guard (owner == `predicateScope && twoEditions.contains e)
    return (18,"1",if e == .amended2018 then "原有事项需要办理。" else "原有事项。")
  let key := predicateArticle.key `predicateScope
  let early ← (db.atEdition key .amended2004).toOption
  guard ((query early `predicateScope.later).toOption.isNone)
  let s ← (db.atEdition key .amended2018).toOption
  let later ← (query s `predicateScope.later).toOption
  let some [head,action] := later.cursor.children | none
  guard (head.identity == some ⟨"fixture.necessary"⟩ &&
    action.identity == some ⟨"fixture.action"⟩ &&
    action.node.row.grammar.dependency == some .xcomp &&
    (later.cursor.role .xcomp).map (·.id) == some action.id)
  let row := action.node.row
  let rows := s.record.tree.rows.set action.id
    {row with grammar := {row.grammar with dependency := some .nsubj}}
  let changed ← certify rows
  return changed.index.text == s.record.tree.index.text && !validate s s.record.site rows
#guard checkPredicate == some true
end PredicateWindows

namespace TypedNominalProjectionWindows
open CnLaw.Objects in
formalized_article projectedArticle retained_from .amended2004 where
  | S projectedScope source 919 "1"
      ({ conclusion := "版次实际属性", scopeNote := "类型化名词投影" })
    | NOUN as base : (PropertyAttribution ObjectId ObjectId)
      | NOUN "国家" .nmod => model owner : ObjectId := ⟨"fixture.projectedOwner"⟩ => { explanation := "实际主体。" }
      | NOUN "统一" => model propertyHead : ObjectId := ⟨"fixture.projectedAttribute"⟩ => { explanation := "实际属性。" }
    | NOUN retained_from .amended2018
      | NOUN "其他"
private def checkProjection : Option Bool := do
  let db ← fixture projectedArticle fun owner e => do
    guard (owner == `projectedScope && twoEditions.contains e)
    return (919,"1",if e == .amended2018 then "国家统一其他" else "国家统一")
  for e in twoEditions do
    let s ← (db.atEdition (projectedArticle.key `projectedScope) e).toOption
    let base ← (query s `projectedScope.base).toOption
    let head ← base.cursor.nominalHead.toOption
    let owner ← (base.cursor.nominalOwner).toOption
    guard (head.identity == some ⟨"fixture.projectedAttribute"⟩ &&
      owner == some ⟨"fixture.projectedOwner"⟩)
  return true
#guard checkProjection == some true
end TypedNominalProjectionWindows
