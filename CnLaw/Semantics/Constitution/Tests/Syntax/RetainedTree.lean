-- @audit-tag retained-tree
import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Reference.Selected
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»

open CnLaw.Semantics.Constitution.Tests.Sources

namespace CnLaw.Semantics.Constitution.Tests.Retained
open CnLaw CnLaw.Objects CnLaw.Syntax CnLaw.Syntax.Static GeneralPrinciple

private abbrev Input := Article Edition Label Bindings

/-- Independent synthetic printings. Real article checks below also
compare the exact archived rows from the historical corpus. -/
private def fixture (a : Input) (owner : Lean.Name) (number : ArticleId)
    (print : Edition → Option (String × String)) : Option (Registry Edition) := do
  let pin := fun (id : ProvisionId) (e : Edition) => do
    guard (id == a.key owner)
    let ref ← editionFamily.reference? e
    let (address,text) ← print e
    return (⟨id,⟨"fixture","digest",number,[← address.toNat?]⟩,.paragraph address,
      LawSource.SourceText.inEdition ref number address text⟩ : Site)
  let corpus := fun id ref => do
    let e ← HistoricalCorpus.supportedEditions.find? (fun e => editionFamily.reference? e == some ref)
    pin id e
  (registry editionFamily.reference? corpus pin [a]).toOption

private def older := "国家行政机关、审判机关、检察机关都由人民代表大会产生，对它负责，受它监督。"
private def newer := "国家行政机关、监察机关、审判机关、检察机关都由人民代表大会产生，对它负责，受它监督。"
-- Article 4 replaces a complete phrase, including punctuation; not every
-- textual amendment can be modelled as a positive-only leaf insertion.
private def article4Older :=
  "国家保障各少数民族的合法的权利和利益，维护和发展各民族的平等、团结、互助关系。"
private def article4Newer :=
  "国家保障各少数民族的合法的权利和利益，维护和发展各民族的平等团结互助和谐关系。"

private def checkOrgans (e : Edition) : Option Bool := do
  let db ← (HistoricalCorpus.registryFor [article3]).toOption
  let key := article3.key `stateOrganAccountability
  let s ← (db.atEdition key e).toOption
  let expected := [(`administration,"国家行政机关","prc.state_administrative_organ")] ++
    (if e == .amended2018 then [(`supervisionCommission,"监察机关","prc.supervision_organ")] else []) ++
    [(`court,"审判机关","prc.people_court"),(`procuratorate,"检察机关","prc.people_procuratorate")]
  let quotation := if e == .amended2018 then newer else older
  let site := s.record.site
  guard (site.source.quotation == quotation && site.source.provision.paragraph == "3" &&
    s.record.tree.index.text == quotation && (db.atEdition key .amended1980).toOption.isNone)
  let mut ids := []
  for (name,word,category) in expected do
    let node ← (query s (`stateOrganAccountability ++ name)).toOption
    guard (node.cursor.spelling == word &&
      (← node.cursor.binding).referent == some (.category ⟨"cn.classification.state-organ"⟩ ⟨category⟩))
    ids := node.id :: ids
  let members ← (← (query s `stateOrganAccountability.listedOrgans).toOption).cursor.coordination
  guard (members.members.map (·.id) == ids.reverse &&
    decide (ids.Pairwise (· > ·)) && (query s `stateOrganAccountability.supervisionCommission).toOption.isSome ==
    (e == .amended2018))
  let wrong ← (db.atEdition key (if e == .amended2018 then .amended2004 else .amended2018)).toOption
  return !validate s wrong.record.site s.record.tree.rows &&
    !validate s {site with source := {site.source with quotation := ""}} s.record.tree.rows &&
    !validate s {site with address := .paragraph "4"} s.record.tree.rows &&
    (db.corpus key ⟨"different-instrument",s.ref.key⟩).isNone &&
    (db.corpus key ⟨"cn_01_001","1978-03-05"⟩).isNone

#guard HistoricalCorpus.supportedEditions.all fun e => checkOrgans e == some true

formalized_article article4Prototype retained_from .enacted1982 where
  | S relationsPrototype source 4 "1"
    | NOUN "国家保障各少数民族的合法的权利和利益"
    | PUNCT "，"
    | VERB "维护和发展"
    | NOUN "各民族"
    | PART "的"
    | NOUN
      | NOUN through .amended2004
        | NOUN "平等"
        | PUNCT "、"
        | NOUN "团结"
        | PUNCT "、"
        | NOUN "互助"
      | NOUN retained_from .amended2018
        | NOUN "平等"
        | NOUN "团结"
        | NOUN "互助"
        | NOUN "和谐" export_term harmony =>
            model harmonyValue : ObjectId := ⟨"和谐"⟩ =>
              { explanation := "只核对术语出现位置。", value := .term harmonyValue }
      | NOUN "关系" export_term relation =>
          model relationValue : ObjectId := ⟨"关系"⟩ =>
            { explanation := "只核对术语出现位置。", value := .term relationValue }
    | PUNCT "。"

private def relationChecks : Option Bool := do
  let db ← fixture article4Prototype `relationsPrototype 4 fun e =>
    some ("1", if e == .amended2018 then article4Newer else article4Older)
  let key := article4Prototype.key `relationsPrototype
  let entries ← (article4Prototype.discoverTerms db articlePreparedWindows).toOption
  let [(grouped,_)] := Terminology.lookup entries "关系" | none
  guard (grouped.recordedWindows.length == 6 && entries.length == 7 &&
    (db.atEdition key .amended1980).toOption.isNone)
  for e in HistoricalCorpus.supportedEditions do
    let s ← (db.atEdition key e).toOption
    let current := e == .amended2018
    let expected := if current then article4Newer else article4Older
    let row ← (← HistoricalCorpus.indexed EthnicRelations.article4 e)[1]?
    guard (row.source.quotation == expected)
    let tokens := s.record.tree.index.nodes.toList.filterMap fun node =>
      match node.row.shape with | .token t => some t | _ => none
    guard (String.join tokens == expected && tokens.count "、" == (if current then 0 else 2) &&
      tokens.contains "和谐" == current)
    let found := entries.filter (·.source.provision.edition == s.ref.key)
    guard (found.map (fun x => (x.spelling,x.firstToken)) ==
      (if current then [("和谐",8),("关系",9)] else [("关系",10)]))
    if current then
      let site := s.record.site
      guard (!validate s {site with source := {site.source with quotation := article4Older}} s.record.tree.rows)
  return true

#guard relationChecks == some true

formalized_article invalidCandidate retained_from .amended2004 where
  | S candidateSentence source 4 "1"
    | NOUN
      | NOUN retained_from .amended2018
        | NOUN "和谐" export_term harmony =>
            model harmonyValue : ObjectId := ⟨"和谐"⟩ =>
              { explanation := "只核对术语出现位置。", value := .term harmonyValue }
      | NOUN "社会" export_term society =>
          model societyValue : ObjectId := ⟨"社会"⟩ =>
            { explanation := "只核对术语出现位置。", value := .term societyValue }
      | NOUN "关系" export_term relation =>
          model relationValue : ObjectId := ⟨"关系"⟩ =>
            { explanation := "只核对术语出现位置。", value := .term relationValue }
      , { description := "错误：两版共用的说明引用晚版节点。"
          syntaxCandidates := [{ key := some `lateAttachment, modifiers := [[`society]], fromTargets := [`relation], target := `harmony, reason := "测试" }] }
    | PUNCT "。"

formalized_article attachedClause retained_from .amended2004 where
  | S clauseSentence source 4 "1"
    | S .adjunction
      | NOUN retained_from .amended2018
        | NOUN "和谐" export_term harmony =>
            model harmonyValue : ObjectId := ⟨"和谐"⟩ =>
              { explanation := "只核对术语出现位置。", value := .term harmonyValue }
      | NOUN export_term socialRelation ["社会", "关系"]
        | NOUN "社会"
        | NOUN "关系"
    | PUNCT "。"

formalized_article invalidSegments retained_from .amended2004 where
  | S segmentSentence source 4 "1"
    | S .projection
      | NOUN retained_from .amended2018
        | NOUN "和谐" export_term harmony =>
            model harmonyValue : ObjectId := ⟨"和谐"⟩ =>
              { explanation := "只核对术语出现位置。", value := .term harmonyValue }
      | NOUN export_term broken ["社会", "错误"]
        | NOUN "社会"
        | NOUN "关系"
    | PUNCT "。"

private def toy (a : Input) (owner : Lean.Name) : Option (Registry Edition) :=
  fixture a owner 4 fun e => match e with
    | .amended2004 => some ("1","社会关系。")
    | .amended2018 => some ("1","和谐社会关系。")
    | _ => none

private def twoEditions := [Edition.amended2004,.amended2018]

private def optionalChecks : Option Bool := do
  let good ← toy attachedClause `clauseSentence
  let bad ← toy invalidSegments `segmentSentence
  let late ← toy invalidCandidate `candidateSentence
  for e in twoEditions do
    let s ← (good.atEdition (attachedClause.key `clauseSentence) e).toOption
    let [clause,_] ← (← (query s `clauseSentence).toOption).cursor.children | none
    guard (clause.node.row.grammar.category == .S && clause.node.row.grammar.adjunction &&
      s.auditLocal.toOption.isSome)
    let broken ← (bad.atEdition (invalidSegments.key `segmentSentence) e).toOption
    guard (broken.auditLocal.toOption.isNone &&
      (broken.term `segmentSentence.broken).toOption.isNone)
    let absent ← (late.atEdition (invalidCandidate.key `candidateSentence) e).toOption
    guard (absent.auditLocal.toOption.isSome == (e == .amended2018))
  let terms ← (attachedClause.discoverTerms good articlePreparedWindows).toOption
  let [(combined,_)] := Terminology.lookup terms "社会关系" | none
  return combined.recordedWindows.map Prod.fst == ["2004-03-14","2018-03-11"] &&
    (terms.filter (·.term == combined.term)).map (fun row =>
      (row.source.provision.edition,row.sourceSegments.head?.map (·.firstToken))) ==
      [("2004-03-14",some 0),("2018-03-11",some 1)]

#guard optionalChecks == some true

-- Only actual references to an out-of-phrase local fail. A nested binder may shadow it.
example (neighbor : Nat) : Nat := neighbor + selected_scope% [neighbor] ((fun neighbor => neighbor + 1) 2)

/-- error: model cannot read neighbor outside this phrase -/
#guard_msgs in
example (neighbor : Nat) : Nat := selected_scope% [neighbor] (neighbor + 1)

/-- error: expected exactly one source numbering declaration -/
#guard_msgs in
formalized_article missingAnchor retained_from .amended2004 where
  | S variation source "1"
    | PUNCT "。"

/-- error: expected exactly one source numbering declaration -/
#guard_msgs in
formalized_article mixedAnchors retained_from .amended2004 source 4 where
  | S variation source 5 "1"
    | PUNCT "。"

/-- error: model cannot read neighbor outside this phrase -/
#guard_msgs in
example (neighbor : Nat) : Nat :=
  selected_scope% [neighbor] (show Nat from by exact neighbor)

example (neighbor : Nat) : Nat :=
  neighbor + selected_scope% [neighbor] (show Nat from by
    let neighbor := 2
    exact neighbor)

-- A postfix edition bound must not reserve the identifier used by Article 15.
example (through : Nat) : Nat := through

-- A direct named identity replaces the obsolete tuple projection. The
-- two-way dependency below must still fail, even with identical spelling.
formalized_article projections retained_from .amended2004 where
  | S identifier source 1 "1"
    | NOUN "机关" =>
        model view : ObjectId := ⟨"fixture.organization"⟩ =>
          { explanation := "测试组织" }
    | NOUN "标识" =>
        model direct := identifier.view =>
          { explanation := "直接引用" }
    | PUNCT "。"

formalized_article badProjection retained_from .amended2004 where
  | S invalidIdentifier source 1 "1"
    | NOUN "机关" =>
        model view := invalidIdentifier.direct =>
          { explanation := "循环引用" }
    | NOUN "标识" =>
        model direct := invalidIdentifier.view =>
          { explanation := "循环引用" }
    | PUNCT "。"

private def aliasChecks : Option Bool := do
  let words := fun (_ : Edition) => some ("1","机关标识。")
  let good ← fixture projections `identifier 1 words
  let bad ← fixture badProjection `invalidIdentifier 1 words
  for e in twoEditions do
    let s ← (good.atEdition (projections.key `identifier) e).toOption
    let direct ← (query s `identifier.direct).toOption
    guard (s.auditLocal.toOption.isSome && direct.cursor.identity == some ⟨"fixture.organization"⟩)
    let invalid ← (bad.atEdition (badProjection.key `invalidIdentifier) e).toOption
    guard (invalid.auditLocal.toOption.isNone)
  return true

#guard aliasChecks == some true

-- Missing bounds are relative to the sentence. An explicit endpoint
-- outside its local domain cannot be treated as a lawfully absent word.
private def durationChecks : Option Bool := do
  let [sentence] := projections.sentences | none
  let first :: _ := sentence.rows | none
  let domain := CnLaw.Edition.EditionOrdinals.from twoEditions
  let lo := domain.ordinal .amended2004
  let hi := domain.ordinal .amended2018
  let test := fun (w : Interval) (e : Edition) => do
    let plan ← (changes domain [{first with window := some w}] (some ⟨lo,hi⟩)).toOption
    match plan.treeAt e with
    | .ok _ => some true
    | .error .absent => some false
    | _ => none
  let label := first.row.grammar
  let ambiguous := {first with labels := [(⟨lo,hi⟩,label),(⟨hi,hi⟩,label)]}
  let plan ← (changes domain [ambiguous]).toOption
  let .error .conflict := plan.treeAt .amended2018 | none
  let early := Interval.ofBounds domain none (some .amended2004)
  let late := Interval.ofBounds domain (some .amended2018) none
  return test early .amended2004 == some true && test early .amended2018 == some false &&
    test late .amended2004 == some false && test late .amended2018 == some true &&
    (test ⟨hi,lo⟩ .amended2004).isNone &&
    (test ⟨domain.ordinal .enacted1982,hi⟩ .amended2018).isNone &&
    (test ⟨lo,lo⟩ .amended1999).isNone

#guard durationChecks == some true

namespace IndexShadow

-- Neither author namespace owns the archive of the registered edition family.
private def articleSentenceIndex : CnLaw.LawSource.PrintedSentenceIndex := ⟨"cn_01_001", []⟩
private def varied.articleSentenceIndex : CnLaw.LawSource.PrintedSentenceIndex := ⟨"cn_01_001", []⟩

formalized_article archived retained_from .amended2004 where
  | S anchorClause source 4 "1"
    | NOUN "中华人民共和国各民族一律平等" =>
        model marker : ObjectId := ⟨"anchor"⟩ =>
          { explanation := "只核对地址。", value := .term marker }
    | PUNCT "。"
  | S varied source 4 "1"
    | NOUN "国家保障各少数民族的合法的权利和利益，维护和发展各民族的平等"
    | PUNCT "、" through .amended2004
    | NOUN "团结"
    | PUNCT "、" through .amended2004
    | NOUN as qualities
      | NOUN "互助" =>
          model aid : CnLaw.Objects.ObjectId := ⟨"aid"⟩ =>
            { explanation := "旧版已有。", value := .term aid }
      | ADJ "和谐" .conj retained_from .amended2018 =>
          model harmony : CnLaw.Objects.ObjectId := ⟨"harmony"⟩ =>
            { explanation := "新版新增。", value := .term harmony }
    | NOUN "关系"
    | PUNCT "。"

private def check : Option Bool := do
  let id := archived.key `varied
  let pin := fun (owner : ProvisionId) (e : Edition) => do
    let index := if owner == id then 1 else 0
    let site ← (← HistoricalCorpus.indexed EthnicRelations.article4 e)[index]?
    return {site with identity := owner}
  let db ← (registry editionFamily.reference? (fun owner ref => do
    let e ← twoEditions.find? fun e => editionFamily.reference? e == some ref
    pin owner e) pin [archived]).toOption
  for e in twoEditions do
    let s ← (db.atEdition id e).toOption
    let q ← (query s `varied.qualities).toOption
    let members := q.cursor.coordination.map (·.members) <|> q.cursor.children
    let ids ← (← members).mapM Cursor.identity
    guard (s.record.site.source.provision.paragraph == "1" &&
      ids == (if e == .amended2018 then [⟨"aid"⟩,⟨"harmony"⟩] else [⟨"aid"⟩]))
    if e == .amended2018 then
      let h ← (query s `varied.harmony).toOption
      let row := h.node.row
      let wrong := {row with grammar := {row.grammar with dependency := some .obj}}
      let rows := s.record.tree.rows.set h.id wrong
      let changed ← certify rows
      guard (q.cursor.coordination.isSome && changed.index.text == s.record.tree.index.text &&
        !validate s s.record.site rows)
    else guard ((query s `varied.harmony).toOption.isNone && q.cursor.coordination.isNone)
  return true
#guard check == some true
end IndexShadow

namespace ResolvedPrintedLocations
formalized_article differentPositions retained_from .amended2004 where
  | S sameText source 4 "3" retained_from .amended1999 through .amended1999
      source "1" retained_from .amended2004 through .amended2004
      source "2" retained_from .amended2018
    | NOUN "档案文字"
    | PUNCT "。"

private def positions : Option Bool := do
  let printing := fun (e : Edition) => do
    let address ← match e with
      | .amended1999 => some "3"
      | .amended2004 => some "1"
      | .amended2018 => some "2"
      | _ => none
    return (address,"档案文字。")
  let db ← fixture differentPositions `sameText 4 printing
  let key := differentPositions.key `sameText
  for (e,para) in [(Edition.amended1999,"3"),(.amended2004,"1"),(.amended2018,"2")] do
    let ref ← editionFamily.reference? e
    let site ← db.corpus key ref
    guard (site.source.quotation == "档案文字。" && site.source.provision.paragraph == para)
    if e == .amended1999 then guard ((db.atEdition key e).toOption.isNone)
    else guard ((← (db.atEdition key e).toOption).record.site == site)
  return (db.corpus key (← editionFamily.reference? .amended1993)).isNone

#guard positions == some true
end ResolvedPrintedLocations

namespace StableTermScope
formalized_article scopeExample retained_from .amended2004 where
  | S groups source 4 "1"
    | NOUN
      | NOUN "A" export_term stableTerm =>
          model _stableKey : ObjectId := ⟨"stable"⟩ => { explanation := "全期。" }
      | NOUN .adjunction retained_from .amended2018
        | NOUN "B" export_term lateTerm =>
            model _lateKey : ObjectId := ⟨"late"⟩ => { explanation := "后期。" }

private def stable : Option Bool := do
  let db ← fixture scopeExample `groups 4 fun e => some ("1",if e == .amended2018 then "AB" else "A")
  for e in twoEditions do
    let s ← (db.atEdition (scopeExample.key `groups) e).toOption
    let t ← (s.term `groups.stableTerm).toOption
    guard (t.origin.identity == some ⟨"stable"⟩ &&
      (s.term `groups.lateTerm).toOption.map (·.origin.identity) ==
        (if e == .amended2018 then some (some ⟨"late"⟩) else none))
  return true

#guard stable == some true
end StableTermScope

namespace ReorderedModifiers

-- A declaration remains active in the edition that cites it. A separate
-- printed occurrence carries the reordered citation, never a stale target.
formalized_article reordered retained_from .amended2004 where
  | S qualities source 4 "1"
    | NOUN
      | NOUN .adjunction
        | ADJ "平等" export_term equal => { explanation := "第一项。" }
        | NOUN "团结" .conj export_term unity => { explanation := "第二项。" }
        | NOUN "互助" .conj export_term aid => { explanation := "第三项。" }
        | ADJ "和谐" .conj export_term harmony => { explanation := "第四项。" }
      | NOUN "关系"
    | PUNCT "。"
  | S citation source 4 "2" retained_from .amended2018
    | NOUN
      | NOUN .adjunction
        | ADJ "平等" => use_term qualities.equal => { explanation := "第一项。" }
        | NOUN "互助" .conj => use_term qualities.aid => { explanation := "第二项。" }
        | NOUN "团结" .conj => use_term qualities.unity => { explanation := "第三项。" }
        | ADJ "和谐" .conj => use_term qualities.harmony => { explanation := "第四项。" }
      | NOUN "关系"
    | PUNCT "。"

private def ordered : Option Bool := do
  let source := reordered.key `qualities
  let use := reordered.key `citation
  let pin := fun (id : ProvisionId) (e : Edition) => do
    let ref ← editionFamily.reference? e
    guard (twoEditions.contains e && (id == source || (id == use && e == .amended2018)))
    let n := if id == source then 1 else 2
    let words := if id == source then "平等团结互助和谐关系。" else "平等互助团结和谐关系。"
    return (⟨id,⟨"fixture","digest",4,[n]⟩,.paragraph (toString n),
      LawSource.SourceText.inEdition ref 4 (toString n) words⟩ : Site)
  let db ← (registry editionFamily.reference? (fun id ref => do
    let e ← twoEditions.find? fun e => editionFamily.reference? e == some ref
    pin id e) pin [reordered]).toOption
  let early ← (db.atEdition source .amended2004).toOption
  let late ← (db.atEdition use .amended2018).toOption
  let defs ← early.declarations.toOption
  let uses ← late.termUses.toOption
  let ids := fun (names : List Lean.Name) => names.map fun name => declarationId source (`qualities ++ name)
  return (db.atEdition use .amended2004).toOption.isNone &&
    defs.all (·.declaresTerm) && uses.all (!·.declaresTerm) &&
    defs.map (·.term) == ids [`equal,`unity,`aid,`harmony] &&
    uses.map (·.term) == ids [`equal,`aid,`unity,`harmony] &&
    uses.map (·.firstToken) == [0,1,2,3]

#guard ordered == some true
end ReorderedModifiers

end CnLaw.Semantics.Constitution.Tests.Retained
