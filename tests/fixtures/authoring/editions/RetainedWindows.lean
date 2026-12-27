import CnLaw.Kernel.Syntax.Query.SourceQueries.Cases
import CnLaw.Kernel.Syntax.Source.SentenceAddress
import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry

open CnLaw CnLaw.Syntax CnLaw.LegalModel

edition_family for registered "fixture-edition-windows" titled "合成版本夹具" where
  enacted ("2000-01-01", 20000101)
  amended ("2003-03-29", 20030329)
  amended ("2004-03-14", 20040314)
  amended ("2018-03-11", 20180311)

namespace IndexShadow

-- The phrase keyword must not reserve ordinary Lean identifiers.
#guard (let collect := fun (x : Nat) => x + 1; collect 1) == 2

-- Neither author namespace owns the archive of the registered edition family.
private def articleSentenceIndex : CnLaw.LawSource.PrintedSentenceIndex := ⟨"fixture-edition-windows", []⟩
private def varied.articleSentenceIndex : CnLaw.LawSource.PrintedSentenceIndex := ⟨"fixture-edition-windows", []⟩

formalized_article archived retained_from .amended2004 where
  | S anchorClause source 4 "1"
    | NOUN "列明事项" =>
        model marker : String := "anchor" =>
          { explanation := "只核对地址。", value := .term marker }
    | PUNCT "。"
  | S varied source 4 "1" ({ conclusion := "档案定位", scopeNote := "测试", value := some qualities })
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
    | NOUN "另列事项" => model laterMarker : String := "later" => { explanation := "另有生效范围。", value := .term laterMarker }
    | PUNCT "。"

-- Default articles share one instrument-level evidence domain. Explicit input
-- is a separate declaration, even when the author chooses the same evidence.
formalized_article sibling retained_from .amended2004 where
  | S siblingClause source 9 "1"
    | NOUN "另一个条文" => model siblingMarker : String := "sibling" => { explanation := "同一法律。", value := .term siblingMarker }
    | PUNCT "。"

formalized_article explicitDomain retained_from .amended2018 in editionFamily with_windows articleEditionDefaults.windows where
  | S explicitClause source 10 "1"
    | NOUN "另一范围" => model explicitMarker : String := "explicit" => { explanation := "独立输入。", value := .term explicitMarker }
    | PUNCT "。"

-- Same-scope generated declarations must reference the one article index,
-- not regenerate an equivalent but independently evaluated index.
open Lean in
run_cmd do
  let some law1 := (← getConstInfo ``archived.preparedWindowLookup).value? | throwError "no article domain"
  let some law2 := (← getConstInfo ``sibling.preparedWindowLookup).value? | throwError "no sibling domain"
  let some distinct := (← getConstInfo ``explicitDomain.preparedWindowLookup).value? | throwError "no explicit domain"
  unless law1.isConstOf ``articlePreparedWindows && law2.isConstOf ``articlePreparedWindows &&
      !distinct.isConstOf ``articlePreparedWindows do
    throwError "default articles must share instrument evidence without aliasing explicit inputs"
  let some first := (← getConstInfo ``anchorClause.editionWindowIndex).value? | throwError "no first index"
  let some second := (← getConstInfo ``varied.editionWindowIndex).value? | throwError "no second index"
  let some scopedIndex := (← getConstInfo ``laterOnly.editionWindowIndex).value? | throwError "no scoped index"
  unless first.isConstOf ``archived.editionWindowIndex && second.isConstOf ``archived.editionWindowIndex do
    throwError "same-scope sentences do not share their article index"
  let args := scopedIndex.getAppArgs
  unless scopedIndex.isAppOf ``CnLaw.Edition.PreparedWindowLookup.windowIndex && args.size >= 2 &&
      args[args.size - 2]!.isConstOf ``archived.preparedWindowLookup do
    throwError "explicit source scope does not reuse prepared evidence"
  let some retained := (← getConstInfo ``archived.retainedEditions).value? | throwError "no retained editions"
  let some window := (← getConstInfo ``archived.retainedWindow).value? | throwError "no retained window"
  let some domain := (← getConstInfo ``varied.editionOrdinalDomain).value? | throwError "no ordinal domain"
  for value in [retained, window, domain, scopedIndex] do
    unless value.getUsedConstants.contains ``archived.preparedWindowLookup do
      throwError "a generated range or ordinal domain rebuilt evidence rather than referencing the shared domain"
  let some pointScope := (← getConstInfo ``varied.queryScope).value? | throwError "no query scope"
  let some pointReader := (← getConstInfo ``varied.queryAt).value? | throwError "no query reader"
  unless pointScope.getUsedConstants.contains ``varied.editionOrdinalDomain &&
      pointScope.getUsedConstants.contains ``archived.preparedWindowLookup &&
      pointReader.getUsedConstants.contains ``varied.queryScope do
    throwError "actual point reader does not reuse the selected source's indexed membership"
  let some treeValue := (← getConstInfo ``varied.retainedSyntax).value? | throwError "no retained syntax"
  unless treeValue.getUsedConstants.contains ``varied.editionOrdinalDomain do
    throwError "retained nodes do not share the sentence ordinal domain"
#guard varied.editionOrdinalDomain.ordinals.ordinal? .amended2004 == some 0
#guard varied.editionOrdinalDomain.ordinals.ordinal? .amended2018 == some 1
#guard varied.editionOrdinalDomain.ordinals.ordinal? .enacted2000 == none
-- String-backed edition keys must also reduce in trusted kernel proofs.
example : varied.editionOrdinalDomain.ordinals.ordinal? .amended2018 = some 1 := by decide
example : varied.editionOrdinalDomain.ordinals.ordinal? .enacted2000 = none := by decide
example : (archived.preparedWindowLookup.retainedWindow? [.amended2004, .amended2018]).isSome = true := by decide
example : archived.preparedWindowLookup.recordedFrom .amended2004 = [.amended2004, .amended2018] := by decide
example : (articlePreparedWindows.windowForReference? ⟨"another-law", "2018-03-11"⟩).isNone = true := by decide
example : (articlePreparedWindows.windowForReference? ⟨"fixture-edition-windows", "2018-03-11"⟩).isSome = true := by decide
#guard (siblingClause.queryAtDay 20040314).isSome
#guard (explicitClause.queryAtDay 20040314).isNone && (explicitClause.queryAtDay 20180311).isSome
#guard (laterOnly.queryAtDay 20040314).isNone
#guard (laterOnly.queryAtDay 20180311).isSome

#guard [Edition.amended2004, .amended2018].all fun edition =>
  (varied.readingAt edition).any (·.source.provision.paragraph == "1")

-- The stable identifier survives the change from a single nominal to a
-- coordination. Removing the dependency from the selected tree alone is invalid.
#guard (varied.modelAt .amended2004).any (·.expected == [⟨"aid"⟩])
#guard (varied.modelAt .amended2018).any (·.expected == [⟨"aid"⟩, ⟨"harmony"⟩])
#guard (varied.retainedSyntax .amended2004).join.any fun tree =>
  tree.layout.requiredAnchors == [⟨`aid, .nominal⟩] &&
  varied.aidAtNode tree == some (some ⟨"aid"⟩) && varied.harmonyAtNode tree == some none
#guard (varied.retainedSyntax .amended2018).join.any fun tree =>
  let changed : ClauseTree ReviewTypeBinding := tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.anchor.any (·.slot == `harmony) then node.withDependency .obj else node
  tree.layout.requiredAnchors == [⟨`aid, .coordination⟩, ⟨`harmony, .coordination⟩] &&
  varied.aidAtNode tree == some (some ⟨"aid"⟩) && varied.harmonyAtNode tree == some (some ⟨"harmony"⟩) &&
  (varied.aidAtNode changed).isNone && (varied.retainedSource.evaluate .amended2018 changed).isNone

-- The compiler-generated time query must choose the operative version before
-- selecting the actual native tree: fixed and varying models share the path.
#guard (varied.queryAtDay 20040313).isNone
#guard (varied.queryAtDay 20040314).any (fun q => q.value.expected == [⟨"aid"⟩])
#guard (varied.queryAtDay 20180310).any (fun q => q.value.expected == [⟨"aid"⟩])
#guard (varied.queryAtDay 20180311).any (fun q => q.value.expected == [⟨"aid"⟩, ⟨"harmony"⟩])
#guard (anchorClause.queryAtDay 20180311).isSome
#guard (varied.queryAtDay 20180311).any fun q =>
  (varied.queryAt .amended2018).any fun same => q.reading.source == same.reading.source
-- Instrument the actual generated reader through the same route used by queryAtDay.
private def generatedPointCount : IO Unit := do
  let calls ← IO.mkRef (0 : Nat)
  let read := fun e => do
    calls.modify (· + 1)
    pure ((varied.queryAt e).map (·.value.expected))
  let chosen ← varied.editionWindowIndex.queryAtM read 20180311
  unless chosen == (varied.queryAtDay 20180311).map (·.value.expected) &&
      (← calls.get) == 1 do throw (IO.userError "generated date reader invoked wrong number of times")
  let absent ← varied.editionWindowIndex.queryAtM read 20040313
  unless absent.isNone && (← calls.get) == 1 do throw (IO.userError "out of scope date evaluated a reader")
#eval generatedPointCount
end IndexShadow

namespace ReorderedModifiers

-- Synthetic readings on two registered test dates only. The text is fictional.
private def evidenceAt (e : Edition) : Option ConceptReading := do
  let ref ← editionFamily.reference? e
  let text := if e == .amended2004 then "平等团结互助和谐关系。" else "平等互助团结和谐关系。"
  pure { source := LawSource.SourceText.inEdition ref 4 "1" text
         methods := [.literal], conclusion := "测试换序", scopeNote := "隔离示例" }

private def plan : RetainedInterpretation Edition ReviewTypeBinding (List Terminology.TermId) where
  conclusion := "比较两版的词序。"
  scopeNote := "隔离示例"
  evaluate := fun e tree => do
    let reading ← evidenceAt e
    let [noun, _] := tree.children | none
    let [modifier, _] := noun.children | none
    let .phrase { linguistic := some (.lex .NOUN), .. } .adjunction := modifier.value | none
    return (ClauseTree.termEntries reading.source 0 modifier).2.map (·.term)

formalized_article reordered retained_from .amended2004 where
  | S qualities source 4 "1" plan
    | NOUN
      | NOUN .adjunction retained_from .amended2004 through .amended2004
        | ADJ "平等" export_term equal =>
            ClauseTree.word { explanation := "仅核对并列成分。", value := .term qualities.equal }
        | NOUN "团结" .conj export_term unity =>
            ClauseTree.word { explanation := "仅核对并列成分。", value := .term qualities.unity }
        | NOUN "互助" .conj export_term aid =>
            ClauseTree.word { explanation := "仅核对并列成分。", value := .term qualities.aid }
        | ADJ "和谐" .conj export_term harmony =>
            ClauseTree.word { explanation := "仅核对并列成分。", value := .term qualities.harmony }
      | NOUN .adjunction retained_from .amended2018
        | ADJ "平等" => use_term qualities.equal =>
            ClauseTree.word { explanation := "仅核对并列成分。", value := .term qualities.equal }
        | NOUN "互助" .conj => use_term qualities.aid =>
            ClauseTree.word { explanation := "仅核对并列成分。", value := .term qualities.aid }
        | NOUN "团结" .conj => use_term qualities.unity =>
            ClauseTree.word { explanation := "仅核对并列成分。", value := .term qualities.unity }
        | ADJ "和谐" .conj => use_term qualities.harmony =>
            ClauseTree.word { explanation := "仅核对并列成分。", value := .term qualities.harmony }
      | NOUN "关系"
    | PUNCT "。"

-- Compare the declared window, the selected tree and the independent test printing.
#guard reordered.retainedEditions == [.amended2004, .amended2018] &&
  (qualities.modelAt .amended2004).map (·.expected) ==
    some [qualities.equal, qualities.unity, qualities.aid, qualities.harmony] &&
  (qualities.modelAt .amended2018).map (·.expected) ==
    some [qualities.equal, qualities.aid, qualities.unity, qualities.harmony] &&
  (qualities.readingAt .amended2004).map (·.source.quotation) ==
    (evidenceAt .amended2004).map (·.source.quotation) &&
  (qualities.readingAt .amended2018).map (·.source.quotation) ==
    (evidenceAt .amended2018).map (·.source.quotation) &&
  (qualities.termOccurrencesAt .amended2004).all (·.declaresTerm) &&
  (qualities.termOccurrencesAt .amended2018).all (!·.declaresTerm)

end ReorderedModifiers

namespace QualifiedNominalWindows

open CnLaw.Objects in
formalized_article qualifiedArticle retained_from .amended2004 where
  | S qualifiedScope source 17 "1"
      ({ conclusion := "版次所列类别", scopeNote := "通用名词修饰模型",
         value := some (base.head, extension.map SourceNominalFrame.head) })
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

#guard (qualifiedScope.modelAt .amended2004).any (fun m => m.expected == (⟨"fixture.baseHead"⟩, none)) &&
  (qualifiedScope.modelAt .amended2018).any (fun m => m.expected == (⟨"fixture.baseHead"⟩, some ⟨"fixture.extraHead"⟩))
#guard (qualifiedScope.extension.queryAt .amended2004).isNone &&
  (qualifiedScope.extension.queryAt .amended2018).any (fun query =>
    (query.evaluate SourceNodeCase.selected).toOption.any (fun result =>
      result.model.expected.head == ⟨"fixture.extraHead"⟩ &&
      result.model.expected.qualifiers == [⟨"fixture.extraQualifier"⟩]))

#guard (qualifiedScope.retainedSyntax .amended2018).join.any fun original =>
  let changed : ClauseTree ReviewTypeBinding := original.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``qualifiedScope.extraQualifier then node.withDependency .obj else node
  changed.components.map (·.text) == original.components.map (·.text) &&
  (qualifiedScope.retainedSource.evaluate .amended2018 changed).isNone

end QualifiedNominalWindows

namespace PredicateWindows

open CnLaw.Objects in
formalized_article predicateArticle retained_from .amended2004 where
  | S predicateScope source 18 "1"
      ({ conclusion := "按版次选择谓词", scopeNote := "实际谓词和开放补足",
         value := some (later.map SourcePredicateFrame.predicate) })
    | NOUN "原有事项" => model existing : ObjectId := ⟨"fixture.existing"⟩ =>
        { explanation := "原有对象" }
    | VERB retained_from .amended2018 as later
      | VERB "需要" => model necessary : ObjectId := ⟨"fixture.necessary"⟩ =>
          { explanation := "支配补足语" }
      | VERB "办理" .xcomp => model action : ObjectId := ⟨"fixture.action"⟩ =>
          { explanation := "开放补足语" }
    | PUNCT "。"

#guard (predicateScope.later.queryAt .amended2004).isNone &&
  (predicateScope.later.queryAt .amended2018).any fun query =>
    (query.evaluate SourceNodeCase.selected).toOption.any fun result =>
      result.model.expected.predicate == some ⟨"fixture.necessary"⟩ &&
      (result.model.expected.singleBindingAt? .xcomp).bind (·.value) == some ⟨"fixture.action"⟩ &&
      Observation.predicateFirst result.model.expected
        (fun pair => if pair == (⟨"fixture.necessary"⟩, ⟨"fixture.action"⟩)
          then .established else .negated) == .established

#guard (predicateScope.retainedSyntax .amended2018).join.any fun original =>
  let changed : ClauseTree ReviewTypeBinding := original.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``predicateScope.action then node.withDependency .nsubj else node
  changed.components.map (·.text) == original.components.map (·.text) &&
  (predicateScope.retainedSource.evaluate .amended2018 changed).isNone

end PredicateWindows


namespace TypedNominalProjectionWindows
open CnLaw.Objects in
formalized_article projectedArticle retained_from .amended2004 where
  | S projectedScope source 919 "1"
      ({ conclusion := "版次实际属性", scopeNote := "类型化名词投影", value := some base })
    | NOUN as base : (PropertyAttribution ObjectId ObjectId)
      | NOUN "国家" .nmod => model owner : ObjectId := ⟨"fixture.projectedOwner"⟩ => { explanation := "实际主体。" }
      | NOUN "统一" => model propertyHead : ObjectId := ⟨"fixture.projectedAttribute"⟩ => { explanation := "实际属性。" }
    | NOUN retained_from .amended2018
      | NOUN "其他"
#guard [Edition.amended2004, .amended2018].all fun edition =>
  (projectedScope.modelAt edition).any (fun model => model.expected == ⟨⟨"fixture.projectedOwner"⟩, ⟨"fixture.projectedAttribute"⟩⟩)
end TypedNominalProjectionWindows
