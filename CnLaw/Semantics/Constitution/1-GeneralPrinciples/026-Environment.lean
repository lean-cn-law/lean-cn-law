import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 宪法总纲：环境保护与绿化

保护和改善共用两类环境对象；防治覆盖污染及其他公害。
组织、鼓励植树造林与保护林木并列，不由本条直接设立责任追究或采伐许可。
-/
namespace CnLaw.Semantics.Constitution.Environment
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article26
  retained_from .enacted1982
  where
  | S protectEnvironment source 26 "1"  -- AI 层级原文：句子｜国家保护和改善生活环境和生态环境，防治污染和其他公害。
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state =>
        { explanation := "环境职责的共同国家主体，不直接指定调查、管理或执法机关。" }
    | VERB as frames  -- AI 层级原文：动词短语｜保护和改善生活环境和生态环境，防治污染和其他公害
      | VERB model protection : NKind := .duty  -- AI 层级原文：动词短语｜保护和改善生活环境和生态环境
        , { description := "保护、改善均作用于两类环境；查询某项职责无需同时证明两种动作或两种环境。" }
        | VERB  -- AI 层级原文：动词短语｜保护和改善
          | VERB "保护" =>
              model protect : ObjectId := ⟨"cn.constitution.art26.protect"⟩ =>
                { explanation := "保护两类环境。" }
          | CCONJ "和"
          | VERB "改善" .conj =>
              model improve : ObjectId := ⟨"cn.constitution.art26.improve"⟩ =>
                { explanation := "改善两类环境，不必与保护同时为一个行动。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜生活环境和生态环境
          | NOUN export_term livingEnvironmentTerm  -- AI 层级原文：名词短语｜生活环境
            | NOUN "生活" .compound =>
                model livingScope : ObjectId := ⟨"cn.constitution.art26.livingScope"⟩ =>
                  { explanation := "限定生活环境，不当作生态环境的同义词。" }
            | NOUN "环境" =>
                model livingEnvironment : ObjectId := ⟨"cn.constitution.art26.livingEnvironment"⟩ =>
                  { explanation := "保护及改善的生活环境对象。" }
          | CCONJ "和"
          | NOUN .conj export_term ecologicalEnvironmentTerm  -- AI 层级原文：名词短语｜生态环境
            | NOUN "生态" .compound =>
                model ecologicalScope : ObjectId := ⟨"cn.constitution.art26.ecologicalScope"⟩ =>
                  { explanation := "生态环境的限定，与生活环境并列。" }
            | NOUN "环境" =>
                model ecologicalEnvironment : ObjectId := ⟨"cn.constitution.art26.ecologicalEnvironment"⟩ =>
                  { explanation := "保护及改善的生态环境对象。" }
      | PUNCT "，"
      | VERB .conj model abatement : NKind := .duty  -- AI 层级原文：动词短语｜防治污染和其他公害
        , { description := "预防和治理均涵盖污染与其他经核证的公害；不得把缺证的事项记成未发生。" }
        | VERB  -- AI 层级原文：动词短语｜防治
          | VERB "防" =>
              model prevent : ObjectId := ⟨"cn.constitution.art26.prevent"⟩ =>
                { explanation := "防治中的预防行动。" }
          | VERB "治" .conj =>
              model remedy : ObjectId := ⟨"cn.constitution.art26.remedy"⟩ =>
                { explanation := "防治中的治理行动。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜污染和其他公害
          | NOUN "污染" export_term pollutionTerm =>
              model pollution : ObjectId := ⟨"cn.constitution.art26.pollution"⟩ =>
                { explanation := "防治对象之一。" }
          | CCONJ "和", { explanation := "两项均受防治支配，其他只限定公害。" }
          | NOUN .conj  -- AI 层级原文：名词短语｜其他公害
            | ADJ "其他" .amod =>
                model openHazard : ObjectId := ⟨"cn.constitution.art26.openHazard"⟩ =>
                  { explanation := "污染之外另列一个开放公害类。" }
            | NOUN "公害" =>
                model otherHazard : ObjectId := ⟨"cn.constitution.art26.otherHazard"⟩ =>
                  { explanation := "其他公害的开放类别，须逐案核证。" }
      , { description := "两组职责的动作和对象分别组合；不推断某项法定许可、处罚或治理结果。" }
    | PUNCT "。"

  | S forests source 26 "2"  -- AI 层级原文：句子｜国家组织和鼓励植树造林，保护林木。
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state => { explanation := "组织、鼓励与保护的共同国家主体。" }
    | VERB  -- AI 层级原文：动词短语｜组织和鼓励植树造林，保护林木
      | VERB as plantingFrames model planting : NKind := .duty  -- AI 层级原文：动词短语｜组织和鼓励植树造林
        | VERB  -- AI 层级原文：动词短语｜组织和鼓励
          | VERB "组织" =>
              model organizePlanting : ObjectId := ⟨"cn.constitution.art26.organizePlanting"⟩ =>
                { explanation := "组织植树造林，与鼓励分开。" }
          | CCONJ "和"
          | VERB "鼓励" .conj =>
              model encouragePlanting : ObjectId := ⟨"cn.constitution.art26.encouragePlanting"⟩ =>
                { explanation := "鼓励不等于授予个案补贴。" }
        | VERB .xcomp model plantingTrees : ObjectId := ⟨"cn.constitution.art26.plantingTrees"⟩
          -- AI 层级原文：动词短语｜植树造林
          | VERB  -- AI 层级原文：动词短语｜植树
            | VERB "植" =>
                model plant : ObjectId := ⟨"cn.constitution.art26.plant"⟩ =>
                  { explanation := "具体植树活动，不把树已经成林当成先决条件。" }
            | NOUN "树" .obj =>
                model plantedTree : ObjectId := ⟨"cn.constitution.art26.plantedTree"⟩ =>
                  { explanation := "植的直接对象，和后项成林目标分开。" }
          | VERB .conj  -- AI 层级原文：动词短语｜造林
            | VERB "造" =>
                model afforest : ObjectId := ⟨"cn.constitution.art26.afforest"⟩ =>
                  { explanation := "指造林活动，不要求先后顺序，不与保育现有林木等同。" }
            | NOUN "林" .obj =>
                model forest : ObjectId := ⟨"cn.constitution.art26.forest"⟩ =>
                  { explanation := "造林的内在对象，与完整植树造林活动及现有林木的保育对象分别。" }
          , { description := "组织或鼓励的完整植树造林活动。" }
        , { description := "组织和鼓励共同作用于植树造林，不在这里设定实际批准或给付。" }
      | PUNCT "，"
      | VERB .conj as conservationFrame model conservation : NKind := .duty  -- AI 层级原文：动词短语｜保护林木
        , { description := "保护林木另为一项职责，不以已开展植树造林为前提。" }
        | VERB "保护" =>
            model protectTrees : ObjectId := ⟨"cn.constitution.art26.protectTrees"⟩ =>
              { explanation := "保护林木与植树造林各为一道规范。" }
        | NOUN "林木" .obj =>
            model trees : ObjectId := ⟨"cn.constitution.art26.trees"⟩ =>
              { explanation := "保育的特定对象；不推断个案采伐权。" }
      , { description := "保护林木不以前两项植树造林的证据为前提。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.Environment

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Kernel.Syntax.Query.SourceQueries.PredicateCases
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«026-Environment»

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Semantics.Constitution CnLaw.Objects
open CnLaw.Semantics.Constitution.Environment

private def sentences := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article26] article26).getD []
#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 6

#guard protectEnvironment.protection == .duty && protectEnvironment.abatement == .duty
#guard forests.planting == .duty && forests.conservation == .duty

-- Test-side projection of the original typed legal result, not a new author
-- model. The existing native predicate/member evaluator supplies each actual
-- action, shared actor, target and qualified nominal occurrence.
private def sourceRows26 (scope : FactStatus) (actor : ObjectId)
    (classify : ObjectId → FactStatus) (action : ObjectId → ObjectId → FactStatus)
    (qualifier : ObjectId → ObjectId → FactStatus := fun _ _ => .established) :
    Option (List (NKind × ObjectId × ObjectId × FactStatus)) := do
  let evidence : PredicateMemberCase :=
    ⟨actor, .dependency .obj,
      fun frame member => match frame.predicate, member.value with
        | some verb, some target =>
          (classify target).and ((action verb target).and
            (Observation.predicateMemberQualifications frame member
              (fun _ object facet => if object == facet then .established else qualifier object facet)))
        | _, _ => .undetermined,
      some scope⟩
  let reports ← (protectEnvironment.frames.query.evaluate evidence).toOption
  let rows ← reports.mapM fun (frame, members) => do
    let verb ← frame.predicate
    let [modality] := frame.scopedModalities.map (·.value) | none
    members.mapM fun member => do
      let target ← member.member.value
      return (modality, verb, target, member.status)
  return rows.flatten

private def eligibleRows (action target : ObjectId) (status : FactStatus) :=
  (sourceRows26 .established protectEnvironment.state
    (fun id => if id == target then .established else .negated)
    (fun function object => if function == action && object == target then status else .negated)).map
      (List.filter (fun row => row.2.2.2 != .negated))

private def classifiedRows26 (scope : FactStatus) (actor entity : ObjectId)
    (classify : ObjectId → ObjectId → FactStatus)
    (act qualify : ObjectId → ObjectId → ObjectId → FactStatus) :=
  sourceRows26 scope actor (classify entity) (act entity) (qualify entity)

-- Existential *selection* of an actual action/target pair, not collective
-- fulfillment. The checks below retain all independent duty rows; a positive
-- result for one pair cannot establish another mandatory action.
private def selectPair26 (scope : FactStatus)
    (firstAction secondAction firstTarget secondTarget : ObjectId)
    (a b x y : FactStatus) : Option FactStatus :=
  (sourceRows26 scope protectEnvironment.state
    (fun key => if key == firstTarget then x else if key == secondTarget then y else .negated)
    (fun key _ => if key == firstAction then a else if key == secondAction then b else .negated)).map
      (fun rows => FactStatus.any (rows.map (·.2.2.2)))

private def selectProtection26 := selectPair26 .established
  protectEnvironment.protect protectEnvironment.improve
  protectEnvironment.livingEnvironment protectEnvironment.ecologicalEnvironment
private def selectAbatement26 := selectPair26 .established
  protectEnvironment.prevent protectEnvironment.remedy
  protectEnvironment.pollution protectEnvironment.otherHazard

#guard selectProtection26 .negated .established .established .negated == some .established
#guard selectProtection26 .established .negated .negated .established == some .established
#guard selectProtection26 .established .negated .negated .undetermined == some .undetermined
#guard selectAbatement26 .negated .established .negated .established == some .established
#guard selectAbatement26 .established .negated .negated .undetermined == some .undetermined

#guard
  protectEnvironment.frames.map (fun frame =>
    (frame.argumentAt? .obj).map (fun argument =>
      argument.nominalFrames.map fun member => (member.head,member.qualifiers))) ==
  [some [(protectEnvironment.livingEnvironment,[protectEnvironment.livingScope]),
         (protectEnvironment.ecologicalEnvironment,[protectEnvironment.ecologicalScope])],
   some [(protectEnvironment.livingEnvironment,[protectEnvironment.livingScope]),
         (protectEnvironment.ecologicalEnvironment,[protectEnvironment.ecologicalScope])],
   some [(protectEnvironment.pollution,[]),(protectEnvironment.otherHazard,[protectEnvironment.openHazard])],
   some [(protectEnvironment.pollution,[]),(protectEnvironment.otherHazard,[protectEnvironment.openHazard])]]

#guard protectEnvironment.frames.map (·.predicate) ==
  [some protectEnvironment.protect, some protectEnvironment.improve,
    some protectEnvironment.prevent, some protectEnvironment.remedy]
#guard protectEnvironment.frames.all fun frame =>
  frame.subjectBinding?.bind (·.value) == some protectEnvironment.state &&
    frame.scopedModalities.map (·.value) == [.duty]
#guard protectEnvironment.frames.map (fun frame => frame.membersAt? .obj) ==
  [some [protectEnvironment.livingEnvironment, protectEnvironment.ecologicalEnvironment],
   some [protectEnvironment.livingEnvironment, protectEnvironment.ecologicalEnvironment],
   some [protectEnvironment.pollution, protectEnvironment.otherHazard],
   some [protectEnvironment.pollution, protectEnvironment.otherHazard]]
#guard
  let actual := protectEnvironment.frames
  match actual with
  | [a,b,c,d] =>
    a.headSource != b.headSource && c.headSource != d.headSource &&
    (a.argumentAt? .obj).map (·.source) == (b.argumentAt? .obj).map (·.source) &&
    (c.argumentAt? .obj).map (·.source) == (d.argumentAt? .obj).map (·.source) &&
    (a.argumentAt? .obj).map (·.source) != (c.argumentAt? .obj).map (·.source)
  | _ => false

#guard [protectEnvironment.protect, protectEnvironment.improve].all fun action =>
  [protectEnvironment.livingEnvironment, protectEnvironment.ecologicalEnvironment].all fun target =>
    eligibleRows action target .established == some [(.duty, action, target, .established)]
#guard [protectEnvironment.prevent, protectEnvironment.remedy].all fun action =>
  [protectEnvironment.pollution, protectEnvironment.otherHazard].all fun target =>
    eligibleRows action target .undetermined == some [(.duty, action, target, .undetermined)]
#guard eligibleRows protectEnvironment.remedy protectEnvironment.livingEnvironment .established == some []

-- Test observation on the actual complete complement and the independent
-- nominal protection subject. Both use the same case evaluator; no author
-- tuple or inferred inner leaf is substituted as the whole activity.
private def forestRows26 (scope : FactStatus) (actor : ObjectId)
    (classify : ObjectId → FactStatus) (act : ObjectId → ObjectId → FactStatus) :
    Option (List (NKind × ObjectId × ObjectId × FactStatus)) := do
  let facts := fun selector => PredicateMemberCase.mk actor selector
    (fun frame member => match frame.predicate, member.value with
      | some action, some target => (classify target).and (act action target)
      | _, _ => .undetermined) (some scope)
  let planting ← (forests.plantingFrames.query.evaluate (facts (.dependency .xcomp))).toOption
  let conservation ← (forests.conservationFrame.query.evaluate (facts (.dependency .obj))).toOption
  let rows ← (planting ++ conservation).mapM fun (frame,members) => do
    let action ← frame.predicate
    let [modality] := frame.scopedModalities.map (·.value) | none
    members.mapM fun member => do
      let target ← member.member.value
      return (modality,action,target,member.status)
  return rows.flatten

private def selectPlanting26 (organize encourage target : FactStatus) : Option FactStatus :=
  (forestRows26 .established forests.state
    (fun key => if key == forests.plantingTrees then target else .negated)
    (fun key _ => if key == forests.organizePlanting then organize
      else if key == forests.encouragePlanting then encourage else .negated)).map
      (fun rows => FactStatus.any (rows.map (·.2.2.2)))

#guard selectPlanting26 .negated .established .established == some .established
#guard selectPlanting26 .established .negated .negated == some .negated
#guard (forestRows26 .established forests.state
  (fun key => if key == forests.trees then .established else .negated)
  (fun key _ => if key == forests.protectTrees then .established else .negated)).map
    (fun rows => FactStatus.any (rows.map (·.2.2.2))) == some .established

#guard forests.plantingFrames.map (·.predicate) == [some forests.organizePlanting,some forests.encouragePlanting] &&
  forests.plantingFrames.all (fun frame =>
    frame.subjectBinding?.bind (·.value) == some forests.state &&
    frame.scopedModalities.map (·.value) == [.duty] &&
    (frame.membersFor? (.dependency .xcomp)).any (fun members =>
      members.map (·.value) == [some forests.plantingTrees] &&
      members.map (·.source) == (frame.clauseAt? .xcomp).toList)) &&
  forests.conservationFrame.membersAt? .obj == some [forests.trees]

-- Real inner predicate/argument structure is also observable directly at
-- that whole complement source; it is not the activity's identity.
#guard
  let q := forests.plantingFrames.query
  q.value.head?.any fun frame =>
    (frame.clauseAt? .xcomp).any fun address =>
      (q.tree.predicateExtentFrames? address true).any fun content =>
        content.map (·.predicate) == [some forests.plant,some forests.afforest] &&
        content.map (fun inner => inner.membersAt? .obj) ==
          [some [forests.plantedTree],some [forests.forest]] &&
        forests.plantingTrees != forests.forest

#guard (forestRows26 .established forests.state (fun _ => .established) (fun action _ =>
  if action == forests.protectTrees then .established else .negated)) ==
  some [(.duty, forests.organizePlanting, forests.plantingTrees, .negated),
   (.duty, forests.encouragePlanting, forests.plantingTrees, .negated),
   (.duty, forests.protectTrees, forests.trees, .established)]
#guard ["生活环境", "生态环境", "污染"].all fun word =>
  protectEnvironment.termEntries.get.any (fun e => e.declaresTerm && e.spelling == word)

private def testedEnvironment : ObjectId := ⟨"case.environment"⟩
private def inquiryOn (entity : ObjectId) (knownNature : FactStatus) :=
  classifiedRows26 .established protectEnvironment.state testedEnvironment
    (fun id category => if id == entity && category == protectEnvironment.ecologicalEnvironment
      then .established else .negated)
    (fun id action category => if id == testedEnvironment && action == protectEnvironment.improve &&
      category == protectEnvironment.ecologicalEnvironment then .established else .negated)
    (fun id category facet => if id == entity && category == protectEnvironment.ecologicalEnvironment &&
      facet == protectEnvironment.ecologicalScope then knownNature else .negated)

#guard (inquiryOn testedEnvironment .established).map (List.filter (·.2.2.2 == .established))
  == some [(.duty, protectEnvironment.improve, protectEnvironment.ecologicalEnvironment, .established)]
#guard (inquiryOn testedEnvironment .undetermined).map (List.filter (·.2.2.2 == .undetermined))
  == some [(.duty, protectEnvironment.improve, protectEnvironment.ecologicalEnvironment, .undetermined)]
#guard (inquiryOn forests.plantedTree .established).any (fun rows => rows.length == 8 && rows.all (·.2.2.2 == .negated))

#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article26] article26 (fun site index =>
  (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.childSpellings index).any fun groups =>
    index.text == site.source.quotation &&
      (if site.source.provision.paragraph == "1" then
        groups.contains ["保护和改善", "生活环境和生态环境"] &&
        groups.contains ["防治", "污染和其他公害"] &&
        groups.contains ["污染", "和", "其他公害"]
      else
        groups.contains ["组织和鼓励植树造林", "，", "保护林木"] &&
        groups.contains ["组织和鼓励", "植树造林"] &&
        groups.contains ["植树", "造林"] && groups.contains ["保护", "林木"])
)).isSome

open protectEnvironment in
#guard (sourceRows26 .established ⟨"other"⟩ (fun _ => .established)
    (fun _ _ => .established)).any (fun rows => rows.length == 8 && rows.all (·.2.2.2 == .negated))

open protectEnvironment in
#guard
  let rows := classifiedRows26 .established state testedEnvironment
    (fun _ _ => .established)
    (fun _ act category => if act == prevent && category == otherHazard then .established else .negated)
    (fun _ category facet => if category == otherHazard && facet == openHazard then
      .undetermined else .established)
  rows.map (List.filter (·.2.2.2 != .negated)) == some [(.duty, prevent, otherHazard, .undetermined)]

open protectEnvironment in
#guard
  let rows := classifiedRows26 .established state testedEnvironment
    (fun _ _ => .established)
    (fun _ act _ => if act == prevent then .established else .negated)
    (fun _ _ _ => .undetermined)
  rows.map (List.filter (·.2.2.2 != .negated)) ==
    some [(.duty, prevent, pollution, .established), (.duty, prevent, otherHazard, .undetermined)]

open forests in
#guard
  let rows := forestRows26 .established state (fun _ => .established) (fun act target =>
    if act == organizePlanting && target == plantingTrees then .established
    else if act == encouragePlanting && target == plantingTrees then .undetermined
    else if act == protectTrees && target == plantingTrees then .established else .negated)
  rows == some [(.duty, organizePlanting, plantingTrees, .established),
           (.duty, encouragePlanting, plantingTrees, .undetermined),
           (.duty, protectTrees, trees, .negated)] &&
    (forestRows26 .established ⟨"other"⟩ (fun _ => .established)
      (fun _ _ => .established)).any (fun rows => rows.length == 3 && rows.all (·.2.2.2 == .negated))
-- The second duty has its own object. The two planting actions are
-- outside its evidence scope even though both duties share a subject.
#guard forests.conservationFrame.membersAt? .obj == some [forests.trees] &&
  (forests.conservationFrame.membersFor? (.dependency .xcomp)).isNone &&
  forests.plantingFrames.all (fun frame => (frame.membersAt? .obj).isNone)
#guard [FactStatus.established, .negated, .undetermined].all fun observed =>
  (forestRows26 .established forests.state
    (fun key => if key == forests.trees then observed else .negated)
    (fun key _ => if key == forests.protectTrees then .established else .negated)) ==
    some [(.duty,forests.organizePlanting,forests.plantingTrees,.negated),
          (.duty,forests.encouragePlanting,forests.plantingTrees,.negated),
          (.duty,forests.protectTrees,forests.trees,observed)]
#guard (forestRows26 .established forests.state
  (fun key => if key == forests.plantingTrees then .established else .negated)
  (fun key _ => if key == forests.protectTrees then .established else .negated)).any
    (fun rows => rows.length == 3 && rows.all (·.2.2.2 == .negated))
#guard [FactStatus.negated,.undetermined].all fun scope =>
  (sourceRows26 scope protectEnvironment.state (fun _ => .established)
    (fun _ _ => .established)).any (fun rows => rows.length == 8 && rows.all (·.2.2.2 == scope))

#guard
  let q := protectEnvironment.frames.query
  let changed : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := q.tree.fold fun label children =>
    let node : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``protectEnvironment.openHazard then node.withDependency .obj else node
  q.tree.components.map (·.text) == changed.components.map (·.text) &&
    ({ q with originCertificate := none, tree := changed }.evaluate
      (PredicateMemberCase.mk protectEnvironment.state (.dependency .obj)
        (fun _ _ => .established) (some .established))).toOption.isNone

CNLAW-END-TESTS -/
