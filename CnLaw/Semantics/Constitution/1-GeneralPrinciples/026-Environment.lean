import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions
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
  | S protectEnvironment source 26 "1"
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state =>
        { explanation := "环境职责的共同国家主体，不直接指定调查、管理或执法机关。" }
    | VERB as frames
      | VERB model protection : NKind := .duty
        , { description := "保护、改善均作用于两类环境；查询某项职责无需同时证明两种动作或两种环境。" }
        | VERB
          | VERB "保护" =>
              model protect : ObjectId := ⟨"cn.constitution.art26.protect"⟩ =>
                { explanation := "保护两类环境。" }
          | CCONJ "和"
          | VERB "改善" .conj =>
              model improve : ObjectId := ⟨"cn.constitution.art26.improve"⟩ =>
                { explanation := "改善两类环境，不必与保护同时为一个行动。" }
        | NOUN .obj
          | NOUN export_term livingEnvironmentTerm
            | NOUN "生活" .compound =>
                model livingScope : ObjectId := ⟨"cn.constitution.art26.livingScope"⟩ =>
                  { explanation := "限定生活环境，不当作生态环境的同义词。" }
            | NOUN "环境" =>
                model livingEnvironment : ObjectId := ⟨"cn.constitution.art26.livingEnvironment"⟩
          | CCONJ "和"
          | NOUN .conj export_term ecologicalEnvironmentTerm
            | NOUN "生态" .compound =>
                model ecologicalScope : ObjectId := ⟨"cn.constitution.art26.ecologicalScope"⟩ =>
                  { explanation := "生态环境的限定，与生活环境并列。" }
            | NOUN "环境" =>
                model ecologicalEnvironment : ObjectId := ⟨"cn.constitution.art26.ecologicalEnvironment"⟩
      | PUNCT "，"
      | VERB .conj model abatement : NKind := .duty
        , { description := "预防和治理均涵盖污染与其他经核证的公害；不得把缺证的事项记成未发生。" }
        | VERB
          | VERB "防" =>
              model prevent : ObjectId := ⟨"cn.constitution.art26.prevent"⟩ =>
                { explanation := "防治中的预防行动。" }
          | VERB "治" .conj =>
              model remedy : ObjectId := ⟨"cn.constitution.art26.remedy"⟩ =>
                { explanation := "防治中的治理行动。" }
        | NOUN .obj
          | NOUN "污染" export_term pollutionTerm =>
              model pollution : ObjectId := ⟨"cn.constitution.art26.pollution"⟩ =>
                { explanation := "防治对象之一。" }
          | CCONJ "和", { explanation := "两项均受防治支配，其他只限定公害。" }
          | NOUN .conj
            | ADJ "其他" .amod =>
                model openHazard : ObjectId := ⟨"cn.constitution.art26.openHazard"⟩ =>
                  { explanation := "污染之外另列一个开放公害类。" }
            | NOUN "公害" =>
                model otherHazard : ObjectId := ⟨"cn.constitution.art26.otherHazard"⟩ =>
                  { explanation := "其他公害的开放类别，须逐案核证。" }
      , { description := "两组职责的动作和对象分别组合；不推断某项法定许可、处罚或治理结果。" }
    | PUNCT "。"

  | S forests source 26 "2"
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state => { explanation := "组织、鼓励与保护的共同国家主体。" }
    | VERB
      | VERB as plantingFrames model planting : NKind := .duty
        | VERB
          | VERB "组织" =>
              model organizePlanting : ObjectId := ⟨"cn.constitution.art26.organizePlanting"⟩ =>
                { explanation := "组织植树造林，与鼓励分开。" }
          | CCONJ "和"
          | VERB "鼓励" .conj =>
              model encouragePlanting : ObjectId := ⟨"cn.constitution.art26.encouragePlanting"⟩ =>
                { explanation := "鼓励不等于授予个案补贴。" }
        | VERB .xcomp model plantingTrees : ObjectId := ⟨"cn.constitution.art26.plantingTrees"⟩
          | VERB
            | VERB "植" =>
                model plant : ObjectId := ⟨"cn.constitution.art26.plant"⟩ =>
                  { explanation := "具体植树活动，不把树已经成林当成先决条件。" }
            | NOUN "树" .obj =>
                model plantedTree : ObjectId := ⟨"cn.constitution.art26.plantedTree"⟩ =>
                  { explanation := "植的直接对象，和后项成林目标分开。" }
          | VERB .conj
            | VERB "造" =>
                model afforest : ObjectId := ⟨"cn.constitution.art26.afforest"⟩ =>
                  { explanation := "指造林活动，不要求先后顺序，不与保育现有林木等同。" }
            | NOUN "林" .obj =>
                model forest : ObjectId := ⟨"cn.constitution.art26.forest"⟩ =>
                  { explanation := "造林的内在对象，与完整植树造林活动及现有林木的保育对象分别。" }
          , { description := "组织或鼓励的完整植树造林活动。" }
        , { description := "组织和鼓励共同作用于植树造林，不在这里设定实际批准或给付。" }
      | PUNCT "，"
      | VERB .conj as conservationFrame model conservation : NKind := .duty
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
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«026-Environment»
import CnLaw.Semantics.Constitution.Tests.Semantics.InstitutionEvidence
import CnLaw.Kernel.Syntax.Compiler.StaticRoster
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»

open CnLaw.Semantics.Constitution.Tests.Sources

namespace CheckSelected26
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.Semantics.Constitution
open Tests.InstitutionEvidence Environment
private def inputsWithoutFirstSource := [GeneralPrinciple.article1,EthnicRelations.article4,Environment.article26]
private def inputs : List (Article Edition Label Bindings) := registered_articles%
private def registry26 := (HistoricalCorpus.registryFor inputs).toOption

#guard HistoricalCorpus.supportedEditions.all fun e => (show Option Bool from do
  let complete ← registry26
  let missing ← (HistoricalCorpus.registryFor inputsWithoutFirstSource).toOption
  let available ← (complete.atEdition (article26.key `protectEnvironment) e).toOption
  let absent ← (missing.atEdition (article26.key `protectEnvironment) e).toOption
  let actor ← (query available `protectEnvironment.state).toOption
  let unavailable ← (query absent `protectEnvironment.state).toOption
  return actor.cursor.objectId.toOption == some ⟨"cn-prc"⟩ &&
    unavailable.cursor.objectId.toOption.isNone &&
    available.record.site == absent.record.site).getD false

private def sentences := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article26] article26).getD []
#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 6

private structure Entry where
  subject : ObjectId
  kind : NKind
  act : ObjectId
  verb : Nat
  obj : Nat
  items : List (ObjectId × List ObjectId)

private def envRows {db : Registry Edition} {k : ProvisionId} (s : Selected db k) : Option (List Entry) :=
  [`protectEnvironment.protect,`protectEnvironment.improve,
   `protectEnvironment.prevent,`protectEnvironment.remedy].mapM fun key => do
    let p ← (← loc s key).predication.toOption
    let items ← (← p.targets.toOption).mapM fun t => do
      let parts ← t.member.children
      let facets ← (parts.filter fun c => c.node.row.grammar.dependency == some .compound ||
        c.node.row.grammar.dependency == some .amod).mapM idAt
      guard (!parts.any (·.node.row.grammar.dependency == some .obj))
      return (← idAt t.member,facets)
    return ⟨← idAt p.subject,← p.modality,← idAt p.predicate,p.predicate.id,p.object.id,items⟩

private def environmentAt (e : Edition) := do
  let db ← registry26
  envRows (← (db.atEdition (article26.key `protectEnvironment) e).toOption)

private def forestAt (e : Edition) : Option (List Entry × List (ObjectId × ObjectId)) := do
  let db ← registry26
  let s ← (db.atEdition (article26.key `forests) e).toOption
  let planting ← loc s `forests.plantingFrames
  let [verbs,activity] ← planting.children | none
  guard (activity.node.row.grammar.dependency == some .xcomp && (planting.role .obj).isNone &&
    (← loc s `forests.plantingTrees).id == activity.id)
  let work ← activity.identity
  let [a,b] ← activity.children | none
  let inner ← [a,b].mapM fun clause => do
    let [verb,item] ← clause.children | none
    guard ((← clause.role .obj).id == item.id)
    return (← idAt verb,← idAt item)
  let p ← (← loc s `forests.protectTrees).predication.toOption
  guard (((← loc s `forests.conservationFrame).role .xcomp).isNone)
  let mut rows := []
  for v in (← verbs.coordination).members do
    let subject ← (← loc s `forests).role .nsubj
    guard (subject.id == p.subject.id)
    rows := rows ++ [Entry.mk (← idAt subject) (← planting.modality) (← idAt v) v.id activity.id [(work,[])]]
  return (rows ++ [⟨← idAt p.subject,← p.modality,← idAt p.predicate,p.predicate.id,p.object.id,
    [(← idAt p.object,[])]⟩],inner)

#guard HistoricalCorpus.supportedEditions.all fun e => (environmentAt e).any fun rows =>
  rows.map (·.kind) == [.duty,.duty,.duty,.duty]
#guard HistoricalCorpus.supportedEditions.all fun e => (forestAt e).any fun r =>
  r.1.map (·.kind) == [.duty,.duty,.duty]

private def evaluateRows (rows : List Entry) (scope : FactStatus) (actor : ObjectId)
    (classify : ObjectId → FactStatus) (act qualify : ObjectId → ObjectId → FactStatus) :=
  rows.flatMap fun r => r.items.map fun (target,facets) =>
    (r.kind,r.act,target,FactStatus.all [scope,FactStatus.ofBool (r.subject == actor),
      classify target,act r.act target,FactStatus.all (facets.map (qualify target))])
private def sourceRows26 (scope : FactStatus) (actor : ObjectId)
    (classify : ObjectId → FactStatus) (action : ObjectId → ObjectId → FactStatus)
    (qualifier : ObjectId → ObjectId → FactStatus := fun _ _ => .established) :
    Option (List (NKind × ObjectId × ObjectId × FactStatus)) := do

  return evaluateRows (← environmentAt .amended2018) scope actor classify action qualifier
private def eligibleRows (action target : ObjectId) (status : FactStatus) :=
  (sourceRows26 .established (⟨"cn-prc"⟩ : ObjectId)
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
  (sourceRows26 scope (⟨"cn-prc"⟩ : ObjectId)
    (fun key => if key == firstTarget then x else if key == secondTarget then y else .negated)
    (fun key _ => if key == firstAction then a else if key == secondAction then b else .negated)).map
      (fun rows => FactStatus.any (rows.map (·.2.2.2)))

private def selectProtection26 := selectPair26 .established
  (⟨"cn.constitution.art26.protect"⟩ : ObjectId) (⟨"cn.constitution.art26.improve"⟩ : ObjectId)
  (⟨"cn.constitution.art26.livingEnvironment"⟩ : ObjectId) (⟨"cn.constitution.art26.ecologicalEnvironment"⟩ : ObjectId)
private def selectAbatement26 := selectPair26 .established
  (⟨"cn.constitution.art26.prevent"⟩ : ObjectId) (⟨"cn.constitution.art26.remedy"⟩ : ObjectId)
  (⟨"cn.constitution.art26.pollution"⟩ : ObjectId) (⟨"cn.constitution.art26.otherHazard"⟩ : ObjectId)

#guard selectProtection26 .negated .established .established .negated == some .established
#guard selectProtection26 .established .negated .negated .established == some .established
#guard selectProtection26 .established .negated .negated .undetermined == some .undetermined
#guard selectAbatement26 .negated .established .negated .established == some .established
#guard selectAbatement26 .established .negated .negated .undetermined == some .undetermined

#guard HistoricalCorpus.supportedEditions.all fun e => (environmentAt e).any fun rows =>
  rows.map (fun r => some r.items) ==
  [some [((⟨"cn.constitution.art26.livingEnvironment"⟩ : ObjectId),[(⟨"cn.constitution.art26.livingScope"⟩ : ObjectId)]),
         ((⟨"cn.constitution.art26.ecologicalEnvironment"⟩ : ObjectId),[(⟨"cn.constitution.art26.ecologicalScope"⟩ : ObjectId)])],
   some [((⟨"cn.constitution.art26.livingEnvironment"⟩ : ObjectId),[(⟨"cn.constitution.art26.livingScope"⟩ : ObjectId)]),
         ((⟨"cn.constitution.art26.ecologicalEnvironment"⟩ : ObjectId),[(⟨"cn.constitution.art26.ecologicalScope"⟩ : ObjectId)])],
   some [((⟨"cn.constitution.art26.pollution"⟩ : ObjectId),[]),((⟨"cn.constitution.art26.otherHazard"⟩ : ObjectId),[(⟨"cn.constitution.art26.openHazard"⟩ : ObjectId)])],
   some [((⟨"cn.constitution.art26.pollution"⟩ : ObjectId),[]),((⟨"cn.constitution.art26.otherHazard"⟩ : ObjectId),[(⟨"cn.constitution.art26.openHazard"⟩ : ObjectId)])]]

#guard (environmentAt .amended2018).any fun rows => rows.map (fun r => some r.act) ==
  [some (⟨"cn.constitution.art26.protect"⟩ : ObjectId), some (⟨"cn.constitution.art26.improve"⟩ : ObjectId),
    some (⟨"cn.constitution.art26.prevent"⟩ : ObjectId), some (⟨"cn.constitution.art26.remedy"⟩ : ObjectId)]

#guard (environmentAt .amended2018).any fun rows => rows.all fun r =>
  r.subject == (⟨"cn-prc"⟩ : ObjectId) && r.kind == .duty
#guard (environmentAt .amended2018).any fun rows => rows.map (fun r => some (r.items.map (·.1))) ==
  [some [(⟨"cn.constitution.art26.livingEnvironment"⟩ : ObjectId),
    (⟨"cn.constitution.art26.ecologicalEnvironment"⟩ : ObjectId)],
   some [(⟨"cn.constitution.art26.livingEnvironment"⟩ : ObjectId),
     (⟨"cn.constitution.art26.ecologicalEnvironment"⟩ : ObjectId)],
   some [(⟨"cn.constitution.art26.pollution"⟩ : ObjectId), (⟨"cn.constitution.art26.otherHazard"⟩ : ObjectId)],
   some [(⟨"cn.constitution.art26.pollution"⟩ : ObjectId), (⟨"cn.constitution.art26.otherHazard"⟩ : ObjectId)]]

#guard HistoricalCorpus.supportedEditions.all fun e => (environmentAt e).any fun rows =>
  match rows with
  | [a,b,c,d] => a.verb != b.verb && c.verb != d.verb && a.obj == b.obj && c.obj == d.obj && a.obj != c.obj
  | _ => false
#guard [(⟨"cn.constitution.art26.protect"⟩ : ObjectId), (⟨"cn.constitution.art26.improve"⟩ : ObjectId)].all fun action =>
  [(⟨"cn.constitution.art26.livingEnvironment"⟩ : ObjectId),
    (⟨"cn.constitution.art26.ecologicalEnvironment"⟩ : ObjectId)].all fun target =>
    eligibleRows action target .established == some [(.duty, action, target, .established)]
#guard [(⟨"cn.constitution.art26.prevent"⟩ : ObjectId), (⟨"cn.constitution.art26.remedy"⟩ : ObjectId)].all fun action =>
  [(⟨"cn.constitution.art26.pollution"⟩ : ObjectId), (⟨"cn.constitution.art26.otherHazard"⟩ : ObjectId)].all fun target =>
    eligibleRows action target .undetermined == some [(.duty, action, target, .undetermined)]
#guard eligibleRows (⟨"cn.constitution.art26.remedy"⟩ : ObjectId) (⟨"cn.constitution.art26.livingEnvironment"⟩ : ObjectId) .established == some []

private def forestRows26 (scope : FactStatus) (actor : ObjectId)
    (classify : ObjectId → FactStatus) (act : ObjectId → ObjectId → FactStatus) :
    Option (List (NKind × ObjectId × ObjectId × FactStatus)) := do

  return evaluateRows (← forestAt .amended2018).1 scope actor classify act (fun _ _ => .established)
private def selectPlanting26 (organize encourage target : FactStatus) : Option FactStatus :=
  (forestRows26 .established (⟨"cn-prc"⟩ : ObjectId)
    (fun key => if key == (⟨"cn.constitution.art26.plantingTrees"⟩ : ObjectId) then target else .negated)
    (fun key _ => if key == (⟨"cn.constitution.art26.organizePlanting"⟩ : ObjectId) then organize
      else if key == (⟨"cn.constitution.art26.encouragePlanting"⟩ : ObjectId) then encourage else .negated)).map
      (fun rows => FactStatus.any (rows.map (·.2.2.2)))

#guard selectPlanting26 .negated .established .established == some .established
#guard selectPlanting26 .established .negated .negated == some .negated
#guard (forestRows26 .established (⟨"cn-prc"⟩ : ObjectId)
  (fun key => if key == (⟨"cn.constitution.art26.trees"⟩ : ObjectId) then .established else .negated)
  (fun key _ => if key == (⟨"cn.constitution.art26.protectTrees"⟩ : ObjectId) then .established else .negated)).map
    (fun rows => FactStatus.any (rows.map (·.2.2.2))) == some .established

#guard HistoricalCorpus.supportedEditions.all fun e => (forestAt e).any fun (rows,_) =>
  rows.map (·.act) == [(⟨"cn.constitution.art26.organizePlanting"⟩ : ObjectId),(⟨"cn.constitution.art26.encouragePlanting"⟩ : ObjectId),(⟨"cn.constitution.art26.protectTrees"⟩ : ObjectId)] &&
  rows.all (fun r => r.subject == (⟨"cn-prc"⟩ : ObjectId) && r.kind == .duty) &&
  rows.map (·.items) == [[((⟨"cn.constitution.art26.plantingTrees"⟩ : ObjectId),[])],[((⟨"cn.constitution.art26.plantingTrees"⟩ : ObjectId),[])],[((⟨"cn.constitution.art26.trees"⟩ : ObjectId),[])]]
#guard HistoricalCorpus.supportedEditions.all fun e => (forestAt e).any fun (_,pairs) =>
  pairs == [((⟨"cn.constitution.art26.plant"⟩ : ObjectId),(⟨"cn.constitution.art26.plantedTree"⟩ : ObjectId)),((⟨"cn.constitution.art26.afforest"⟩ : ObjectId),(⟨"cn.constitution.art26.forest"⟩ : ObjectId))] &&
  (⟨"cn.constitution.art26.plantingTrees"⟩ : ObjectId) != (⟨"cn.constitution.art26.forest"⟩ : ObjectId)
#guard (forestRows26 .established (⟨"cn-prc"⟩ : ObjectId) (fun _ => .established) (fun action _ =>
  if action == (⟨"cn.constitution.art26.protectTrees"⟩ : ObjectId) then .established else .negated)) ==
  some [(.duty, (⟨"cn.constitution.art26.organizePlanting"⟩ : ObjectId),
    (⟨"cn.constitution.art26.plantingTrees"⟩ : ObjectId), .negated),
   (.duty, (⟨"cn.constitution.art26.encouragePlanting"⟩ : ObjectId),
     (⟨"cn.constitution.art26.plantingTrees"⟩ : ObjectId), .negated),
   (.duty, (⟨"cn.constitution.art26.protectTrees"⟩ : ObjectId), (⟨"cn.constitution.art26.trees"⟩ : ObjectId), .established)]

#guard HistoricalCorpus.supportedEditions.all fun e => (do
  let db ← registry26
  let s ← (db.atEdition (article26.key `protectEnvironment) e).toOption
  let names ← [`protectEnvironment.livingEnvironmentTerm,`protectEnvironment.ecologicalEnvironmentTerm,
    `protectEnvironment.pollutionTerm].mapM fun n => do return (← (s.term n).toOption).origin.spelling
  return names == ["生活环境","生态环境","污染"] : Option Bool) == some true
private def testedEnvironment : ObjectId := ⟨"case.environment"⟩
private def inquiryOn (entity : ObjectId) (knownNature : FactStatus) :=
  classifiedRows26 .established (⟨"cn-prc"⟩ : ObjectId) testedEnvironment
    (fun id category => if id == entity && category == (⟨"cn.constitution.art26.ecologicalEnvironment"⟩ : ObjectId)
      then .established else .negated)
    (fun id action category => if id == testedEnvironment && action == (⟨"cn.constitution.art26.improve"⟩ : ObjectId) &&
      category == (⟨"cn.constitution.art26.ecologicalEnvironment"⟩ : ObjectId) then .established else .negated)
    (fun id category facet => if id == entity && category == (⟨"cn.constitution.art26.ecologicalEnvironment"⟩ : ObjectId) &&
      facet == (⟨"cn.constitution.art26.ecologicalScope"⟩ : ObjectId) then knownNature else .negated)

#guard (inquiryOn testedEnvironment .established).map (List.filter (·.2.2.2 == .established))
  == some [(.duty, (⟨"cn.constitution.art26.improve"⟩ : ObjectId),
    (⟨"cn.constitution.art26.ecologicalEnvironment"⟩ : ObjectId), .established)]
#guard (inquiryOn testedEnvironment .undetermined).map (List.filter (·.2.2.2 == .undetermined))
  == some [(.duty, (⟨"cn.constitution.art26.improve"⟩ : ObjectId),
    (⟨"cn.constitution.art26.ecologicalEnvironment"⟩ : ObjectId), .undetermined)]
#guard (inquiryOn (⟨"cn.constitution.art26.plantedTree"⟩ : ObjectId) .established).any (fun rows => rows.length == 8 &&
  rows.all (·.2.2.2 == .negated))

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

#guard (sourceRows26 .established ⟨"other"⟩ (fun _ => .established)
    (fun _ _ => .established)).any (fun rows => rows.length == 8 && rows.all (·.2.2.2 == .negated))

#guard
  let rows := classifiedRows26 .established (⟨"cn-prc"⟩ : ObjectId) testedEnvironment
    (fun _ _ => .established)
    (fun _ act category => if act == (⟨"cn.constitution.art26.prevent"⟩ : ObjectId) &&
      category == (⟨"cn.constitution.art26.otherHazard"⟩ : ObjectId) then .established else .negated)
    (fun _ category facet => if category == (⟨"cn.constitution.art26.otherHazard"⟩ : ObjectId) &&
      facet == (⟨"cn.constitution.art26.openHazard"⟩ : ObjectId) then
      .undetermined else .established)
  rows.map (List.filter (·.2.2.2 != .negated)) == some [(.duty, (⟨"cn.constitution.art26.prevent"⟩ : ObjectId),
    (⟨"cn.constitution.art26.otherHazard"⟩ : ObjectId), .undetermined)]

#guard
  let rows := classifiedRows26 .established (⟨"cn-prc"⟩ : ObjectId) testedEnvironment
    (fun _ _ => .established)
    (fun _ act _ => if act == (⟨"cn.constitution.art26.prevent"⟩ : ObjectId) then .established else .negated)
    (fun _ _ _ => .undetermined)
  rows.map (List.filter (·.2.2.2 != .negated)) ==
    some [(.duty, (⟨"cn.constitution.art26.prevent"⟩ : ObjectId), (⟨"cn.constitution.art26.pollution"⟩ : ObjectId),
      .established), (.duty, (⟨"cn.constitution.art26.prevent"⟩ : ObjectId),
      (⟨"cn.constitution.art26.otherHazard"⟩ : ObjectId), .undetermined)]

#guard
  let rows := forestRows26 .established (⟨"cn-prc"⟩ : ObjectId) (fun _ => .established) (fun act target =>
    if act == (⟨"cn.constitution.art26.organizePlanting"⟩ : ObjectId) &&
      target == (⟨"cn.constitution.art26.plantingTrees"⟩ : ObjectId) then .established
    else if act == (⟨"cn.constitution.art26.encouragePlanting"⟩ : ObjectId) &&
      target == (⟨"cn.constitution.art26.plantingTrees"⟩ : ObjectId) then .undetermined
    else if act == (⟨"cn.constitution.art26.protectTrees"⟩ : ObjectId) &&
      target == (⟨"cn.constitution.art26.plantingTrees"⟩ : ObjectId) then .established else .negated)
  rows == some [(.duty, (⟨"cn.constitution.art26.organizePlanting"⟩ : ObjectId),
    (⟨"cn.constitution.art26.plantingTrees"⟩ : ObjectId), .established),
           (.duty, (⟨"cn.constitution.art26.encouragePlanting"⟩ : ObjectId),
             (⟨"cn.constitution.art26.plantingTrees"⟩ : ObjectId), .undetermined),
           (.duty, (⟨"cn.constitution.art26.protectTrees"⟩ : ObjectId), (⟨"cn.constitution.art26.trees"⟩ : ObjectId),
             .negated)] &&
    (forestRows26 .established ⟨"other"⟩ (fun _ => .established)
      (fun _ _ => .established)).any (fun rows => rows.length == 3 && rows.all (·.2.2.2 == .negated))

#guard HistoricalCorpus.supportedEditions.all fun e => (forestAt e).any fun (rows,_) =>
  match rows with
  | [a,b,c] => a.obj == b.obj && a.obj != c.obj && c.items == [(⟨"cn.constitution.art26.trees"⟩,[])]
  | _ => false
#guard [FactStatus.established, .negated, .undetermined].all fun observed =>
  (forestRows26 .established (⟨"cn-prc"⟩ : ObjectId)
    (fun key => if key == (⟨"cn.constitution.art26.trees"⟩ : ObjectId) then observed else .negated)
    (fun key _ => if key == (⟨"cn.constitution.art26.protectTrees"⟩ : ObjectId) then .established else .negated)) ==
    some [(.duty,(⟨"cn.constitution.art26.organizePlanting"⟩ : ObjectId),(⟨"cn.constitution.art26.plantingTrees"⟩ : ObjectId),.negated),
          (.duty,(⟨"cn.constitution.art26.encouragePlanting"⟩ : ObjectId),(⟨"cn.constitution.art26.plantingTrees"⟩ : ObjectId),.negated),
          (.duty,(⟨"cn.constitution.art26.protectTrees"⟩ : ObjectId),(⟨"cn.constitution.art26.trees"⟩ : ObjectId),observed)]
#guard (forestRows26 .established (⟨"cn-prc"⟩ : ObjectId)
  (fun key => if key == (⟨"cn.constitution.art26.plantingTrees"⟩ : ObjectId) then .established else .negated)
  (fun key _ => if key == (⟨"cn.constitution.art26.protectTrees"⟩ : ObjectId) then .established else .negated)).any
    (fun rows => rows.length == 3 && rows.all (·.2.2.2 == .negated))
#guard [FactStatus.negated,.undetermined].all fun scope =>
  (sourceRows26 scope (⟨"cn-prc"⟩ : ObjectId) (fun _ => .established)
    (fun _ _ => .established)).any (fun rows => rows.length == 8 && rows.all (·.2.2.2 == scope))

#guard HistoricalCorpus.supportedEditions.all fun e => (do
  let db ← registry26
  let s ← (db.atEdition (article26.key `protectEnvironment) e).toOption
  changedLabel (← loc s `protectEnvironment.openHazard) (fun g => {g with dependency := some .obj})
    (fun edited => some (envRows edited).isSome) : Option Bool) == some true
end CheckSelected26
CNLAW-END-TESTS -/
