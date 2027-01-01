import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.Preamble.Paragraph05
open CnLaw CnLaw.Syntax CnLaw.Objects

formalized_article preamble
  retained_from .enacted1982
  source body
  where
  | S paragraph5.sentence1 source "5[1]"
    | NOUN "一九四九年" .obl => model yearNumber : Nat := 1949
    | PUNCT "，"
    | NOUN .nsubj
      | S .adjunction .acl
        | ADP .adjunction .obl
          | ADP "以"
          | PROPN "毛泽东主席" .obl => model maoZedong : ObjectId := ⟨"cn.preamble.maoZedong"⟩
        | VERB "为" => model leadershipRole : ObjectId := ⟨"cn.preamble.leadershipRole"⟩
        | NOUN "领袖" .obj => model leader : ObjectId := ⟨"cn.preamble.leaderRole"⟩
        | PART "的" .case
      | PROPN "中国共产党" export_term cpcTerm => model party : ObjectId := ⟨"cn-cpc"⟩
    | VERB
      | VERB "领导" => model leadPeoples : ObjectId := ⟨"cn.preamble.leadChineseEthnicPeoples"⟩
      | NOUN "中国各族人民" .obj => use_term preamble.paragraph1.sentence2.chineseEthnicPeoplesTerm as ethnicPeoples
    | PUNCT "，"
    | S .adjunction .advcl
      | SCONJ "在" .mark
      | VERB "经历" => model experienceStruggle : ObjectId := ⟨"cn.preamble.experienceRevolutionaryStruggle"⟩
      | PART "了" .aux => model historicalExperienceViewpoint : Aspect.ViewpointType := .perfective
      | NOUN "长期的艰难曲折的武装斗争和其他形式的斗争" .obj =>
          model experiencedStruggle : ObjectId := ⟨"cn.preamble.revolutionaryStruggleAcrossForms"⟩
      | PART "以后" .mark => model afterExperience : Tense.Connective.Relation := .after
    | PUNCT "，"
    | VERB
      | VERB
        | ADV "终于" .advmod => model eventualCulmination : LexicalPredicateModifier := .eventualCulmination
        | VERB "推翻" => model overthrowRule : ObjectId := ⟨"cn.preamble.overthrowImperialistFeudalBureaucraticRule"⟩
        | PART "了" .aux => model perfective1 : Aspect.ViewpointType := .perfective
        | NOUN "帝国主义、封建主义和官僚资本主义的统治" .obj => model overthrownRule : ObjectId := ⟨"cn.preamble.imperialistFeudalBureaucraticRule"⟩
      | PUNCT "，"
      | VERB .conj
        | VERB "取得" => model obtainVictory : ObjectId := ⟨"cn.preamble.obtainNewDemocraticVictory"⟩
        | PART "了" .aux => model perfective2 : Aspect.ViewpointType := .perfective
        | NOUN "新民主主义革命的伟大胜利" .obj => model victory : ObjectId := ⟨"cn.preamble.newDemocraticVictory"⟩
      | PUNCT "，"
      | VERB .conj
        | VERB "建立" export_term foundingEventTerm => model establishPRC : ObjectId := ⟨"cn.preamble.establishPRC"⟩
        | PART "了" .aux => model perfective3 : Aspect.ViewpointType := .perfective
        | PROPN "中华人民共和国" .obj export_term prcTerm => model state : ObjectId := ⟨"cn-prc"⟩
    | PUNCT "。"

  | S paragraph5.sentence2 source "5[2]"
    | NOUN "从此" .obl =>
        model timeRelation : Tense.Connective.Relation := .since =>
          model discourseAnchor : ReferentConstraint := .precedingSentence
    | PUNCT "，"
    | NOUN "中国人民" .nsubj => use_term preamble.paragraph2.sentence2.chinesePeopleTerm as chinesePeople
    | VERB
      | VERB
        | VERB "掌握" => model acquirePower : ObjectId := ⟨"cn.preamble.acquireStatePower"⟩
        | PART "了" .aux => model perfective1 : Aspect.ViewpointType := .perfective
        | NOUN "国家的权力" .obj => model statePower : ObjectId := ⟨"cn.preamble.statePower"⟩
      | PUNCT "，"
      | VERB .conj
        | VERB "成为" => model becomeMaster : ObjectId := ⟨"cn.preamble.becomeMasterOfState"⟩
        | NOUN "国家的主人" => model stateMaster : ObjectId := ⟨"cn.preamble.masterOfState"⟩
    | PUNCT "。"

end CnLaw.Semantics.Constitution.Preamble.Paragraph05

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Sources.CorpusParagraphCoverage
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Kernel.Syntax.Tree.Predication

open CnLaw CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.Tests.Sources.CorpusParagraphCoverage in
#guard checks Preamble.Paragraph05.preamble (.ordinary 0) 5
open CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
private def anchoredTime005 (e : Edition) : Option Bool := do
  let a := Preamble.Paragraph05.preamble
  let db ← (registryFor [a]).toOption
  let currentKey := a.key `paragraph5.sentence2
  let priorKey := a.key `paragraph5.sentence1
  let current ← (db.atEdition currentKey e).toOption
  let prior ← (db.atEdition priorKey e).toOption
  let marker ← (query current `paragraph5.sentence2.timeRelation).toOption
  let reference ← (query current `paragraph5.sentence2.discourseAnchor).toOption
  let scope ← marker.cursor.parent?
  for field in [`acquirePower,`becomeMaster] do
    let action ← (query current (`paragraph5.sentence2 ++ field)).toOption
    let frame ← (action.cursor.predicateContentFor none).toOption
    let [relation] ← frame.relativeEventTimes.toOption | none
    let some ⟨actualKey,actual⟩ := relation.preceding | none
    guard (marker.id == reference.id && relation.marker.id == marker.id &&
      relation.reference.id == marker.id && relation.governingScope.id == scope.id &&
      relation.relation == .since && relation.referencePredicates.isEmpty &&
      actualKey == priorKey && actual.record.site == prior.record.site && actual.ref == current.ref &&
      marker.cursor.spelling == "从此" && marker.cursor.modality.isNone && frame.modal.isNone)
  -- No reverse source evidence, an ambiguous roster, and another
  -- selected sentence cannot quietly supply an absolute event time.
  for owners in [[],[priorKey,priorKey],[currentKey]] do
    let changed : Registry Edition := {db with sourceOwners := fun _ _ => .ok owners}
    let bad ← (changed.atEdition currentKey e).toOption
    let action ← (query bad `paragraph5.sentence2.acquirePower).toOption
    let frame ← (action.cursor.predicateContentFor none).toOption
    guard frame.relativeEventTimes.toOption.isNone
  return prior.precedingSentence.toOption.isNone
#guard supportedEditions.all fun e => anchoredTime005 e == some true
CNLAW-END-TESTS -/
