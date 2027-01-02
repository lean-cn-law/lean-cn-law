import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions
/-!
# 宪法总纲：科学技术发展、普及与奖励

国家的三项职责分别指向科学事业、知识普及和成果奖励。
本条列出奖励对象类别，并不设立某一奖项、直接确认个人获奖资格或指定颁奖机关。
-/
namespace CnLaw.Semantics.Constitution.ScienceAndTechnology
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article20
  retained_from .enacted1982
  where
  | S scienceAndTechnology source 20 "1"
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state =>
        { explanation := "发展、普及及奖励的共同规范主体；现实中的执行机关须另有法源。" }
    | VERB model modality : NKind := .duty
      | VERB
        | VERB "发展" =>
            model developScience : ObjectId := ⟨"cn.constitution.art20.developScience"⟩ =>
              { explanation := "发展自然科学与社会科学事业。" }
        | NOUN .obj
          | NOUN .adjunction .nmod
            | NOUN export_term naturalScienceTerm
              | ADJ "自然" .amod =>
                  model nature : ObjectId := ⟨"cn.constitution.art20.nature"⟩ =>
                    { explanation := "限定自然科学领域，不包括另一支社会科学。" }
              | NOUN "科学" =>
                  model naturalScience : ObjectId := ⟨"cn.constitution.art20.naturalScience"⟩ =>
                    { explanation := "发展对象之一，与社会科学共享中心词「事业」。" }
            | CCONJ "和"
            | NOUN .conj export_term socialScienceTerm
              | ADJ "社会" .amod =>
                  model society : ObjectId := ⟨"cn.constitution.art20.society"⟩ =>
                    { explanation := "限定社会科学领域，事业的中心词与自然科学共享。" }
              | NOUN "科学" =>
                  model socialScience : ObjectId := ⟨"cn.constitution.art20.socialScience"⟩ =>
                    { explanation := "另一发展领域，不与自然科学等义。" }
          | NOUN "事业" =>
              model undertaking : ObjectId := ⟨"cn.constitution.art20.undertaking"⟩ =>
                { explanation := "国家发展的是两种科学事业，不是任意成果或知识。" }
      | PUNCT "，"
      | VERB .conj
        | VERB "普及" =>
            model popularizeKnowledge : ObjectId := ⟨"cn.constitution.art20.popularizeKnowledge"⟩ =>
              { explanation := "普及科学与技术两类知识。" }
        | NOUN .obj
          | NOUN .adjunction .nmod
            | NOUN "科学" =>
                model scienceKnowledge : ObjectId := ⟨"cn.constitution.art20.scienceKnowledge"⟩ =>
                  { explanation := "科学知识是普及对象，不限于前半句的某一个学科。" }
            | CCONJ "和"
            | NOUN "技术" .conj =>
                model technicalKnowledge : ObjectId := ⟨"cn.constitution.art20.technicalKnowledge"⟩ =>
                  { explanation := "技术与科学共享中心词「知识」，不把知识当作获奖成果。" }
          | NOUN "知识" =>
              model knowledge : ObjectId := ⟨"cn.constitution.art20.knowledge"⟩ =>
                { explanation := "科学和技术皆限定知识，不等同于成果奖励。" }
      | PUNCT "，"
      | VERB .conj
        | VERB "奖励" => model awardPolicy : ObjectId := ⟨"cn.constitution.art20.rewardScientificAchievements"⟩ =>
                { explanation := "本句规定国家奖励职责，不直接决定个案授奖或奖项金额。" }
        | NOUN .obj
          , { description := "两类奖励对象并列：科学研究成果、技术发明创造；未确定属于其中一类时保留未知。" }
          | NOUN export_term researchResultTerm
            | NOUN .adjunction .nmod
              | NOUN "科学" .nmod =>
                  model science : ObjectId := ⟨"cn.constitution.art20.science"⟩ =>
                    { explanation := "限定研究的科学性质。" }
              | NOUN "研究" =>
                  model research : ObjectId := ⟨"cn.constitution.art20.research"⟩ =>
                    { explanation := "与成果构成来源关系，不凭有活动就认定有成果。" }
            | NOUN "成果" =>
                model researchResult : ObjectId := ⟨"cn.constitution.art20.researchResult"⟩ =>
                  { explanation := "奖励对象之一，具体成果须另证。" }
          | CCONJ "和" .any, { explanation := "科学研究成果、技术发明创造两类奖励对象择一核证。" }
          | NOUN .conj export_term technicalInventionTerm
            | NOUN "技术" .nmod =>
                model technicalCharacter : ObjectId := ⟨"cn.constitution.art20.technicalCharacter"⟩ =>
                  { explanation := "限定发明创造的技术方面。" }
            | NOUN
              | NOUN "发明" .compound =>
                  model inventiveCharacter : ObjectId := ⟨"cn.constitution.art20.inventiveCharacter"⟩ =>
                    { explanation := "是发明创造短语的一部分，不单设另一奖励项目。" }
              | NOUN "创造" =>
                  model invention : ObjectId := ⟨"cn.constitution.art20.invention"⟩ =>
                    { explanation := "第二类奖励对象，不要求同时属于研究成果。" }
      , { description := "发展事业、普及知识和奖励成果分开；一个目标的证据不替代另一个。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.ScienceAndTechnology

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«020-ScienceAndTechnology»
import CnLaw.Semantics.Constitution.Tests.Semantics.InstitutionEvidence
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»

open CnLaw.Semantics.Constitution.Tests.Sources

namespace CheckSelected20
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.Semantics.Constitution
open Tests.InstitutionEvidence ScienceAndTechnology
private def inputs20 := [Preamble.Paragraph05.preamble,
  GeneralPrinciple.article1,EthnicRelations.article4,ScienceAndTechnology.article20]
private def registry20 := (HistoricalCorpus.registryFor inputs20).toOption

-- The state actor is a citation to Article 4's alias of Article 1's
-- reference, whose first identity is declared in the Preamble.
#guard HistoricalCorpus.supportedEditions.all fun e => (show Option Bool from do
  let db ← registry20
  let s ← (db.atEdition (article20.key `scienceAndTechnology) e).toOption
  let actor ← loc s `scienceAndTechnology.state
  let [.exported written] := actor.node.row.grammar.references | none
  let intermediate ← (actor.resolve written).toOption
  guard (intermediate.targetKey == EthnicRelations.article4.key `protectionAndRelations)
  let nature ← (db.atEdition (GeneralPrinciple.article1.key `stateNature) e).toOption
  let subject ← loc nature `stateNature.subject
  let [.exported sourceName] := subject.node.row.grammar.references | none
  let first ← (subject.resolve sourceName).toOption
  guard (first.targetKey == Preamble.Paragraph05.preamble.key `paragraph5.sentence1 &&
    first.target.edition == e && intermediate.target.edition == e &&
    idAt actor == some ⟨"cn-prc"⟩ && idAt intermediate.origin == idAt subject &&
    idAt subject == idAt first.origin)
  let missing ← (HistoricalCorpus.registryFor inputs20.tail).toOption
  let selected ← (missing.atEdition (article20.key `scienceAndTechnology) e).toOption
  return idAt (← loc selected `scienceAndTechnology.state) == none).getD false
private def sentences := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article20] article20).getD []
#guard sentences.length == 6
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard sentences.all (·.source.provision.paragraph == "1")

private structure Science where
  actor : ObjectId
  domains : List (ObjectId × ObjectId × ObjectId × List ObjectId)
  awards : List (ObjectId × List ObjectId)
  kind : NKind

private def scienceAt (e : Edition) : Option Science := do
  let db ← registry20
  let s ← (db.atEdition (article20.key `scienceAndTechnology) e).toOption
  let a ← (← loc s `scienceAndTechnology.developScience).predication.toOption
  let b ← (← loc s `scienceAndTechnology.popularizeKnowledge).predication.toOption
  let c ← (← loc s `scienceAndTechnology.awardPolicy).predication.toOption
  guard (a.subject.id == b.subject.id && b.subject.id == c.subject.id &&
    [a,b,c].all (fun p => p.modality == some .duty))
  let mut rows := []
  for frame in [a,b] do
    let [qualifiers,head] ← frame.object.children | none
    guard (qualifiers.node.row.grammar.dependency == some .nmod)
    for term in (← qualifiers.coordination).members do
      let nested ← ((← term.children).filter (·.node.row.grammar.dependency == some .amod)).mapM idAt
      rows := rows ++ [(← idAt frame.predicate,← idAt term,← idAt head,nested)]
  let [result,_,invention] ← c.object.children | none
  guard (c.object.node.row.group == some .any && (← c.targets.toOption).map (·.member.id) == [result.id,invention.id])
  let [research,achievement] ← result.children | none
  let [field,activity] ← research.children | none
  let [tech,creation] ← invention.children | none
  let [method,work] ← creation.children | none
  guard (field.node.row.grammar.dependency == some .nmod &&
    tech.node.row.grammar.dependency == some .nmod && method.node.row.grammar.dependency == some .compound)
  return ⟨← idAt a.subject,rows,[(← idAt achievement,← [field,activity].mapM idAt),
    (← idAt work,← [tech,method].mapM idAt)],← c.modality⟩

private def policyRows20 (actor : ObjectId)
    (observe : ObjectId → ObjectId → ObjectId → FactStatus) :
    Option (List (NKind × ObjectId × ObjectId × FactStatus)) := do

  let data ← scienceAt .enacted1982
  guard (actor == data.actor)
  return data.domains.map fun (action,facet,head,nested) =>
    (NKind.duty,action,facet,FactStatus.all ((head :: nested).map (observe action facet)))

private def award20 (scope : FactStatus) (actor : ObjectId)
    (observe : ObjectId × List ObjectId → FactStatus) : Option (FactStatus × NKind) := do
  let data ← scienceAt .enacted1982
  return (FactStatus.all [scope,FactStatus.ofBool (actor == data.actor),
    FactStatus.any (data.awards.map observe)],data.kind)

#guard (⟨"cn.constitution.art20.naturalScience"⟩ : ObjectId) != (⟨"cn.constitution.art20.socialScience"⟩ : ObjectId)
#guard (⟨"cn.constitution.art20.scienceKnowledge"⟩ : ObjectId) != (⟨"cn.constitution.art20.technicalKnowledge"⟩ : ObjectId)
#guard (scienceAt .enacted1982).any (·.kind == .duty)
#guard award20 .undetermined (⟨"cn-prc"⟩ : ObjectId) (fun _ => .established) == some (.undetermined,.duty)

#guard (policyRows20 (⟨"cn-prc"⟩ : ObjectId) (fun _ _ _ => .established)).map
  (List.map (fun (kind,action,target,_) => (kind,action,target))) == some
  [(.duty, (⟨"cn.constitution.art20.developScience"⟩ : ObjectId), (⟨"cn.constitution.art20.naturalScience"⟩ : ObjectId)),
   (.duty, (⟨"cn.constitution.art20.developScience"⟩ : ObjectId), (⟨"cn.constitution.art20.socialScience"⟩ : ObjectId)),
   (.duty, (⟨"cn.constitution.art20.popularizeKnowledge"⟩ : ObjectId),
     (⟨"cn.constitution.art20.scienceKnowledge"⟩ : ObjectId)),
   (.duty, (⟨"cn.constitution.art20.popularizeKnowledge"⟩ : ObjectId),
     (⟨"cn.constitution.art20.technicalKnowledge"⟩ : ObjectId))]

private def awardScope (researchStatus inventionStatus : FactStatus) :=
  award20 .established (⟨"cn-prc"⟩ : ObjectId)
    (fun target => if target.1 == (⟨"cn.constitution.art20.researchResult"⟩ : ObjectId) then researchStatus
      else if target.1 == (⟨"cn.constitution.art20.invention"⟩ : ObjectId) then inventionStatus else .negated)

#guard awardScope .established .negated == some (.established, .duty)
#guard awardScope .negated .established == some (.established, .duty)
#guard awardScope .negated .undetermined == some (.undetermined, .duty)
#guard awardScope .negated .negated == some (.negated, .duty)
#guard award20 .established (⟨"cn-prc"⟩ : ObjectId)
  (fun target => if target.1 == (⟨"cn.constitution.art20.technicalKnowledge"⟩ : ObjectId) then .established else .negated)
  == some (.negated, .duty)

private def awardObject20 (scope : FactStatus) (actor object : ObjectId)
    (category : ObjectId → ObjectId → FactStatus)
    (facet : ObjectId → ObjectId → ObjectId → FactStatus) :=
  award20 scope actor fun target =>
    (category object target.1).and
      (FactStatus.all (target.2.map (fun edge => facet object target.1 edge)))

#guard (do
  let db ← registry20
  let s ← (db.atEdition (article20.key `scienceAndTechnology) .enacted1982).toOption
  let terms ← [`scienceAndTechnology.naturalScienceTerm,`scienceAndTechnology.socialScienceTerm,
    `scienceAndTechnology.researchResultTerm,`scienceAndTechnology.technicalInventionTerm].mapM fun n =>
      do return (← (s.term n).toOption).origin.spelling
  return s.record.site.source.provision.edition == "1982-12-04" &&
    terms == ["自然科学","社会科学","科学研究成果","技术发明创造"] : Option Bool) == some true

#guard (policyRows20 (⟨"cn-prc"⟩ : ObjectId) (fun _ _ property =>
    if property == (⟨"cn.constitution.art20.knowledge"⟩ : ObjectId) then .undetermined else .established)).map (List.map (·.2.2.2))
  == some [.established, .established, .undetermined, .undetermined]

private def documentedResult : ObjectId := ⟨"case.research-result"⟩
private def otherResearch : ObjectId := ⟨"case.unrelated-result"⟩
private def resultOn (corroborated : ObjectId) (researchStatus : FactStatus) :=
  awardObject20 .established (⟨"cn-prc"⟩ : ObjectId) documentedResult
    (fun id category => if id == documentedResult && category == (⟨"cn.constitution.art20.researchResult"⟩ : ObjectId)
      then .established else .negated)
    (fun id category facet =>
      if id != corroborated || category != (⟨"cn.constitution.art20.researchResult"⟩ : ObjectId) then .negated
      else if facet == (⟨"cn.constitution.art20.research"⟩ : ObjectId) then researchStatus else .established)

#guard resultOn documentedResult .established == some (.established, .duty)
#guard resultOn documentedResult .undetermined == some (.undetermined, .duty)
#guard resultOn otherResearch .established == some (.negated, .duty)

#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article20] article20).isSome

#guard HistoricalCorpus.supportedEditions.all fun e => (scienceAt e).any fun d =>
  d.actor == (⟨"cn-prc"⟩ : ObjectId) && d.kind == .duty &&
  d.domains == [((⟨"cn.constitution.art20.developScience"⟩ : ObjectId),(⟨"cn.constitution.art20.naturalScience"⟩ : ObjectId),(⟨"cn.constitution.art20.undertaking"⟩ : ObjectId),[(⟨"cn.constitution.art20.nature"⟩ : ObjectId)]),
    ((⟨"cn.constitution.art20.developScience"⟩ : ObjectId),(⟨"cn.constitution.art20.socialScience"⟩ : ObjectId),(⟨"cn.constitution.art20.undertaking"⟩ : ObjectId),[(⟨"cn.constitution.art20.society"⟩ : ObjectId)]),
    ((⟨"cn.constitution.art20.popularizeKnowledge"⟩ : ObjectId),(⟨"cn.constitution.art20.scienceKnowledge"⟩ : ObjectId),(⟨"cn.constitution.art20.knowledge"⟩ : ObjectId),[]),
    ((⟨"cn.constitution.art20.popularizeKnowledge"⟩ : ObjectId),(⟨"cn.constitution.art20.technicalKnowledge"⟩ : ObjectId),(⟨"cn.constitution.art20.knowledge"⟩ : ObjectId),[])] &&
  d.awards == [((⟨"cn.constitution.art20.researchResult"⟩ : ObjectId),[(⟨"cn.constitution.art20.science"⟩ : ObjectId),(⟨"cn.constitution.art20.research"⟩ : ObjectId)]),((⟨"cn.constitution.art20.invention"⟩ : ObjectId),[(⟨"cn.constitution.art20.technicalCharacter"⟩ : ObjectId),(⟨"cn.constitution.art20.inventiveCharacter"⟩ : ObjectId)])]

#guard [((⟨"cn.constitution.art20.developScience"⟩ : ObjectId),(⟨"cn.constitution.art20.naturalScience"⟩ : ObjectId),(⟨"cn.constitution.art20.undertaking"⟩ : ObjectId)),((⟨"cn.constitution.art20.developScience"⟩ : ObjectId),(⟨"cn.constitution.art20.socialScience"⟩ : ObjectId),(⟨"cn.constitution.art20.undertaking"⟩ : ObjectId)),
  ((⟨"cn.constitution.art20.popularizeKnowledge"⟩ : ObjectId),(⟨"cn.constitution.art20.scienceKnowledge"⟩ : ObjectId),(⟨"cn.constitution.art20.knowledge"⟩ : ObjectId)),((⟨"cn.constitution.art20.popularizeKnowledge"⟩ : ObjectId),(⟨"cn.constitution.art20.technicalKnowledge"⟩ : ObjectId),(⟨"cn.constitution.art20.knowledge"⟩ : ObjectId))].all fun (action,target,head) =>
  (policyRows20 (⟨"cn-prc"⟩ : ObjectId) fun act obj facet =>
    if act == action && obj == target && facet == head then .undetermined else .established).map
    (List.filter (·.2.2.2 != .established)) == some [(.duty,action,target,.undetermined)]

#guard (policyRows20 (⟨"cn-prc"⟩ : ObjectId) (fun _ target facet =>
  if (target == (⟨"cn.constitution.art20.naturalScience"⟩ : ObjectId) &&
    facet == (⟨"cn.constitution.art20.society"⟩ : ObjectId)) ||
    (target == (⟨"cn.constitution.art20.socialScience"⟩ : ObjectId) &&
    facet == (⟨"cn.constitution.art20.nature"⟩ : ObjectId))
    then .negated else .established)).any (fun rows => rows.length == 4 && rows.all (·.2.2.2 == .established))

#guard [((⟨"cn.constitution.art20.science"⟩ : ObjectId),(⟨"cn.constitution.art20.research"⟩ : ObjectId),(⟨"cn.constitution.art20.researchResult"⟩ : ObjectId)),((⟨"cn.constitution.art20.technicalCharacter"⟩ : ObjectId),(⟨"cn.constitution.art20.inventiveCharacter"⟩ : ObjectId),(⟨"cn.constitution.art20.invention"⟩ : ObjectId))].all fun (first,second,target) =>
  [first,second].all fun missing =>
    let check := fun status => awardObject20 .established (⟨"cn-prc"⟩ : ObjectId) documentedResult
      (fun obj kind => if obj == documentedResult && kind == target then .established else .negated)
      (fun obj kind facet => if obj != documentedResult || kind != target then .negated
                             else if facet == missing then status else .established)
    [.established,.undetermined,.negated].all fun status => check status == some (status,.duty)
#guard award20 .established ⟨"other"⟩ (fun _ => .established) == some (.negated,.duty)

#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article20] article20 (fun _ index =>
  (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.childSpellings index).any fun parts =>
    parts.contains ["自然科学和社会科学", "事业"] && parts.contains ["科学和技术", "知识"] &&
    parts.contains ["科学研究", "成果"] && parts.contains ["技术", "发明创造"]
)).isSome
-- The actual reward action is distinct from the other two duties.
#guard HistoricalCorpus.supportedEditions.all fun e => (show Option Bool from do
  let db ← registry20
  let s ← (db.atEdition (article20.key `scienceAndTechnology) e).toOption
  let reward ← loc s `scienceAndTechnology.awardPolicy
  let development ← loc s `scienceAndTechnology.developScience
  let frame ← reward.predication.toOption
  return frame.predicate.id == reward.id && frame.modality == some .duty &&
    reward.actionIdentity.toOption == some ⟨"cn.constitution.art20.rewardScientificAchievements"⟩ &&
    reward.actionIdentity.toOption != development.actionIdentity.toOption).getD false
end CheckSelected20
CNLAW-END-TESTS -/
