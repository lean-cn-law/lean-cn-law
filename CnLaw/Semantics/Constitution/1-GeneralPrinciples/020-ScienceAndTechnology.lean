import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»

/-!
# 宪法总纲：科学技术发展、普及与奖励

国家的三项职责分别指向科学事业、知识普及和成果奖励。
本条列出奖励对象类别，并不设立某一奖项、直接确认个人获奖资格或指定颁奖机关。
-/
namespace CnLaw.Semantics.Constitution.ScienceAndTechnology

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.EthnicRelations

formalized_article article20
  retained_from .enacted1982
  where
  | S scienceAndTechnology source 20 "1"
    -- AI 层级原文：句子｜国家发展自然科学和社会科学事业，普及科学和技术知识，奖励科学研究成果和技术发明创造。
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state =>
        { explanation := "发展、普及及奖励的共同规范主体；现实中的执行机关须另有法源。" }
    | VERB model modality : NKind := .duty  -- AI 层级原文：动词短语｜发展自然科学和社会科学事业，普及科学和技术知识，奖励科学研究成果和技术发明创造
      | VERB  -- AI 层级原文：动词短语｜发展自然科学和社会科学事业
        | VERB "发展" =>
            model developScience : ObjectId := ⟨"cn.constitution.art20.developScience"⟩ =>
              { explanation := "发展自然科学与社会科学事业。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜自然科学和社会科学事业
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜自然科学和社会科学
            | NOUN export_term naturalScienceTerm  -- AI 层级原文：名词短语｜自然科学
              | ADJ "自然" .amod =>
                  model nature : ObjectId := ⟨"cn.constitution.art20.nature"⟩ =>
                    { explanation := "限定自然科学领域，不包括另一支社会科学。" }
              | NOUN "科学" =>
                  model naturalScience : ObjectId := ⟨"cn.constitution.art20.naturalScience"⟩ =>
                    { explanation := "发展对象之一，与社会科学共享中心词「事业」。" }
            | CCONJ "和"
            | NOUN .conj export_term socialScienceTerm  -- AI 层级原文：名词短语｜社会科学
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
      | VERB .conj  -- AI 层级原文：动词短语｜普及科学和技术知识
        | VERB "普及" =>
            model popularizeKnowledge : ObjectId := ⟨"cn.constitution.art20.popularizeKnowledge"⟩ =>
              { explanation := "普及科学与技术两类知识。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜科学和技术知识
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜科学和技术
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
      | VERB .conj  -- AI 层级原文：动词短语｜奖励科学研究成果和技术发明创造
        | VERB "奖励" =>
            model awardPolicy : NKind := .duty =>
                { explanation := "本句规定国家奖励职责，不直接决定个案授奖或奖项金额。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜科学研究成果和技术发明创造
          , { description := "两类奖励对象并列：科学研究成果、技术发明创造；未确定属于其中一类时保留未知。" }
          | NOUN export_term researchResultTerm  -- AI 层级原文：名词短语｜科学研究成果
            | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜科学研究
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
          | NOUN .conj export_term technicalInventionTerm  -- AI 层级原文：名词短语｜技术发明创造
            | NOUN "技术" .nmod =>
                model technicalCharacter : ObjectId := ⟨"cn.constitution.art20.technicalCharacter"⟩ =>
                  { explanation := "限定发明创造的技术方面。" }
            | NOUN  -- AI 层级原文：名词短语｜发明创造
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
import CnLaw.Kernel.Syntax.Query.SourceQueries.EffectCases
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«020-ScienceAndTechnology»

open CnLaw CnLaw.Organization CnLaw.Syntax CnLaw.Semantics.Constitution CnLaw.Objects
open CnLaw.Semantics.Constitution.ScienceAndTechnology

private def sentences := article20.reviewProjection.get.sentences
#guard sentences.length == 6
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard sentences.all (·.source.provision.paragraph == "1")

private def selected20 (edition : Edition) : Option NativeSentenceSource :=
  (article20.nativeSourcesAt edition).head?

private def frameKind20 (frame : SourcePredicateFrame) : Option NKind :=
  frame.modality?.orElse (fun _ => match frame.scopedModalities with
    | [kind] => some kind.value | _ => none)

private def policyRows20 (actor : ObjectId)
    (observe : ObjectId → ObjectId → ObjectId → FactStatus) :
    Option (List (NKind × ObjectId × ObjectId × FactStatus)) := do
  let some source := selected20 .enacted1982 | none
  let facts : NativePredicateObservationCase := {
    party := actor
    scope := .established
    context := fun _ _ _ => .established
    performed := fun _ _ => .established
    qualification := fun frame target edge => Id.run do
      let some action := frame.predicate | return .established
      if edge.governed != target.headBinding then return .established
      let nested := target.qualifications.filter (fun child => child.governed == edge.modifier)
      return (observe action edge.modifier.value target.head).and
        (FactStatus.all (nested.map (fun child => observe action edge.modifier.value child.modifier.value))) }
  let reports ← (source.predicateObservations facts).toOption
  let rows ← (reports.filter (·.frame.predicate.isSome)).mapM fun report => do
    let action ← report.frame.predicate
    let kind ← frameKind20 report.frame
    return report.targets.flatMap fun target =>
      target.target.directQualifications.filterMap fun edge => do
        let [observed] := target.qualifications.filter (fun status => status.member == edge.modifier.optionalObject) | none
        return (kind,action,edge.modifier.value,observed.status)
  return rows.flatten

private def award20 (scope : FactStatus) (actor : ObjectId)
    (observe : SourceNominalFrame → FactStatus) : Option (FactStatus × NKind) := do
  let some source := selected20 .enacted1982 | none
  let frames ← source.predicateFrames?
  let [frame] := frames.filter (·.head == some ``scienceAndTechnology.awardPolicy) | none
  let subject ← frame.subjectBinding?
  let kind ← frameKind20 frame
  let argument ← frame.argumentAt? .obj
  let status ← SourceNominalMember.evaluateChoice? argument.nominalStructure fun member => do
    let target ← member.frame?
    return observe target
  return ((FactStatus.ofBool (subject.value == some actor)).and (scope.and status),kind)

#guard scienceAndTechnology.naturalScience != scienceAndTechnology.socialScience
#guard scienceAndTechnology.scienceKnowledge != scienceAndTechnology.technicalKnowledge
#guard scienceAndTechnology.awardPolicy == .duty
#guard award20 .undetermined scienceAndTechnology.state (fun _ => .established) == some (.undetermined,.duty)

#guard (policyRows20 scienceAndTechnology.state (fun _ _ _ => .established)).map
  (List.map (fun (kind,action,target,_) => (kind,action,target))) == some
  [(.duty, scienceAndTechnology.developScience, scienceAndTechnology.naturalScience),
   (.duty, scienceAndTechnology.developScience, scienceAndTechnology.socialScience),
   (.duty, scienceAndTechnology.popularizeKnowledge, scienceAndTechnology.scienceKnowledge),
   (.duty, scienceAndTechnology.popularizeKnowledge, scienceAndTechnology.technicalKnowledge)]

private def awardScope (research invention : FactStatus) :=
  award20 .established scienceAndTechnology.state
    (fun target => if target.head == scienceAndTechnology.researchResult then research
      else if target.head == scienceAndTechnology.invention then invention else .negated)

#guard awardScope .established .negated == some (.established, .duty)
#guard awardScope .negated .established == some (.established, .duty)
#guard awardScope .negated .undetermined == some (.undetermined, .duty)
#guard awardScope .negated .negated == some (.negated, .duty)
#guard award20 .established scienceAndTechnology.state
  (fun target => if target.head == scienceAndTechnology.technicalKnowledge then .established else .negated)
  == some (.negated, .duty)

private def awardObject20 (scope : FactStatus) (actor object : ObjectId)
    (category : ObjectId → ObjectId → FactStatus)
    (facet : ObjectId → ObjectId → ObjectId → FactStatus) :=
  award20 scope actor fun target =>
    (category object target.head).and
      (FactStatus.all (target.qualifications.map (fun edge => facet object target.head edge.modifier.value)))

#guard ["自然科学", "社会科学", "科学研究成果", "技术发明创造"].all fun spelling =>
  scienceAndTechnology.termEntries.get.any (fun e => e.declaresTerm && e.spelling == spelling &&
    e.source.provision.edition == "1982-12-04")

#guard (policyRows20 scienceAndTechnology.state (fun _ _ property =>
    if property == scienceAndTechnology.knowledge then .undetermined else .established)).map (List.map (·.2.2.2))
  == some [.established, .established, .undetermined, .undetermined]

private def documentedResult : ObjectId := ⟨"case.research-result"⟩
private def otherResearch : ObjectId := ⟨"case.unrelated-result"⟩
private def resultOn (corroborated : ObjectId) (research : FactStatus) :=
  awardObject20 .established scienceAndTechnology.state documentedResult
    (fun id category => if id == documentedResult && category == scienceAndTechnology.researchResult
      then .established else .negated)
    (fun id category facet =>
      if id != corroborated || category != scienceAndTechnology.researchResult then .negated
      else if facet == scienceAndTechnology.research then research else .established)

#guard resultOn documentedResult .established == some (.established, .duty)
#guard resultOn documentedResult .undetermined == some (.undetermined, .duty)
#guard resultOn otherResearch .established == some (.negated, .duty)

#guard sentences.all fun row => String.join (Tree.tokens row.tree) == row.source.quotation
open scienceAndTechnology in
#guard article20.retainedEditions.all fun edition =>
  (selected20 edition).any fun source => source.predicateFrames?.any fun frames =>
    frames.length == 3 && frames.all (fun frame => frameKind20 frame == some .duty &&
      frame.subjectBinding?.bind (·.value) == some state) &&
    (frames[0]?).any (fun frame =>
      (frame.argumentAt? .obj).any fun arg =>
        arg.nominalFrames.any (fun target => target.head == undertaking &&
          target.directQualifications.map (·.modifier.value) == [naturalScience,socialScience] &&
          target.qualifications.any (fun edge => edge.modifier.value == nature) &&
          target.qualifications.any (fun edge => edge.modifier.value == society))) &&
    (frames[1]?).any (fun frame =>
      (frame.argumentAt? .obj).any fun arg =>
        arg.nominalFrames.any (fun target => target.head == knowledge &&
          target.directQualifications.map (·.modifier.value) == [scienceKnowledge,technicalKnowledge])) &&
    (frames[2]?).any (fun frame =>
      (frame.argumentAt? .obj).any fun arg =>
        arg.nominalFrames.map (·.head) == [researchResult,invention] &&
        arg.nominalFrames.all (fun target => target.qualifications.length == 2) &&
        arg.nominalFrames.any (fun target => target.head == researchResult &&
          target.qualifications.any (·.modifier.value == science) && target.qualifications.any (·.modifier.value == research)) &&
        arg.nominalFrames.any (fun target => target.head == invention &&
          target.qualifications.any (·.modifier.value == technicalCharacter) && target.qualifications.any (·.modifier.value == inventiveCharacter)))

open scienceAndTechnology in
#guard [(developScience,naturalScience,undertaking),(developScience,socialScience,undertaking),
  (popularizeKnowledge,scienceKnowledge,knowledge),(popularizeKnowledge,technicalKnowledge,knowledge)].all fun (action,target,head) =>
  (policyRows20 state fun act obj facet =>
    if act == action && obj == target && facet == head then .undetermined else .established).map
    (List.filter (·.2.2.2 != .established)) == some [(.duty,action,target,.undetermined)]
open scienceAndTechnology in
#guard (policyRows20 state (fun _ target facet =>
  if (target == naturalScience && facet == society) || (target == socialScience && facet == nature)
    then .negated else .established)).any (fun rows => rows.length == 4 && rows.all (·.2.2.2 == .established))
open scienceAndTechnology in
#guard [(science,research,researchResult),(technicalCharacter,inventiveCharacter,invention)].all fun (first,second,target) =>
  [first,second].all fun missing =>
    let check := fun status => awardObject20 .established state documentedResult
      (fun obj kind => if obj == documentedResult && kind == target then .established else .negated)
      (fun obj kind facet => if obj != documentedResult || kind != target then .negated
                             else if facet == missing then status else .established)
    [.established,.undetermined,.negated].all fun status => check status == some (status,.duty)
#guard award20 .established ⟨"other"⟩ (fun _ => .established) == some (.negated,.duty)

private def attached (tree : Tree) (text : String) (parts : List String) : Bool :=
  tree.subtrees.any fun phrase =>
    String.join (Tree.tokens phrase) == text &&
    phrase.children.map (fun child => String.join (Tree.tokens child)) == parts

#guard sentences.all fun row =>
  attached row.tree "自然科学和社会科学事业" ["自然科学和社会科学", "事业"] &&
  attached row.tree "科学和技术知识" ["科学和技术", "知识"] &&
  attached row.tree "科学研究成果" ["科学研究", "成果"] &&
  attached row.tree "技术发明创造" ["技术", "发明创造"]
CNLAW-END-TESTS -/
