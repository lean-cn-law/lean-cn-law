import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»

/-!
# 宪法总纲：文化事业与历史文化遗产

区分发展各类文化事业、开展群众性文化活动和保护历史文化遗产。
服务目标不直接构成准入条件；遗产保护并不替代个案认定或文物登记。
-/
namespace CnLaw.Semantics.Constitution.CultureAndHeritage

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature popularSovereignty)
open CnLaw.Semantics.Constitution.EthnicRelations

formalized_article article22
  retained_from .enacted1982
  where
  | S developCulture source 22 "1"
    -- AI 层级原文：句子｜国家发展为人民服务、为社会主义服务的文学艺术事业、新闻广播电视事业、出版发行事业、图书馆博物馆文化馆和其他文化事业，开展群众性的文化活动。
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state =>
        { explanation := "发展事业、开展活动的共同国家主体，不直接指定执行机关。" }
    | VERB as actions
      -- AI 层级原文：动词短语｜发展为人民服务、为社会主义服务的文学艺术事业、新闻广播电视事业、出版发行事业、图书馆博物馆文化馆和其他文化事业，开展群众性的文化活动
      | VERB
        -- AI 层级原文：动词短语｜发展为人民服务、为社会主义服务的文学艺术事业、新闻广播电视事业、出版发行事业、图书馆博物馆文化馆和其他文化事业
        | VERB "发展" =>
            model developServices : ObjectId := ⟨"cn.constitution.art22.developCulturalServices"⟩ =>
              { explanation := "发展后列各类文化事业。" }
        | NOUN .obj
          -- AI 层级原文：名词短语｜为人民服务、为社会主义服务的文学艺术事业、新闻广播电视事业、出版发行事业、图书馆博物馆文化馆和其他文化事业
          | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜为人民服务、为社会主义服务的
            , { description := "本读法取两项目标共同限定后列文化事业；不以此直接推出经营许可条件。", adjunctDistribution := .distributive,
                syntaxCandidates := [{
                  key := some `onlyLiterature
                  fromTargets := [`culturalServices]
                  target := `literatureOnly
                  reason := "也可就近只修饰文学艺术事业；默认由「的」后的并列事业组共同承接。" }] }
            | VERB as goals  -- AI 层级原文：动词短语｜为人民服务、为社会主义服务
              | VERB  -- AI 层级原文：动词短语｜为人民服务
                | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜为人民
                  | ADP "为", { explanation := "引出第一项服务的对象。" }
                  | NOUN "人民" .obl =>
                      use_term popularSovereignty.peopleTerm as people =>
                        { explanation := "服务面向人民，人民不代替发展事业的国家。" }
                | VERB "服务" =>
                    model peopleService : ObjectId := ⟨"cn.constitution.art22.peopleService"⟩ =>
                      { explanation := "面向人民的服务目标。" }
              | PUNCT "、"
              | VERB .conj  -- AI 层级原文：动词短语｜为社会主义服务
                | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜为社会主义
                  | ADP "为", { explanation := "引出第二项服务的对象。" }
                  | NOUN "社会主义" .obl =>
                      model socialistGoal := stateNature.ideology =>
                        { explanation := "此节点是第二项服务的对象，不能与国家或人民混用。" }
                | VERB "服务" =>
                    model socialismService : ObjectId := ⟨"cn.constitution.art22.socialismService"⟩ =>
                      { explanation := "面向社会主义的另一服务目标。" }
            | PART "的",
                { explanation := "两项目标共同限定选定读法中的事业范围。" }
          | NOUN as serviceScope : (List SourceNominalFrame)
            -- AI 层级原文：名词短语｜文学艺术事业、新闻广播电视事业、出版发行事业、图书馆博物馆文化馆和其他文化事业
            | NOUN  -- AI 层级原文：名词短语｜文学艺术事业
              | NOUN .adjunction .compound as literaryFields  -- AI 层级原文：名词短语·修饰｜文学艺术
                | NOUN "文学" =>
                    model literature : ObjectId := ⟨"cn.constitution.art22.literature"⟩ =>
                      { explanation := "文学是文学艺术事业的一个方面，共享事业中心词。" }
                | NOUN "艺术" .conj =>
                    model art : ObjectId := ⟨"cn.constitution.art22.art"⟩ =>
                      { explanation := "艺术是并列的另一个方面。" }
              | NOUN "事业" =>
                  model literatureArts : ObjectId := ⟨"cn.constitution.art22.literatureArts"⟩ =>
                    { explanation := "文化事业列表中的文学艺术事业。" }
              , { description := "就近读法的修饰对象。", syntaxRef := some `literatureOnly }
            | PUNCT "、"
            | NOUN .conj  -- AI 层级原文：名词短语｜新闻广播电视事业
              | NOUN .adjunction .compound as media  -- AI 层级原文：名词短语·修饰｜新闻广播电视
                | NOUN "新闻" =>
                    model news : ObjectId := ⟨"cn.constitution.art22.news"⟩ =>
                      { explanation := "新闻、广播、电视共同限定事业。" }
                | NOUN "广播" .conj =>
                    model radio : ObjectId := ⟨"cn.constitution.art22.radio"⟩ =>
                      { explanation := "广播不由新闻的证据替代。" }
                | NOUN "电视" .conj =>
                    model television : ObjectId := ⟨"cn.constitution.art22.television"⟩ =>
                      { explanation := "电视不和广播等同为同一种活动。" }
              | NOUN "事业" =>
                  model newsAndBroadcast : ObjectId := ⟨"cn.constitution.art22.newsAndBroadcast"⟩ =>
                    { explanation := "新闻、广播与电视共同承接「事业」。" }
            | PUNCT "、"
            | NOUN .conj  -- AI 层级原文：名词短语｜出版发行事业
              | VERB .adjunction .compound as publicationSteps  -- AI 层级原文：名词短语·修饰｜出版发行
                | VERB "出版" =>
                    model publish : ObjectId := ⟨"cn.constitution.art22.publishingAction"⟩ =>
                      { explanation := "与发行共同限定事业类别。" }
                | VERB "发行" .conj =>
                    model distribute : ObjectId := ⟨"cn.constitution.art22.distributionAction"⟩ =>
                      { explanation := "发行和出版的事实可以分别查。" }
              | NOUN "事业" =>
                  model publishing : ObjectId := ⟨"cn.constitution.art22.publishing"⟩ =>
                    { explanation := "出版发行事业亦属列明发展对象。" }
            | PUNCT "、"
            | NOUN .conj as venues  -- AI 层级原文：名词短语｜图书馆博物馆文化馆
              | NOUN "图书馆" export_term libraryTerm =>
                  model library : ObjectId := ⟨"cn.constitution.art22.library"⟩ =>
                    { explanation := "图书馆与博物馆、文化馆为并列机构种类。" }
              | NOUN "博物馆" .conj export_term museumTerm =>
                  model museum : ObjectId := ⟨"cn.constitution.art22.museum"⟩ =>
                    { explanation := "并列第二区分项，不与图书馆合为一个法人。" }
              | NOUN "文化馆" .conj export_term culturalCenterTerm =>
                  model culturalCenter : ObjectId := ⟨"cn.constitution.art22.culturalCenter"⟩ =>
                    { explanation := "并列第三区分项，不要求与前两类同时成立。" }
            | CCONJ "和",
                { explanation := "连接文化事业列举的末项，不及后文群众性文化活动。" }
            | NOUN .conj  -- AI 层级原文：名词短语｜其他文化事业
              , { description := "「其他」保留开放类别；不凭名称为未列项目认定法律资格。" }
              | ADJ "其他" .amod =>
                  model openCultural : ObjectId := ⟨"cn.constitution.art22.otherCulturalCategory"⟩ =>
                    { explanation := "目录开放，并非凭名称一律接受。" }
              | NOUN "文化" .compound =>
                  model culturalDomain : ObjectId := ⟨"cn.constitution.art22.culturalDomain"⟩ =>
                    { explanation := "非列举事业仍须属于文化领域。" }
              | NOUN "事业" =>
                  model otherCulture : ObjectId := ⟨"cn.constitution.art22.otherCulture"⟩ =>
                    { explanation := "开放的其他文化事业类别。" }
            , { description := "当前修饰对象是整个并列组。", syntaxRef := some `culturalServices }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜开展群众性的文化活动
        | VERB "开展" =>
            model conductCulture : ObjectId := ⟨"cn.constitution.art22.conductCulturalActivities"⟩ =>
              { explanation := "国家开展群众性文化活动另成一项职责。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜群众性的文化活动
          | ADJ .adjunction .amod  -- AI 层级原文：形容词短语·修饰｜群众性的
            | ADJ "群众性" =>
                model massScope : ObjectId := ⟨"cn.constitution.art22.massCultureScope"⟩ =>
                  { explanation := "只修饰文化活动，不移到前项文化机构。" }
            | PART "的", { explanation := "群众性只修饰文化活动。" }
          | NOUN "文化" .compound =>
              model activityCultureDomain := developCulture.culturalDomain =>
                { explanation := "款内活动的文化领域，和事业是不同种类。" }
          | NOUN "活动" =>
              model publicCulture : ObjectId := ⟨"cn.constitution.art22.publicCulture"⟩ =>
                { explanation := "群众性限制此项活动，不倒挂为前项各文化机构的设立条件。" }
      , { formalization := fun node =>
            model modality : NKind := .duty =>
            model narrowerGoals :
              (SyntaxModelAlternative true (fun (all : Bool) (_ : Unit) => all)) :=
              { key := `onlyLiterature, model := false, evidence := .different () (by decide) } =>
            node }
    | PUNCT "。"

  | S protectHeritage source 22 "2"  -- AI 层级原文：句子｜国家保护名胜古迹、珍贵文物和其他重要历史文化遗产。
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state => { explanation := "遗产保护职责的国家主体。" }
    | VERB as protectionFrame  -- AI 层级原文：动词短语｜保护名胜古迹、珍贵文物和其他重要历史文化遗产
      | VERB "保护" =>
          model protectionKind : NKind := .duty =>
            { explanation := "规定保护职责，不确认个案登记或处罚。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜名胜古迹、珍贵文物和其他重要历史文化遗产
        , { description := "三类保护对象任一成立即可；其他遗产须有重要历史文化遗产的依据。" }
        | NOUN  -- AI 层级原文：名词短语｜名胜古迹
          | NOUN "名胜" .compound =>
              model landmark : ObjectId := ⟨"cn.constitution.art22.landmark"⟩ =>
                { explanation := "名胜古迹一支的对象范围，不由本句给出名录。" }
          | NOUN "古迹" =>
              model historicSites : ObjectId := ⟨"cn.constitution.art22.historicSites"⟩ =>
                { explanation := "名胜古迹属于独立保护类。" }
        | PUNCT "、"
        | NOUN .conj  -- AI 层级原文：名词短语｜珍贵文物
          | ADJ "珍贵" .amod =>
              model precious : ObjectId := ⟨"cn.constitution.art22.precious"⟩ =>
                { explanation := "文物在本条明确由珍贵限定。" }
          | NOUN "文物" =>
              model relic : ObjectId := ⟨"cn.constitution.art22.relic"⟩ =>
                { explanation := "作为珍贵文物类别的核心对象。" }
        | CCONJ "和" .any, { explanation := "逐项判断保护类别，一项符合即落入保护范围。" }
        | NOUN .conj  -- AI 层级原文：名词短语｜其他重要历史文化遗产
          | ADJ "其他" .det =>
              model other : ObjectId := ⟨"cn.constitution.art22.otherHeritage"⟩ =>
                { explanation := "开放项仍须有重要历史文化遗产证据。" }
          | ADJ "重要" .amod =>
              model important : ObjectId := ⟨"cn.constitution.art22.important"⟩ =>
                { explanation := "其他遗产须核对重要性，不由名目代替。" }
          | NOUN export_term heritageTerm  -- AI 层级原文：名词短语｜历史文化遗产
            | NOUN "历史" .nmod =>
                model historicalCharacter : ObjectId := ⟨"cn.constitution.art22.historicalCharacter"⟩ =>
                  { explanation := "限定遗产的历史方面。" }
            | NOUN "文化" .nmod =>
                model culturalCharacter : ObjectId := ⟨"cn.constitution.art22.heritageCulturalCharacter"⟩ =>
                  { explanation := "限定遗产的文化方面。" }
            | NOUN "遗产" =>
                model heritage : ObjectId := ⟨"cn.constitution.art22.heritage"⟩ =>
                  { explanation := "历史文化遗产，作为其他重要遗产的上位类别。" }
      , { description := "职责并不当然确认个案财物已登记为文物，也未规定处罚。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.CultureAndHeritage

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Query.SourceQueries.GroupedNominalCases
import CnLaw.Kernel.Syntax.Query.SourceQueries.PredicateCases
import CnLaw.Kernel.Syntax.Query.SourceQueries.Relations
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«022-CultureAndHeritage»

open CnLaw CnLaw.Organization CnLaw.Syntax CnLaw.Objects CnLaw.LegalModel CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.CultureAndHeritage

private def sentences := article22.reviewProjection.get.sentences
#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "1")).length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 6

#guard developCulture.modality == .duty
#guard [developCulture.library, developCulture.museum, developCulture.culturalCenter].eraseDups.length == 3

private def heritageStatus22 (scope : FactStatus) (actor : ObjectId)
    (member : SourceNominalMember → Option FactStatus) : Option FactStatus := do
  let frame := protectHeritage.protectionFrame
  guard (frame.modality? == some .duty)
  let subject ← frame.subjectBinding?
  let argument ← frame.argumentAt? .obj
  guard (argument.nominalFrames.map (·.head) ==
    [protectHeritage.historicSites, protectHeritage.relic, protectHeritage.heritage])
  guard (argument.nominalStructure.all (fun member => member.choiceScopes.head?.any (·.operation == .any)))
  let status ← SourceNominalMember.evaluateChoice? argument.nominalStructure member
  return (FactStatus.ofBool (subject.value == some actor)).and (scope.and status)

private def heritageRaw22 (scope site relic other : FactStatus) : Option FactStatus :=
  heritageStatus22 scope protectHeritage.state fun member => do
    let head ← member.headBinding.bind SourceBinding.object?
    return if head.value == protectHeritage.historicSites then site
      else if head.value == protectHeritage.relic then relic else other

#guard protectHeritage.protectionKind == .duty
#guard heritageRaw22 .established .established .negated .negated == some .established
#guard heritageRaw22 .established .negated .established .negated == some .established
#guard heritageRaw22 .established .negated .negated .established == some .established
#guard heritageRaw22 .established .negated .negated .undetermined == some .undetermined
#guard heritageRaw22 .established .negated .negated .negated == some .negated

private def heritageObject22 (scope : FactStatus) (actor object : ObjectId)
    (category : ObjectId → ObjectId → FactStatus)
    (facet : ObjectId → ObjectId → ObjectId → FactStatus) : Option FactStatus :=
  heritageStatus22 scope actor fun member => do
    let frame ← member.frame?
    let required := frame.qualifications.filter fun edge =>
      [UD.DepRel.amod,.nmod].contains edge.role
    return (category object frame.head).and
      (FactStatus.all (required.map (fun edge => facet object frame.head edge.modifier.value)))

private def culturalList :=
  "文学艺术事业、新闻广播电视事业、出版发行事业、图书馆博物馆文化馆和其他文化事业"

private def spansOf (row : SentenceProjection) (text : String) :=
  row.tree.constituentSpans.filter fun part =>
    ((row.source.quotation.drop part.span.1).take (part.span.2 - part.span.1)).toString == text

#guard (sentences.filter (·.source.provision.paragraph == "1")).all fun row =>
  (spansOf row "为人民服务、为社会主义服务的").any (fun modifier =>
    modifier.parent.isSome && (spansOf row culturalList).any (·.parent == modifier.parent)) &&
  row.tree.subtrees.any fun part =>
    part.value.cat.review.any fun review =>
      review.scope.any fun entry => entry.1 == "句法候选（非默认）"

private def goalsFor (choice : Option Lean.Name) (which : ObjectId) : Option (Option FactStatus) :=
  (developCulture.narrowerGoals.query.evaluate (⟨choice, developCulture.state, fun _ goal _ =>
    if goal == developCulture.peopleService then .established else .undetermined⟩ :
      ScopedModifierGoalsCase)).toOption.bind
    (fun rows => (rows.find? (·.1 == which)).map Prod.snd)

#guard goalsFor none developCulture.museum == some (some .undetermined)
#guard goalsFor (some `onlyLiterature) developCulture.museum == some none
#guard goalsFor (some `onlyLiterature) developCulture.literatureArts == some (some .undetermined)
#guard goalsFor none developCulture.publicCulture == none
#guard goalsFor (some `unknown) developCulture.museum == none

-- Check actual per-member evidence, both named recipients and the nested
-- library / museum / culture center list, without choosing them in the query.
#guard
  let all := developCulture.narrowerGoals.query.evaluate (⟨none, developCulture.state,
    fun _ action recipient =>
      if (action, recipient) == (developCulture.peopleService, developCulture.people) ||
        (action, recipient) == (developCulture.socialismService, developCulture.socialistGoal)
      then .established else .negated⟩ : ScopedModifierGoalsCase)
  all.toOption == some (developCulture.serviceScope.map (fun frame => (frame.head, some .established)))

#guard
  (developCulture.narrowerGoals.query.evaluate (⟨none, ⟨"wrong-actor"⟩,
    fun _ _ _ => .established⟩ : ScopedModifierGoalsCase)).toOption == some []


private def duty (site artifact precious other important : FactStatus) :=
  heritageStatus22 .established protectHeritage.state fun member => do
    let frame ← member.frame?
    let evidence := fun key => if key == protectHeritage.historicSites then site
      else if key == protectHeritage.relic then artifact
      else if key == protectHeritage.precious then precious
      else if key == protectHeritage.heritage then other
      else if key == protectHeritage.important then important else .negated
    let adjectives := frame.qualifications.filter (·.role == .amod)
    return (evidence frame.head).and (FactStatus.all (adjectives.map (fun q => evidence q.modifier.value)))

#guard duty .negated .established .undetermined .negated .established == some .undetermined
#guard duty .negated .established .negated .established .negated == some .negated
#guard duty .negated .negated .established .established .established == some .established
#guard duty .established .negated .negated .negated .negated == some .established

private def misattach (tree : ClauseTree ReviewTypeBinding) : ClauseTree ReviewTypeBinding :=
  tree.fold fun label children =>
    let value := String.join (children.flatMap fun (child : ClauseTree ReviewTypeBinding) =>
      child.components.map (·.text))
    let note := label.cat.note.getD { description := "" }
    let shifted := if note.syntaxRef == some `literatureOnly then some { note with syntaxRef := none }
      else if value == "出版发行事业" then some { note with syntaxRef := some `literatureOnly }
      else label.cat.note
    let result := match label with
      | .phrase category relation => .phrase { category with note := shifted } relation
      | _ => label
    RoseTree.node result children
#guard
  let original := developCulture.syntax
  let wrong := misattach original
  (original.components.map (·.text)) == (wrong.components.map (·.text)) &&
  wrong.syntaxReferenceProblems.isEmpty &&
  match ({ developCulture.narrowerGoals.query with originCertificate := none, tree := wrong }).evaluate
    (⟨some `onlyLiterature⟩ : SyntaxChoiceCase) with
  | .error .invalidCandidateTree => true
  | _ => false

-- Project the actual native member reports for independent assertions.
-- No source membership, action, or qualification is supplied by this test.
private def coverage (party : ObjectId)
    (evidence : ObjectId → ObjectId → ObjectId → FactStatus) :
    Option (List (NKind × ObjectId × ObjectId × FactStatus)) := do
  let rows ← (developCulture.actions.query.evaluate
    (⟨party, .dependency .obj, fun frame member =>
      Observation.predicateMemberQualifications frame member evidence, none⟩ : PredicateMemberCase)).toOption
  let grouped ← rows.mapM fun (frame, members) => do
    let action ← frame.predicate
    members.mapM fun report => do
      let target ← report.member.value
      return (developCulture.modality, action, target, report.status)
  return grouped.flatten

#guard (coverage developCulture.state (fun _ _ _ => .established)).any fun rows =>
  rows.filterMap (fun (kind, action, target, _) =>
    if kind == .duty && action == developCulture.conductCulture then some target else none)
    == [developCulture.publicCulture]
#guard (protectHeritage.termEntries.get.any fun e => e.declaresTerm && e.spelling == "历史文化遗产")

#guard (coverage developCulture.state
  (fun action obj feature =>
    if action == developCulture.conductCulture && obj == developCulture.publicCulture &&
      feature == developCulture.massScope then .undetermined else .established)).any fun rows =>
  rows.filter (fun entry => entry.2.2.2 == .undetermined) ==
  [(.duty, developCulture.conductCulture, developCulture.publicCulture, .undetermined)]

private def testedRelic : ObjectId := ⟨"case.relic"⟩
private def relicDuty (matching : Bool) (value : FactStatus) :=
  heritageObject22 .established protectHeritage.state testedRelic
    (fun id kind => if id == testedRelic && kind == protectHeritage.relic then .established else .negated)
    (fun id kind facet =>
      if matching && id == testedRelic && kind == protectHeritage.relic &&
        facet == protectHeritage.precious then value else .negated)

#guard relicDuty true .established == some .established
#guard relicDuty true .undetermined == some .undetermined
#guard relicDuty false .established == some .negated

#guard sentences.all fun row => String.join (Tree.tokens row.tree) == row.source.quotation
open developCulture in
#guard serviceScope.map (fun frame => (frame.head, frame.qualifiers)) == [(literatureArts, [literature, art]),
    (newsAndBroadcast, [news, radio, television]), (publishing, [publish, distribute]),
    (library, []), (museum, []), (culturalCenter, []),
    (otherCulture, [openCultural, culturalDomain])]
open developCulture in
#guard serviceScope.map (·.head) == [literatureArts, newsAndBroadcast, publishing, library, museum, culturalCenter, otherCulture] &&
  goals.map (fun frame => ((frame.singleBindingAt? .obl).bind (·.value), frame.predicate)) ==
    [(some GeneralPrinciple.popularSovereignty.holder, some peopleService),
     (some GeneralPrinciple.stateNature.ideology, some socialismService)]
open developCulture in
#guard serviceScope.all fun member =>
  goals.all fun frame =>
    let missing := member.head
    let service := frame.predicate
    let recipient := (frame.singleBindingAt? .obl).bind (·.value)
    let evidence := fun target act who =>
      if target == missing && some act == service && some who == recipient then FactStatus.undetermined
      else if goals.any (fun goal => goal.predicate == some act &&
        (goal.singleBindingAt? .obl).bind (·.value) == some who) then .established else .negated
    match narrowerGoals.query.evaluate (⟨none, state, evidence⟩ : ScopedModifierGoalsCase) with
    | .ok rows => rows.map (·.1) == serviceScope.map (·.head) &&
        rows.filter (·.2 != some .established) == [(missing, some .undetermined)]
    | _ => false
open developCulture in
#guard (narrowerGoals.query.evaluate (⟨none, ⟨"other"⟩, fun _ _ _ => .established⟩ : ScopedModifierGoalsCase)).toOption == some []
open developCulture in
#guard coverage ⟨"other"⟩ (fun _ _ _ => .established) == some [] && venues.all fun missing =>
  (coverage state (fun action obj key =>
    if action == developServices && obj == missing && key == missing then .undetermined
    else .established)).any fun rows => rows.filter (·.2.2.2 != .established) ==
      [(.duty, developServices, missing, .undetermined)]
open developCulture in
#guard [(literatureArts, [literature, art]), (newsAndBroadcast, [news, radio, television]),
    (publishing, [publish, distribute]), (otherCulture, [openCultural, culturalDomain])].all fun (obj, parts) =>
  parts.all fun missing =>
    (coverage state (fun _ target key => if target == obj && key == missing then .negated else .established)).any fun rows =>
      rows.filter (·.2.2.2 != .established) == [(.duty, developServices, obj, .negated)]

open protectHeritage in
private def protectionOn (who : ObjectId) (target missing : ObjectId) :=
  heritageObject22 .established who testedRelic
    (fun obj kind => if obj == testedRelic && kind == target then .established else .negated)
    (fun obj kind key => if obj != testedRelic || kind != target then .negated
                          else if key == missing then .undetermined else .established)
open protectHeritage in
#guard protectionOn state historicSites precious == some .established &&
  protectionOn state relic important == some .established &&
  protectionOn state protectHeritage.heritage precious == some .established &&
  protectionOn ⟨"other"⟩ historicSites precious == some .negated &&
  [important, historicalCharacter, culturalCharacter].all fun key =>
    protectionOn state protectHeritage.heritage key == some .undetermined

-- Actual grouping and every independent three-valued branch.
#guard article22.retainedEditions.all fun edition =>
  (protectHeritage.protectionFrame.queryAt edition).any fun q =>
    q.value.modality? == some .duty &&
    (q.value.argumentAt? .obj).any fun argument =>
      argument.nominalFrames.map (·.head) ==
        [protectHeritage.historicSites,protectHeritage.relic,protectHeritage.heritage] &&
      argument.nominalStructure.all (fun member => member.choiceScopes.head?.any (·.operation == .any)) &&
      let states := [FactStatus.established,.negated,.undetermined]
      states.all fun a => states.all fun b => states.all fun c =>
        SourceNominalMember.evaluateChoice? argument.nominalStructure (fun member => do
          let head ← member.headBinding.bind SourceBinding.object?
          return if head.value == protectHeritage.historicSites then a
            else if head.value == protectHeritage.relic then b else c) == some (a.or (b.or c))

#guard
  let q := protectHeritage.protectionFrame.query
  let changed : ClauseTree ReviewTypeBinding := q.tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.dependency == some .obj then node.withDependency .obl else node
  let modified := {q with originCertificate := none, tree := changed}
  q.tree.components.map (·.text) == changed.components.map (·.text) &&
    (modified.evaluate (PredicateMemberCase.mk protectHeritage.state (.dependency .obj)
      (fun _ _ => .established) none)).toOption.isNone
CNLAW-END-TESTS -/
