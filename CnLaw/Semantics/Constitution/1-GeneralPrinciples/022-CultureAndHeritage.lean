import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 宪法总纲：文化事业与历史文化遗产

区分发展各类文化事业、开展群众性文化活动和保护历史文化遗产。
服务目标不直接构成准入条件；遗产保护并不替代个案认定或文物登记。
-/
namespace CnLaw.Semantics.Constitution.CultureAndHeritage
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article22
  retained_from .enacted1982
  where
  | S developCulture source 22 "1"
    -- AI 层级原文：句子｜国家发展为人民服务、为社会主义服务的文学艺术事业、新闻广播电视事业、出版发行事业、图书馆博物馆文化馆和其他文化事业，开展群众性的文化活动。
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state =>
        { explanation := "发展事业、开展活动的共同国家主体，不直接指定执行机关。" }
    | VERB as actions model modality : NKind := .duty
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
          | NOUN as serviceScope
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
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«022-CultureAndHeritage»
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»

open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax CnLaw.Syntax.Static CnLaw.LegalModel
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.Tests.Sources
open CnLaw.Semantics.Constitution.CultureAndHeritage
open CnLaw.Semantics.Constitution.GeneralPrinciple CnLaw.Semantics.Constitution.EthnicRelations
private def articles22 := [article1,article2,article4,article22]
private def sites22 := (HistoricalCorpus.checkedSites articles22 article22).getD []
#guard sites22.length == 12
#guard (sites22.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sites22.filter (·.source.provision.paragraph == "1")).length == 6
#guard (sites22.filter (·.source.provision.paragraph == "2")).length == 6
#guard (HistoricalCorpus.checkedSites articles22 article22).isSome

private def field22 (e : Edition) (owner name : Lean.Name) : Option ObjectId := do
  let db ← (History.registryFor articles22).toOption
  let s ← (db.atEdition (article22.key owner) e).toOption
  let q ← (query s name).toOption
  q.cursor.identity.orElse (fun _ => q.cursor.objectId.toOption)
private def present22 (e : Edition) (owner name : Lean.Name) : Bool := (show Option Bool from do
  let db ← (History.registryFor articles22).toOption
  let s ← (db.atEdition (article22.key owner) e).toOption
  return (query s name).toOption.isSome).getD false
private def term22 (e : Edition) (owner name : Lean.Name) : Option (String × String) := do
  let db ← (History.registryFor articles22).toOption
  let s ← (db.atEdition (article22.key owner) e).toOption
  let term ← (s.term name).toOption
  return (term.spelling,s.record.site.source.provision.edition)
private def damaged22 (e : Edition) (owner name : Lean.Name) : Bool := (show Option Bool from do
  let db ← (History.registryFor articles22).toOption
  let s ← (db.atEdition (article22.key owner) e).toOption
  let q ← (query s name).toOption
  let rows := s.record.tree.rows.zipIdx.map fun (r,i) =>
    if i == q.id then {r with value := none, names := [], grammar.references := []} else r
  let tree ← certify rows
  return tree.index.text == s.record.tree.index.text && !validate s s.record.site rows).getD false

private def id22 (s : String) : ObjectId := ⟨"cn.constitution.art22." ++ s⟩
private def state22 : ObjectId := ⟨"cn-prc"⟩
private def states22 : List FactStatus := [.established,.negated,.undetermined]
private def venues22 := [id22 "library",id22 "museum",id22 "culturalCenter"]
private def corpusMembers22 := [id22 "literatureArts",id22 "newsAndBroadcast",id22 "publishing"] ++ venues22 ++ [id22 "otherCulture"]
private def facets22 : List (ObjectId × List ObjectId) :=
  [(id22 "literatureArts",[id22 "literature",id22 "art"]),(id22 "newsAndBroadcast",[id22 "news",id22 "radio",id22 "television"]),
   (id22 "publishing",[id22 "publishingAction",id22 "distributionAction"]),
   (id22 "library",[]),(id22 "museum",[]),(id22 "culturalCenter",[]),
   (id22 "otherCulture",[id22 "otherCulturalCategory",id22 "culturalDomain"])]
#guard venues22.eraseDups.length == 3
#guard (show Option Bool from do
  let db ← (History.registryFor articles22).toOption
  let development ← (db.atEdition (article22.key `developCulture) .amended2018).toOption
  let protection ← (db.atEdition (article22.key `protectHeritage) .amended2018).toOption
  return (← (query development `developCulture.modality).toOption).cursor.modality == some .duty &&
    (← (query protection `protectHeritage.protectionKind).toOption).cursor.modality == some .duty).getD false
#guard term22 .enacted1982 `protectHeritage `protectHeritage.heritageTerm == some ("历史文化遗产","1982-12-04")

-- The actual object's checked grouping supplies the three-valued choice;
-- member qualifications and evidence remain independent.
private def heritage22 (e : Edition) (scope : FactStatus) (actor : ObjectId)
    (memberStatus : ObjectId → List SourceQualificationOccurrence → FactStatus) : Option FactStatus := do
  let db ← (History.registryFor articles22).toOption
  let s ← (db.atEdition (article22.key `protectHeritage) e).toOption
  let action := (← (query s `protectHeritage.protectionKind).toOption).cursor
  let frame ← action.predication.toOption
  let targets ← frame.targets.toOption
  let actual := targets.map (·.head.identity)
  guard (actual == [some (id22 "historicSites"),some (id22 "relic"),some (id22 "heritage")] && frame.modality == some .duty)
  let grouping ← frame.object.node.row.group
  guard (grouping == .any)
  let subject ← frame.subject.objectId.toOption
  let statuses ← targets.mapM fun target => do
    let (head,edges) ← target.member.qualifiedConditionObject.toOption
    return memberStatus head.identity edges
  let first :: rest := statuses | none
  return (FactStatus.ofBool (actor == subject)).and (scope.and (grouping.evaluate first rest))
private def rawHeritage22 (site relic other : FactStatus) :=
  heritage22 .amended2018 .established state22 (fun member _ => if member == id22 "historicSites" then site else if member == id22 "relic" then relic else other)
#guard rawHeritage22 .established .negated .negated == some .established
#guard rawHeritage22 .negated .established .negated == some .established
#guard rawHeritage22 .negated .negated .established == some .established
#guard rawHeritage22 .negated .negated .undetermined == some .undetermined
#guard rawHeritage22 .negated .negated .negated == some .negated
private def duty22 (site artifact precious other important : FactStatus) :=
  heritage22 .amended2018 .established state22 fun member edges =>
    let evidence := fun key => if key == id22 "historicSites" then site else if key == id22 "relic" then artifact
      else if key == id22 "precious" then precious else if key == id22 "heritage" then other
      else if key == id22 "important" then important else .negated
    (evidence member).and (FactStatus.all ((edges.filter (·.relation == .amod)).map (fun q => evidence q.member.identity)))
#guard duty22 .negated .established .undetermined .negated .established == some .undetermined
#guard duty22 .negated .established .negated .established .negated == some .negated
#guard duty22 .negated .negated .established .established .established == some .established
#guard duty22 .established .negated .negated .negated .negated == some .established
private def objectDuty22 (actor category missing : ObjectId) (value : FactStatus) :=
  heritage22 .amended2018 .established actor fun member edges =>
    (FactStatus.ofBool (member == category)).and (FactStatus.all ((edges.filter (fun q => [.amod,.nmod].contains q.relation)).map
      (fun q => if q.member.identity == missing then value else .established)))
#guard objectDuty22 state22 (id22 "relic") (id22 "precious") .established == some .established
#guard objectDuty22 state22 (id22 "relic") (id22 "precious") .undetermined == some .undetermined
#guard objectDuty22 state22 (id22 "relic") (id22 "precious") .negated == some .negated
#guard objectDuty22 state22 (id22 "historicSites") (id22 "precious") .undetermined == some .established &&
  objectDuty22 state22 (id22 "relic") (id22 "important") .undetermined == some .established &&
  objectDuty22 state22 (id22 "heritage") (id22 "precious") .undetermined == some .established &&
  objectDuty22 ⟨"other"⟩ (id22 "historicSites") (id22 "precious") .undetermined == some .negated &&
  [id22 "important",id22 "historicalCharacter",id22 "heritageCulturalCharacter"].all fun missing =>
    objectDuty22 state22 (id22 "heritage") missing .undetermined == some .undetermined
#guard History.supportedEditions.all fun e => states22.all fun a => states22.all fun b => states22.all fun c =>
  heritage22 e .established state22 (fun member _ => if member == id22 "historicSites" then a else if member == id22 "relic" then b else c) == some (a.or (b.or c))

private def scopeMembers22 (e : Edition) : Option (List (ObjectId × List ObjectId)) := do
  let db ← (History.registryFor articles22).toOption
  let s ← (db.atEdition (article22.key `developCulture) e).toOption
  let verb := (← (query s `developCulture.developServices).toOption).cursor
  let p ← verb.predication.toOption
  let targets ← p.targets.toOption
  targets.mapM fun target => do
    let (head,edges) ← target.member.qualifiedConditionObject.toOption
    return (head.identity,edges.map (·.member.identity))
#guard History.supportedEditions.all fun e => scopeMembers22 e == some facets22

private def goalRows22 (e : Edition) (choice : Option Lean.Name) (actor : ObjectId)
    (ev : ObjectId → ObjectId → ObjectId → FactStatus) : Option (List (ObjectId × Option FactStatus)) := do
  let db ← (History.registryFor articles22).toOption
  let s ← (db.atEdition (article22.key `developCulture) e).toOption
  let verb := (← (query s `developCulture.developServices).toOption).cursor
  let frame ← verb.predication.toOption
  let subject ← frame.subject.objectId.toOption
  let targets ← (frame.targetsFor choice).toOption
  if subject != actor then return []
  targets.mapM fun target => do
    let item ← target.head.objectId.toOption
    let clauses := target.nominalAttachments.filter (·.node.row.grammar.dependency == some .acl)
    match clauses with
    | [] => return (item,none)
    | [clause] =>
      let embedded ← clause.relativePredications.toOption
      guard (embedded.map (·.predicate.identity) == [some (id22 "peopleService"),some (id22 "socialismService")])
      let values ← embedded.mapM fun content => do
        let action ← content.predicate.objectId.toOption
        let [oblique] := content.obliques | none
        let some (_,recipient) := oblique.adposition .obl | none
        let who ← recipient.objectId.toOption
        let key : FactKey ObjectId := ⟨s.record.site,content.predicate.id,item,.relation item action who⟩
        return key.read [(key,ev item action who)]
      return (item,some (FactStatus.all values))
    | _ => none
private def goals22 (choice : Option Lean.Name) (which : ObjectId) : Option (Option FactStatus) :=
  (goalRows22 .amended2018 choice state22 (fun _ goal _ => if goal == id22 "peopleService" then .established else .undetermined)).bind (fun rows => (rows.find? (·.1 == which)).map Prod.snd)
#guard goals22 none (id22 "museum") == some (some .undetermined)
#guard goals22 (some `onlyLiterature) (id22 "museum") == some none
#guard goals22 (some `onlyLiterature) (id22 "literatureArts") == some (some .undetermined)
#guard goals22 none (id22 "publicCulture") == none
#guard goals22 (some `unknown) (id22 "museum") == none
#guard goalRows22 .amended2018 none state22 (fun _ action recipient =>
  if action == id22 "peopleService" && recipient == ⟨"cn.constitution.people"⟩ ||
     action == id22 "socialismService" && recipient == ⟨"cn.constitution.socialism"⟩ then .established else .negated) ==
  some (corpusMembers22.map fun item => (item,some .established))
#guard goalRows22 .amended2018 none ⟨"wrong-actor"⟩ (fun _ _ _ => .established) == some []
#guard goalRows22 .amended2018 none ⟨"other"⟩ (fun _ _ _ => .established) == some []
#guard corpusMembers22.all fun item => [id22 "peopleService",id22 "socialismService"].all fun goal =>
  (goalRows22 .amended2018 none state22 (fun target action _ => if target == item && action == goal then .undetermined else .established)).any fun rows =>
    rows.map (·.1) == corpusMembers22 && rows.filter (·.2 != some .established) == [(item,some .undetermined)]

private def coverage22 (actor : ObjectId) (ev : ObjectId → ObjectId → ObjectId → FactStatus) : Option (List (NKind × ObjectId × ObjectId × FactStatus)) := do
  let db ← (History.registryFor articles22).toOption
  let s ← (db.atEdition (article22.key `developCulture) .amended2018).toOption
  let mut output := []
  for name in [`developCulture.developServices,`developCulture.conductCulture] do
    let verb := (← (query s name).toOption).cursor
    let p ← verb.predication.toOption
    let who ← p.subject.objectId.toOption
    if who != actor then continue
    let kind ← p.modality
    let action ← verb.objectId.toOption
    for target in ← p.targets.toOption do
      let (head,edges) ← target.member.qualifiedConditionObject.toOption
      let evidence := if edges.isEmpty then ev action head.identity head.identity else FactStatus.all (edges.map (fun q => ev action head.identity q.member.identity))
      output := output ++ [(kind,action,head.identity,evidence)]
  return output
#guard (coverage22 state22 (fun _ _ _ => .established)).any fun rows => rows.filterMap (fun (kind,act,target,_) =>
  if kind == .duty && act == id22 "conductCulturalActivities" then some target else none) == [id22 "publicCulture"]
#guard (coverage22 state22 (fun act item feature => if act == id22 "conductCulturalActivities" && item == id22 "publicCulture" && feature == id22 "massCultureScope" then .undetermined else .established)).any fun rows =>
  rows.filter (fun entry => entry.2.2.2 == .undetermined) == [(.duty,id22 "conductCulturalActivities",id22 "publicCulture",.undetermined)]
#guard coverage22 ⟨"other"⟩ (fun _ _ _ => .established) == some [] && venues22.all fun missing =>
  (coverage22 state22 (fun action obj feature => if action == id22 "developCulturalServices" && obj == missing && feature == missing then .undetermined else .established)).any fun rows =>
    rows.filter (·.2.2.2 != .established) == [(.duty,id22 "developCulturalServices",missing,.undetermined)]
#guard facets22.all fun (item,parts) => parts.all fun missing =>
  (coverage22 state22 (fun _ target feature => if target == item && feature == missing then .negated else .established)).any fun rows =>
    rows.filter (·.2.2.2 != .established) == [(.duty,id22 "developCulturalServices",item,.negated)]

private def altered22 (e : Edition) (owner verbName : Lean.Name) (mode : Nat) : Bool := (show Option Bool from do
  let db ← (History.registryFor articles22).toOption
  let key := article22.key owner
  let s ← (db.atEdition key e).toOption
  let v := (← (query s verbName).toOption).cursor
  let p ← v.predication.toOption
  let rows := if mode == 0 then s.record.tree.rows.zipIdx.map (fun (r,i) => if i == p.object.id then {r with grammar.dependency := some .obl} else r)
    else s.record.tree.rows.map fun r =>
      if r.grammar.details.syntaxRef == some `literatureOnly then {r with grammar.details.syntaxRef := none} else r
  let tree ← certify rows
  guard (tree.index.text == s.record.tree.index.text && !validate s s.record.site rows)
  let override (id : ProvisionId) (epoch : Edition) : Except Failure (CnLaw.Syntax.Static.Record Label Bindings) :=
    if id == key && epoch == e then .ok ⟨s.record.site,tree⟩ else db.record id epoch
  let modified : Registry Edition := {db with record := override}
  let bad ← (modified.atEdition key e).toOption
  let verb := (← (query bad verbName).toOption).cursor
  if mode == 0 then return verb.predication.toOption.isNone
  let frame ← verb.predication.toOption
  return (frame.targetsFor (some `onlyLiterature)).toOption.isNone).getD false
#guard altered22 .amended2018 `protectHeritage `protectHeritage.protectionKind 0
#guard altered22 .amended2018 `developCulture `developCulture.developServices 1
#guard History.supportedEditions.all fun e => (show Option Bool from do
  let db ← (History.registryFor articles22).toOption
  let s ← (db.atEdition (article22.key `developCulture) e).toOption
  let [choice] ← s.attachments.toOption | none
  let parent ← choice.host.parent?
  let [prior] := choice.prior | none
  guard (parent.children.any (fun children => children.any (·.id == prior.id)) && !choice.reason.trimAscii.isEmpty &&
    choice.host.spelling == "为人民服务、为社会主义服务的" && choice.target.spelling == "文学艺术事业")
  let publishing := (← (query s `developCulture.publishing).toOption).cursor
  let publication ← publishing.parent?
  let changed := s.record.tree.rows.zipIdx.map fun (r,i) => if i == choice.target.id then {r with grammar.details.syntaxRef := none}
    else if i == publication.id then {r with grammar.details.syntaxRef := some `literatureOnly} else r
  let tree ← certify changed
  return tree.index.text == s.record.tree.index.text && !validate s s.record.site changed).getD false


-- Old #13: exact same-parent scope in all retained editions, and the
-- declared candidate really is non-default (default all, alternate one).
#guard History.supportedEditions.all fun e => (show Option Bool from do
  let db ← (History.registryFor articles22).toOption
  let s ← (db.atEdition (article22.key `developCulture) e).toOption
  let [choice] ← s.attachments.toOption | none
  let [prior] := choice.prior | none
  let host ← choice.host.parent?
  let listParent ← prior.parent?
  guard (host.id == listParent.id && prior.spelling == "文学艺术事业、新闻广播电视事业、出版发行事业、图书馆博物馆文化馆和其他文化事业" &&
    choice.host.spelling == "为人民服务、为社会主义服务的" && choice.target.spelling == "文学艺术事业")
  let d ← goalRows22 e none state22 (fun _ _ _ => .established)
  let a ← goalRows22 e (some `onlyLiterature) state22 (fun _ _ _ => .established)
  return d == corpusMembers22.map (fun member => (member,some .established)) &&
    a == corpusMembers22.map (fun member => (member,if member == id22 "literatureArts" then some .established else none))).getD false

-- Old #25: a moved syntax reference can remain a locally well-formed
-- recorded spelling; nevertheless evaluation must not accept it as the
-- previously registered reading of this authoritative selected source.
-- The external exact-source validation and actual selected query are both
-- tested (not only the difference of rows).
#guard (show Option Bool from do
  let db ← (History.registryFor articles22).toOption
  let key := article22.key `developCulture
  let e := Edition.amended2018
  let s ← (db.atEdition key e).toOption
  let [choice] ← s.attachments.toOption | none
  let publishing := (← (query s `developCulture.publishing).toOption).cursor
  let publication ← publishing.parent?
  let changed := s.record.tree.rows.zipIdx.map fun (r,i) => if i == choice.target.id then
    {r with grammar.details.syntaxRef := none}
    else if i == publication.id then {r with grammar.details.syntaxRef := some `literatureOnly} else r
  let tree ← certify changed
  guard (tree.index.text == s.record.tree.index.text && !validate s s.record.site changed)
  let refs := changed.filter (fun row => row.grammar.details.syntaxRef == some `literatureOnly)
  guard (refs.length == 1)
  let original := (← (query s `developCulture.developServices).toOption).cursor
  let frame ← original.predication.toOption
  let selected ← (frame.targetsFor (some `onlyLiterature)).toOption
  return ((selected.filter (fun target => target.nominalAttachments.any (·.node.row.grammar.dependency == some .acl))).map (·.head.identity)) == [some (id22 "literatureArts")]).getD false
CNLAW-END-TESTS -/
