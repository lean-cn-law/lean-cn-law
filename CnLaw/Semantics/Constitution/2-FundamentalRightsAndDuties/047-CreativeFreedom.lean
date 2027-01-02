import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions
/-!
# 宪法第二章：科学文化自由与对创造性工作的鼓励和帮助

前句的活动自由不以证明工作有益于人民为前提。后句的「有益于人民」
限定创造性工作，不是对公民本人的附加分类。「鼓励」与「帮助」均
须输出；相关领域及有益性、创造性必须对应同一公民的同一工作。
-/
namespace CnLaw.Semantics.Constitution.CreativeFreedom
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel






formalized_article article47
  retained_from .enacted1982
  where
  | S culturalFreedoms source 47 "1" model freedomRule
    | NOUN .nsubj condition citizen
      | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as country =>
          { explanation := "按我国公民身份核对。" }
      | NOUN "公民" =>
          use_term protectListedOwnership.citizenTerm =>
            model citizen := protectListedOwnership.citizen =>
              { explanation := "复用宪法中的公民身份，不把从事特定工作当作国籍标准。" }
    | VERB
      | VERB "有" => model ascription : NormativeAscription := .ascribes => { explanation := "公民具备本句自由；不另要求取得鼓励帮助。" }
      | NOUN .obj
        | VERB .adjunction .acl
          | VERB "进行" =>
              model undertake : ObjectId := ⟨"cn.constitution.art47.undertake"⟩ =>
                { explanation := "涵盖分别列出的活动，不等同于活动已经发生。" }
          | NOUN .obj
            | NOUN
              | NOUN "科学" .nmod => model science := scienceAndTechnology.science
              | NOUN "研究" =>
                  model research := scienceAndTechnology.research =>
                    { explanation := "研究不同于其结果；这里保护进行研究的自由。" }
            | PUNCT "、"
            | NOUN .conj
              | NOUN .nmod
                | NOUN "文学" => model literature := developCulture.literature => { explanation := "与艺术共用创作中心语。" }
                | NOUN "艺术" .conj => model art := developCulture.art => { explanation := "与文学并列。" }
              | NOUN "创作" =>
                  model creation : ObjectId := ⟨"cn.constitution.art47.creation"⟩ =>
                    { explanation := "文学艺术创作是单列的自由。" }
            | CCONJ "和", { explanation := "三类活动并列。" }
            | NOUN .conj
              | DET "其他" .det, { explanation := "限定开放项。", value := .term culturalFreedoms.otherCulturalActivity }
              | NOUN
                | NOUN "文化" .nmod => model culture := developCulture.culturalDomain =>
                  { explanation := "限定剩余活动是文化活动。" }
                | NOUN "活动" =>
                    model otherCulturalActivity : ObjectId := ⟨"cn.constitution.art47.otherCulturalActivity"⟩ =>
                      { explanation := "需要有关活动属于文化活动的证据；不因开放列举无限扩张。" }
          | PART "的", { explanation := "三类活动均属自由范围。", value := .term culturalFreedoms.freedom }
        | NOUN "自由" =>
            model freedom : NKind := .right =>
              { explanation := "确认三类活动自由，不附后句的有益性要求。" }
    | PUNCT "。"
  | S encourageCreativeWork source 47 "1" model supportRule
    | NOUN .nsubj condition state
      | NOUN "国家" => use_term protectionAndRelations.stateActorTerm as state =>
          { explanation := "国家是本句的规范主体，不由此指定具体实施机关。" }
    | ADP .adjunction .obl
      | ADP "对于", { explanation := "指向符合两项修饰的工作。", value := .term encourageCreativeWork.work }
      | NOUN .obl
        | NOUN .adjunction .nmod
          | NOUN
            | VERB .adjunction .acl
              | VERB "从事" =>
                  model engaged : ObjectId := ⟨"cn.constitution.art47.engaged"⟩ =>
                    { explanation := "须是该公民从事所列或有据的其他文化事业。" }
              | NOUN .obj .any as fields
                | NOUN "教育" =>
                    model education := developEducation.educationDomain =>
                      { explanation := "教育作为从事领域，非验证教育资格。" }
                | PUNCT "、"
                | NOUN "科学" .conj =>
                    model science := scienceAndTechnology.science =>
                      { explanation := "科学作为从事领域。" }
                | PUNCT "、"
                | NOUN "技术" .conj =>
                    model technology := scienceAndTechnology.technicalCharacter =>
                      { explanation := "技术作为从事领域。" }
                | PUNCT "、"
                | NOUN "文学" .conj =>
                    model literature := developCulture.literature =>
                      { explanation := "文学作为从事领域。" }
                | PUNCT "、"
                | NOUN "艺术" .conj => model art := developCulture.art => { explanation := "艺术作为从事领域。" }
                | CCONJ "和", { explanation := "从事领域并列。", value := .term encourageCreativeWork.fields }
                | NOUN .conj
                  | DET "其他" .det,
                    { explanation := "限定开放事业范围。", value := .term encourageCreativeWork.otherUndertaking }
                  | NOUN use_term publicManagement.culturalAffairs
                    | NOUN "文化" .nmod,
                      { explanation := "限定剩余事业范围是文化。", value := .term developCulture.culturalDomain }
                    | NOUN "事业" =>
                        model otherUndertaking : ObjectId := ⟨"cn.constitution.art47.otherUndertaking"⟩ =>
                          { explanation := "其他文化事业须另有适用证据，不限于前列五项。" }
              | PART "的", { explanation := "从事所列事业的公民。", value := .term encourageCreativeWork.holder }
            | NOUN condition holder
              | NOUN "公民" =>
                  use_term protectListedOwnership.citizenTerm =>
                    model holder := protectListedOwnership.citizen =>
                      { explanation := "复用宪法中的公民身份，不把从事特定工作当作国籍标准。" }
          | PART "的", { explanation := "工作归属于该公民。", value := .term encourageCreativeWork.work }
        | NOUN
          | VERB .adjunction .acl condition benefit
            | VERB "有益" =>
                model benefit : ObjectId := ⟨"cn.constitution.art47.benefit"⟩ =>
                  { explanation := "所问的创造性工作有益于人民，不是公民本人的身份。" }
            | ADP .adjunction .obl
              | ADP "于", { explanation := "有益关系的受益方。", value := .term encourageCreativeWork.people }
              | NOUN "人民" .obl =>
                  use_term popularSovereignty.peopleTerm as people =>
                    { explanation := "有益关系的受益方。" }
            | PART "的", { explanation := "有益于人民限定工作。", value := .term encourageCreativeWork.work }
          | NOUN
            | ADJ .amod condition creative
              | ADJ "创造性" =>
                  model creative : ObjectId := ⟨"cn.constitution.art47.creative"⟩ =>
                    { explanation := "须核同一工作的创造性。" }
            | NOUN "工作" =>
                model work : ObjectId := ⟨"cn.constitution.art47.work"⟩ =>
                  { explanation := "鼓励和帮助的对象是同一工作。" }
    | PUNCT "，"
    | VERB
      | VERB "给以" => model support : NKind := .duty => { explanation := "两项国家措施共享对象与条件。" }
      | NOUN .obj as measures
        | NOUN "鼓励" =>
            model encouragement : ObjectId := ⟨"cn.constitution.art47.encouragement"⟩ =>
              { explanation := "给予鼓励，不自动认定某一奖项。" }
        | CCONJ "和", { explanation := "鼓励和帮助分项核对。", value := .term encourageCreativeWork.measures }
        | NOUN "帮助" .conj =>
            model assistance : ObjectId := ⟨"cn.constitution.art47.assistance"⟩ =>
              { explanation := "给予帮助，不推定某一金额或拨付。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.CreativeFreedom

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Sources.Geometry
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«047-CreativeFreedom»
import CnLawNational.N.Constitution.S001.Part001
import CnLaw.Semantics.Constitution.Tests.Semantics.InstitutionEvidence
import CnLaw.Semantics.Constitution.Tests.Semantics.ScopeEvidence
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Kernel.Syntax.Compiler.StaticRoster
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«019-Education»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«020-ScienceAndTechnology»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«022-CultureAndHeritage»
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

open CnLaw.Semantics.Constitution.Tests.Sources

namespace VerifiedRight47
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.Semantics.Constitution
open Tests.InstitutionEvidence Tests CreativeFreedom
private def inputsWithoutFirstSource := [GeneralPrinciple.article1,GeneralPrinciple.article2,EthnicRelations.article4,PrivateProperty.article13,Education.article19,ScienceAndTechnology.article20,CultureAndHeritage.article22,CreativeFreedom.article47]
private def inputs : List (Article Edition Label Bindings) := registered_articles%
private def registry47 := (HistoricalCorpus.registryFor inputs).toOption

#guard HistoricalCorpus.supportedEditions.all fun e => (show Option Bool from do
  let complete ← registry47
  let missing ← (HistoricalCorpus.registryFor inputsWithoutFirstSource).toOption
  let available ← (complete.atEdition (article47.key `encourageCreativeWork) e).toOption
  let absent ← (missing.atEdition (article47.key `encourageCreativeWork) e).toOption
  let actor ← (query available `encourageCreativeWork.state).toOption
  let unavailable ← (query absent `encourageCreativeWork.state).toOption
  return actor.cursor.objectId.toOption == some ⟨"cn-prc"⟩ &&
    unavailable.cursor.objectId.toOption.isNone &&
    available.record.site == absent.record.site).getD false

private def sentences := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article47] article47).getD []
private def national := CnLawNational.N.Constitution.S001.i_110.rules

private structure Liberty where
  country : ObjectId
  holder : ObjectId
  kind : NKind
  verb : ObjectId
  objects : List (ObjectId × List ObjectId)

private def libertyAt (e : Edition) : Option Liberty := do
  let db ← registry47
  let s ← (db.atEdition (article47.key `culturalFreedoms) e).toOption
  let root ← loc s `culturalFreedoms
  let a ← (root.ascribedAction (← loc s `culturalFreedoms.undertake)).toOption
  let holder := a.position.holder
  let [research,creation,other] := pieces (← a.object) | none
  let [_,cultural] ← other.children | none
  let objects ← [research,creation,cultural].mapM fun obj => do
    let facet ← obj.role .nmod
    return (← idAt obj,← (pieces facet).mapM idAt)
  return ⟨← idAt (← holder.role .nmod),← idAt holder,a.position.kind,
    ← idAt (← loc s `culturalFreedoms.undertake),objects⟩

private structure Assistance where
  actor : ObjectId
  kind : NKind
  targets : List ObjectId
  owner : ObjectId
  activity : ObjectId
  fields : List ObjectId
  fieldKeys : List Lean.Name
  useful : ObjectId
  beneficiary : ObjectId
  quality : ObjectId
  work : ObjectId
  plan : CompiledCondition Facts

private def assistance {db : Registry Edition} {k : ProvisionId} (s : Selected db k) :
    Option Assistance := do
  let root ← (query s `encourageCreativeWork).toOption
  let p ← (← loc s `encourageCreativeWork.support).predication.toOption
  let (_,topic) ← (← root.cursor.role .obl).adposition .obl
  let [possessor,qualified] ← topic.children | none
  let [person,_] ← possessor.children | none
  let [engagement,holder] ← person.children | none
  let [engaged,fields,_] ← engagement.children | none
  let [benefit,work] ← qualified.children | none
  let [useful,prep,_] ← benefit.children | none
  let (_,people) ← prep.adposition .obl
  let [quality,item] ← work.children | none
  guard (possessor.node.row.grammar.dependency == some .nmod &&
    fields.node.row.grammar.dependency == some .obj && fields.node.row.group == some .any &&
    [engagement,benefit].all (fun c => c.node.row.grammar.dependency == some .acl &&
      c.node.row.grammar.adjunction) && quality.node.row.grammar.dependency == some .amod)
  let [_,cultural] ← (← (pieces fields).getLast?).children | none
  let [.exported link] := cultural.node.row.grammar.references | none
  let term ← (cultural.resolve link).toOption
  guard (cultural.spelling == "文化事业" && String.join (term.segments.map Cursor.spelling) == cultural.spelling)
  let keys := [`encourageCreativeWork.education,`encourageCreativeWork.science,
    `encourageCreativeWork.technology,`encourageCreativeWork.literature,
    `encourageCreativeWork.art,`encourageCreativeWork.otherUndertaking]
  guard (keys.length == (pieces fields).length)
  for (k,c) in keys.zip (pieces fields) do
    guard ((← loc s k).id == (← c.nominalHead.toOption).id)
  return ⟨← idAt p.subject,← p.modality,← (pieces p.object).mapM idAt,← idAt holder,← idAt engaged,
    ← (pieces fields).mapM idAt,keys,← idAt useful,← idAt people,← idAt quality,← idAt item,
    ← (interpret root).toOption⟩

private def supportAt (e : Edition) := do
  let db ← registry47
  assistance (← (db.atEdition (article47.key `encourageCreativeWork) e).toOption)

private def libertyMembers := ((libertyAt .amended2018).map fun r => r.objects.map (·.1)).getD []
private def supportMembers := ((supportAt .amended2018).map (·.targets)).getD []
#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.map (·.source.quotation)).eraseDups == national.map (·.quote)

#guard HistoricalCorpus.supportedEditions.all fun e => (libertyAt e).any fun r =>
  (supportAt e).any fun a => national.map (·.kind) == [r.kind,a.kind]
#guard libertyMembers.eraseDups.length == 3
#guard supportMembers.eraseDups.length == 2
#guard supportMembers == [(⟨"cn.constitution.art47.encouragement"⟩ : ObjectId),
  (⟨"cn.constitution.art47.assistance"⟩ : ObjectId)]

private def one (x : ObjectId) (s : FactStatus := .established) (y : ObjectId) : FactStatus :=
  if x == y then s else .negated
private def state (id : ObjectId) : FactStatus :=
  if id == (⟨"cn-prc"⟩ : ObjectId) then .established else .negated
private def citizenAndCreative (kind : ObjectId) : FactStatus :=
  if kind == (⟨"cn.constitution.citizen"⟩ : ObjectId) ||
    kind == (⟨"cn.constitution.art47.creative"⟩ : ObjectId) then .established else .negated
private def supportsBenefit (status : FactStatus) (r beneficiary : ObjectId) : FactStatus :=
  if r == (⟨"cn.constitution.art47.benefit"⟩ : ObjectId) &&
    beneficiary == (⟨"cn.constitution.people"⟩ : ObjectId) then status else .negated

-- Actual holder identity and actual member observation are different.
private def libertyQuery (person event : ObjectId) (scope : FactStatus)
    (identity : ObjectId → ObjectId → ObjectId → FactStatus)
    (observe : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) :=

  (libertyAt .amended2018).map fun r =>
    (scope.and (identity person r.country r.holder),r.kind,r.objects.map fun (obj,_) =>
      (obj,observe event person r.verb obj))
private def libertyStatus (status : FactStatus) :=
  libertyQuery ⟨"person"⟩ ⟨"event"⟩ .established
    (fun _ country kind => if country == (⟨"cn-prc"⟩ : ObjectId) &&
      kind == (⟨"cn.constitution.citizen"⟩ : ObjectId) then status else .undetermined)
    (fun _ _ _ _ => .undetermined)
#guard [FactStatus.established, .negated, .undetermined].all fun status =>
  (libertyStatus status).any (fun (actual, _) => actual == status)

private structure CreativeWorkKey where
  citizen : ObjectId
  work : ObjectId
  deriving DecidableEq

private def key : CreativeWorkKey := ⟨⟨"citizen"⟩, ⟨"work"⟩⟩

-- Case observations, not author-side condition logic. Each provider is
-- indexed by the same case and receives the actual source-bound operand.
private def supportQuery (who : CreativeWorkKey) (scope : FactStatus)
    (actor : ObjectId → FactStatus)
    (status : CreativeWorkKey → ObjectId → ObjectId → FactStatus)
    (area : CreativeWorkKey → ObjectId → ObjectId → FactStatus)
    (benefit : CreativeWorkKey → ObjectId → ObjectId → FactStatus)
    (performed : CreativeWorkKey → ObjectId → ObjectId → FactStatus) :

    Option (FactStatus × List (ObjectId × FactStatus)) := do
  let a ← supportAt .amended2018
  let fields := a.fieldKeys.zip (a.fields.map (area who a.activity))
  let facts := [(`encourageCreativeWork.state,actor a.actor),
    (`encourageCreativeWork.holder,status who a.work a.owner),
    (`encourageCreativeWork.creative,status who a.work a.quality),
    (`encourageCreativeWork.benefit,benefit who a.useful a.beneficiary)] ++ fields
  guard (facts.length == a.plan.inputs.length && a.plan.inputs.all (fun k => (facts.lookup k).isSome))
  let due := a.plan.evaluate (fun k => (facts.lookup k).getD .undetermined)
  return (scope.and due,a.targets.map fun target => (target,performed who a.actor target))
private def supportStatus (target : CreativeWorkKey)
    (identity : CreativeWorkKey → ObjectId → FactStatus)
    (activity : CreativeWorkKey → ObjectId → FactStatus)
    (useful : CreativeWorkKey → ObjectId → ObjectId → FactStatus) :=
  (supportQuery target .established state
    (fun who work kind => if work == (⟨"cn.constitution.art47.work"⟩ : ObjectId) then identity who kind else .undetermined)
    (fun who act kind => if act == (⟨"cn.constitution.art47.engaged"⟩ : ObjectId) then activity who kind else .undetermined)
    useful (fun _ _ _ => .undetermined)).map Prod.fst

#guard [(⟨"cn.constitution.art19.educationDomain"⟩ : ObjectId), (⟨"cn.constitution.art20.science"⟩ : ObjectId),
  (⟨"cn.constitution.art20.technicalCharacter"⟩ : ObjectId),
    (⟨"cn.constitution.art22.literature"⟩ : ObjectId), (⟨"cn.constitution.art22.art"⟩ : ObjectId),
      (⟨"cn.constitution.art47.otherUndertaking"⟩ : ObjectId)].all (fun field =>
  supportStatus key (fun _ => citizenAndCreative) (fun _ => one field) (fun _ => supportsBenefit .established)
    == some .established)
#guard supportStatus key (fun _ => citizenAndCreative) (fun _ => one (⟨"cn.constitution.art47.otherUndertaking"⟩ : ObjectId) .undetermined)
  (fun _ => supportsBenefit .established) == some .undetermined
#guard supportStatus key (fun _ => citizenAndCreative) (fun _ => one (⟨"cn.constitution.art19.educationDomain"⟩ : ObjectId))
  (fun _ => supportsBenefit .undetermined) == some .undetermined
#guard supportStatus key (fun _ => citizenAndCreative) (fun _ => one (⟨"cn.constitution.art19.educationDomain"⟩ : ObjectId))
  (fun _ => supportsBenefit .negated) == some .negated
#guard supportStatus key (fun _ => one (⟨"cn.constitution.citizen"⟩ : ObjectId)) (fun _ => one (⟨"cn.constitution.art19.educationDomain"⟩ : ObjectId))
  (fun _ => supportsBenefit .established) == some .negated

private def queryWork (target : CreativeWorkKey) :=
  supportStatus target (fun _ => citizenAndCreative)
    (fun _ => one (⟨"cn.constitution.art19.educationDomain"⟩ : ObjectId))
    (fun k => supportsBenefit (if k == key then .established else .undetermined))
#guard queryWork key == some .established
#guard queryWork { key with work := ⟨"other-work"⟩ } == some .undetermined
#guard queryWork { key with citizen := ⟨"other-citizen"⟩ } == some .undetermined

private def otherWork : CreativeWorkKey := {key with work := ⟨"unrelated-work"⟩}
private def splitSupport (statusWork areaWork benefitWork : CreativeWorkKey) :=
  supportStatus key
    (fun observed => if observed == statusWork then citizenAndCreative else fun _ => .undetermined)
    (fun observed => if observed == areaWork then one (⟨"cn.constitution.art19.educationDomain"⟩ : ObjectId)
      else fun _ => .undetermined)
    (fun observed => supportsBenefit (if observed == benefitWork then .established else .undetermined))

#guard splitSupport key key key == some .established
#guard splitSupport otherWork key key == some .undetermined
#guard splitSupport key otherWork key == some .undetermined
#guard splitSupport key key otherWork == some .undetermined

#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article47] article47 (fun site index =>
  if site.source.quotation.startsWith "国家对于" then (CnLaw.Semantics.Constitution.Tests.Sources.Geometry.ofIndex index).any fun geo =>
    geo.positions.any fun host =>
      geo.text host == "有益于人民的创造性工作" &&
      geo.positions.any (fun modifier =>
        geo.text modifier == "有益于人民的" && modifier.parent == some host.id)
  else true)).isSome

#print axioms supportQuery
#guard HistoricalCorpus.supportedEditions.all fun e => (supportAt e).isSome
#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article47] article47 (fun site index =>
  (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.childSpellings index).any fun parts =>
    let p := site.source.provision
    let same := sentences.filter fun r => r.source.provision.edition == p.edition
    p.paragraph == "1" && same.length == 2 &&
      if site.source.quotation.startsWith "国家对于" then
        parts.contains ["从事教育、科学、技术、文学、艺术和其他文化事业的公民的", "有益于人民的创造性工作"] &&
        parts.contains ["有益于人民的", "创造性工作"] && parts.contains ["有益", "于人民", "的"] &&
        parts.contains ["从事教育、科学、技术、文学、艺术和其他文化事业的", "公民"] &&
        parts.contains ["鼓励", "和", "帮助"]
      else parts.contains ["科学研究", "、", "文学艺术创作", "和", "其他文化活动"] &&
        parts.contains ["文学艺术", "创作"] && parts.contains ["其他", "文化活动"]
)).isSome

#guard HistoricalCorpus.supportedEditions.all fun e => (supportAt e).any fun a => a.fields ==
 [(⟨"cn.constitution.art19.educationDomain"⟩ : ObjectId),
  (⟨"cn.constitution.art20.science"⟩ : ObjectId), (⟨"cn.constitution.art20.technicalCharacter"⟩ : ObjectId),
    (⟨"cn.constitution.art22.literature"⟩ : ObjectId),
  (⟨"cn.constitution.art22.art"⟩ : ObjectId), (⟨"cn.constitution.art47.otherUndertaking"⟩ : ObjectId)]
#guard libertyMembers == [(⟨"cn.constitution.art20.research"⟩ : ObjectId), (⟨"cn.constitution.art47.creation"⟩ : ObjectId),
  (⟨"cn.constitution.art47.otherCulturalActivity"⟩ : ObjectId)]

#guard HistoricalCorpus.supportedEditions.all fun e => (libertyAt e).any fun r =>
  r.objects ==
      [((⟨"cn.constitution.art20.research"⟩ : ObjectId), [(⟨"cn.constitution.art20.science"⟩ : ObjectId)]),
       ((⟨"cn.constitution.art47.creation"⟩ : ObjectId), [(⟨"cn.constitution.art22.literature"⟩ : ObjectId),
         (⟨"cn.constitution.art22.art"⟩ : ObjectId)]),
       ((⟨"cn.constitution.art47.otherCulturalActivity"⟩ : ObjectId),
         [(⟨"cn.constitution.art22.culturalDomain"⟩ : ObjectId)])]
#guard (libertyQuery key.citizen key.work .established
  (fun person country kind => if person == key.citizen && country == (⟨"cn-prc"⟩ : ObjectId)
    then one (⟨"cn.constitution.citizen"⟩ : ObjectId) .established kind else .undetermined)
  (fun event person verb activity => if event == key.work && person == key.citizen &&
    verb == (⟨"cn.constitution.art47.undertake"⟩ : ObjectId) &&
      activity == (⟨"cn.constitution.art20.research"⟩ : ObjectId) then .established else .undetermined)).any

  fun (scope,kind,rows) => scope == .established && kind == .right &&
    rows == [((⟨"cn.constitution.art20.research"⟩ : ObjectId),.established),((⟨"cn.constitution.art47.creation"⟩ : ObjectId),.undetermined),
      ((⟨"cn.constitution.art47.otherCulturalActivity"⟩ : ObjectId),.undetermined)]
#guard (libertyQuery key.citizen key.work .established
  (fun person country kind => if person == key.citizen && country == (⟨"cn-prc"⟩ : ObjectId)
    then one (⟨"cn.constitution.citizen"⟩ : ObjectId) .established kind else .undetermined)
  (fun _ _ _ activity => if activity == ⟨"unrelated.activity"⟩ then .established else .undetermined)).any

  fun (scope,kind,rows) => scope == .established && kind == .right && rows.length == 3 &&
    rows.all (·.2 == .undetermined)
private def otherCitizen : CreativeWorkKey := {key with citizen := ⟨"other"⟩}
private def outcomes47 (who fieldWork usefulWork : CreativeWorkKey) (encouraged helped : FactStatus) :=
  (supportQuery who .established state
    (fun personProject kind => if personProject == key && kind == (⟨"cn.constitution.art47.work"⟩ : ObjectId)
      then citizenAndCreative else fun _ => .undetermined)
    (fun personProject action => if personProject == fieldWork &&
      action == (⟨"cn.constitution.art47.engaged"⟩ : ObjectId) then one (⟨"cn.constitution.art22.art"⟩ : ObjectId) else fun _ => .undetermined)
    (fun personProject => supportsBenefit (if personProject == usefulWork then .established else .undetermined))
    (fun personProject g action =>
      if personProject != key || state g != .established then .undetermined
      else if action == (⟨"cn.constitution.art47.encouragement"⟩ : ObjectId) then encouraged
      else if action == (⟨"cn.constitution.art47.assistance"⟩ : ObjectId) then helped else .undetermined)).map

    (fun result => result.2.map fun (measure,status) => (measure,result.1,status))
private def facts47 : List FactStatus := [.established,.negated,.undetermined]
#guard facts47.all fun a => facts47.all fun b =>
  outcomes47 key key key a b == some [((⟨"cn.constitution.art47.encouragement"⟩ : ObjectId),.established,a),
    ((⟨"cn.constitution.art47.assistance"⟩ : ObjectId),.established,b)]
#guard [otherWork, otherCitizen].all fun other =>
  let missing := some [((⟨"cn.constitution.art47.encouragement"⟩ : ObjectId),
    FactStatus.undetermined, FactStatus.undetermined),
    ((⟨"cn.constitution.art47.assistance"⟩ : ObjectId), FactStatus.undetermined, FactStatus.undetermined)]
  outcomes47 key other key .undetermined .undetermined == missing &&
    outcomes47 key key other .undetermined .undetermined == missing &&
    outcomes47 other other other .established .established == missing

#guard HistoricalCorpus.supportedEditions.all fun e => (do
  let db ← registry47
  let s ← (db.atEdition (article47.key `encourageCreativeWork) e).toOption
  let _ ← assistance s
  for name in [`encourageCreativeWork.engaged,`encourageCreativeWork.benefit] do
    let clause ← (← loc s name).parent?
    guard (clause.node.row.grammar.dependency == some .acl &&
      changedLabel clause (fun g => {g with dependency := some .advmod})
        (fun modified => some (assistance modified).isSome) == some true)
  return true : Option Bool) == some true
end VerifiedRight47
CNLAW-END-TESTS -/
