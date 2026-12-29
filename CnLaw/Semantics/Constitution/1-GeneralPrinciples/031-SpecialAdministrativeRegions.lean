import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 宪法总纲：特别行政区的设立和制度

设立的必要性与区内制度依具体情况由全国人大以法律规定，是两个不同的问题。
本条不将普通地方区划规则直接套用至特别行政区，也不推定个案中的设立事实或制度内容。
-/
namespace CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article31
  retained_from .enacted1982
  where
  | S establishSpecialRegion source 31 "1"  -- AI 层级原文：句子｜国家在必要时得设立特别行政区。
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state =>
        { explanation := "设立主体的国家层面表述；本句不直接指明具体作出设立决定的机关。" }
    | VERB as establishmentFrame  -- AI 层级原文：动词短语｜在必要时得设立特别行政区
      | ADP .adjunction .advmod condition requirement  -- AI 层级原文：介词短语·修饰｜在必要时
        | ADP "在", { explanation := "引入设立的必要性条件。", value := .term establishSpecialRegion.requirement }
        | NOUN .obl  -- AI 层级原文：名词短语｜必要时
          | ADJ "必要" =>
              model requirement : ObjectId := ⟨"cn.constitution.art31.necessityToEstablish"⟩ =>
                { explanation := "是否必要须就拟设立事项提供证据。" }
          | PART "时" .mark, { explanation := "必要性须就具体设立事项核实，法条规定条件不等于该条件已满足。" }
      | AUX "得" .aux => model power : NKind := .power => { explanation := "设立权力以必要为条件，不是必须设立或已经设立。" }
      | VERB "设立" =>
          model establish : ObjectId := ⟨"cn.constitution.art31.establishRegion"⟩ =>
            { explanation := "设立不同于规定区内制度。" }
      | NOUN .obj export_term specialRegionTerm  -- AI 层级原文：名词短语｜特别行政区
        | ADJ "特别" .amod =>
            model specialCategory : ObjectId := ⟨"cn.constitution.art31.specialCharacter"⟩ =>
              { explanation := "特区的类别性质，不适用一般行政分类的当然推定。" }
        | NOUN "行政区" =>
            model region : ObjectId := ⟨"cn.category.administrative-division.special-administrative-region"⟩ =>
              { explanation := "特别行政区类别，不是某个具体地区的设立决定。" }
    | PUNCT "。"

  | S prescribeSpecialRegionSystem source 31 "1"
    -- AI 层级原文：句子｜在特别行政区内实行的制度按照具体情况由全国人民代表大会以法律规定。
    | NOUN  -- AI 层级原文：名词短语｜在特别行政区内实行的制度
      | VERB .adjunction  -- AI 层级原文：动词短语·修饰｜在特别行政区内实行的
        | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜在特别行政区内
          | ADP "在", { explanation := "引出实行制度的地域。", value := .term prescribeSpecialRegionSystem.region }
          | NOUN use_term establishSpecialRegion.specialRegionTerm  -- AI 层级原文：名词短语｜特别行政区
            | ADJ "特别" =>
                model specialCategory := establishSpecialRegion.specialCategory =>
                  { explanation := "沿用首句的特区类别性质，不确认制度已经实施。" }
            | NOUN "行政区" =>
                model region := establishSpecialRegion.region =>
                  { explanation := "复用首句类别；这里限定区内实行的制度。" }
          | ADP "内", { explanation := "范围限于该特别行政区内。", value := .term prescribeSpecialRegionSystem.region }
        | VERB "实行" =>
            model implementedRegime : ObjectId := ⟨"cn.constitution.art31.regionImplementation"⟩ =>
              { explanation := "制度在本区实行是客体限定，不表示立法已经完成。" }
        | PART "的",
          { explanation := "区内实行限定制度。", value := .term prescribeSpecialRegionSystem.implementedRegime }
      | NOUN "制度" =>
          model regime : ObjectId := ⟨"cn.constitution.art31.regionRegime"⟩ =>
            { explanation := "在特别行政区内实行的制度；本句不指定具体制度。" }
    | VERB  -- AI 层级原文：动词短语｜按照具体情况由全国人民代表大会以法律规定
      | ADP .adjunction condition circumstances  -- AI 层级原文：介词短语·修饰｜按照具体情况
        | ADP "按照",
            { explanation := "查询拟定该区制度的具体情况，不把设立必要性当作此项证据。", value := .term prescribeSpecialRegionSystem.circumstances }
        | NOUN  -- AI 层级原文：名词短语｜具体情况
          | ADJ "具体" =>
              model particular : ObjectId := ⟨"cn.constitution.art31.particularCircumstances"⟩ =>
                { explanation := "针对该特区及其制度方案的具体情况。" }
          | NOUN "情况" =>
              model circumstances : ObjectId := ⟨"cn.constitution.art31.specificCircumstances"⟩ =>
                { explanation := "只限定后句规定区内制度，不与前句必要性混同。" }
      | ADP .adjunction condition legislator  -- AI 层级原文：介词短语·修饰｜由全国人民代表大会
        | ADP "由" ,
              { explanation := "对照原文明定的全国人大，而不是一切国家机关。" }
        | PROPN "全国人民代表大会" => use_term powerOrgans.npcTerm =>
            model legislator := powerOrgans.npc =>
            { explanation := "全国人大是此句明文指定的立法主体；不扩为其他机关。" }
      | ADP .adjunction condition law  -- AI 层级原文：介词短语·修饰｜以法律
        | ADP "以" ,
              { explanation := "分别核对立法形式，不以立法机关正确替代法律形式。" }
        | NOUN "法律" =>
            use_term constitutionalSupremacy.nationalLawTerm as law =>
              { explanation := "形式限于法律，不能以某机关的其他文件替代。" }
      | VERB "规定" =>
          model prescribe : ObjectId := ⟨"cn.constitution.art31.prescribeRegime"⟩ =>
            { explanation := "本句规定立法途径，既不设立具体特区，也不直接决定已制定的制度。" }
      , { description := "具体情况、立法主体及法律形式分别核证；不由本条直接确定某特别行政区应实行的具体制度。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.GeneralPrinciple

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Semantics.ScopeEvidence
import CnLaw.Semantics.Constitution.History
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Kernel.Syntax.Query.SourceQueries.PredicateCases
import CnLaw.Semantics.Constitution.GeneralPrinciples.AdministrativeDivisions
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«031-SpecialAdministrativeRegions»
import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers

namespace SelectedScope31
open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Semantics.Constitution
open GeneralPrinciple

private def states : List FactStatus := [.established,.negated,.undetermined]

private def check31 (epoch : Edition) : Option Bool := do
  let db ← (History.registryFor [article31]).toOption
  let s ← (db.atEdition (article31.key `establishSpecialRegion) epoch).toOption
  let region ← (query s `establishSpecialRegion.establishmentFrame).toOption
  let endpoint ← (query s `establishSpecialRegion.power).toOption
  guard (endpoint.cursor.modality == some .power)
  let plan ← (interpret region).toOption
  guard (plan.inputs == [`establishSpecialRegion.requirement])
  guard (states.all fun a =>
    plan.evaluate (fun key =>
      if key == `establishSpecialRegion.requirement then a else
      .undetermined) == a)

  let subject ← (query s `establishSpecialRegion.state).toOption
  let act ← (query s `establishSpecialRegion.establish).toOption
  let category ← (query s `establishSpecialRegion.region).toOption
  let specialModifier ← (query s `establishSpecialRegion.specialCategory).toOption
  let target ← region.cursor.role .obj
  guard (subject.id < region.node.start && region.node.start ≤ act.id && act.id < region.id)
  guard (target.node.start ≤ specialModifier.id && specialModifier.id < category.id && category.id < target.id)
  guard (category.cursor.identity == some ⟨"cn.category.administrative-division.special-administrative-region"⟩)
  guard (plan.evaluate (fun key => if key == `prescribeSpecialRegionSystem.circumstances
    then .established else .undetermined) == .undetermined)
  let s ← (db.atEdition (article31.key `prescribeSpecialRegionSystem) epoch).toOption
  let region ← (query s `prescribeSpecialRegionSystem).toOption
  let endpoint ← (query s `prescribeSpecialRegionSystem.prescribe).toOption
  guard endpoint.cursor.identity.isSome
  let plan ← (interpret region).toOption
  guard (plan.inputs == [`prescribeSpecialRegionSystem.circumstances, `prescribeSpecialRegionSystem.legislator, `prescribeSpecialRegionSystem.law])
  guard (states.all fun a => states.all fun b => states.all fun c =>
    plan.evaluate (fun key =>
      if key == `prescribeSpecialRegionSystem.circumstances then a else
      if key == `prescribeSpecialRegionSystem.legislator then b else
      if key == `prescribeSpecialRegionSystem.law then c else
      .undetermined) == a.and (b.and c))

  guard (plan.evaluate (fun key => if key == `establishSpecialRegion.requirement
    then .established else .undetermined) == .undetermined)
  guard (!plan.inputs.contains `prescribeSpecialRegionSystem.prescribe)
  let first ← (db.atEdition (article31.key `establishSpecialRegion) epoch).toOption
  let term ← (first.term `establishSpecialRegion.specialRegionTerm).toOption
  guard (term.spelling == "特别行政区" && first.record.site != s.record.site)
  return true
#guard History.supportedEditions.all fun e => check31 e == some true
end SelectedScope31

open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.Tests

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.LocalOrgans
open CnLaw.Semantics.Constitution.GeneralPrinciple (article31 divisionOutline establishSpecialRegion prescribeSpecialRegionSystem)
open CnLaw.Semantics.OrganizationAuthority (npcOrgId)

private def sentences := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article31] article31).getD []
#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard sentences.all (·.source.provision.paragraph == "1")

#guard establishSpecialRegion.region == ⟨"cn.category.administrative-division.special-administrative-region"⟩
#guard prescribeSpecialRegionSystem.region == establishSpecialRegion.region
#guard prescribeSpecialRegionSystem.legislator == .object npcOrgId

#guard specialRegionEstablishment .undetermined == .undetermined
#guard specialRegionEstablishment .negated == .negated
#guard specialRegionSystem npcOrgId .law .established == .established
#guard specialRegionSystem npcOrgId .law .undetermined == .undetermined
#guard specialRegionSystem ⟨"not-npc"⟩ .law .established == .negated
#guard directSubdivision .specialAdministrativeRegion .county .established == .undetermined

-- The Article 95/96 models cite Article 31's formal source.
private def related31 (sources : List LawSource.SourceText) :=
  (sources.filter (fun s => s.provision.article == .ordinary 31)).map
    (fun s => (s.provision.registeredKey?, s.quotation))

#guard related31 constitutionalLevelBinding.supporting == related31 [specialRegion.reading.source]
#guard related31 requiredLocalClassBinding.supporting == related31 [specialRegion.reading.source]
private def establishment (actor category : ObjectId) (evidence : ObjectId → FactStatus) : FactStatus :=
  let frame := establishSpecialRegion.establishmentFrame
  let scope := FactStatus.ofBool (frame.subjectBinding?.bind (·.value) == some actor &&
    frame.membersAt? .obj == some [category])
  (ScopeEvidence.assess article31 `establishSpecialRegion `establishSpecialRegion.establishmentFrame
    scope (fun _ => evidence)).toOption.getD .undetermined

private def establishmentOn31 (actor category proposed : ObjectId)
    (qualify : ObjectId → ObjectId → ObjectId → FactStatus)
    (necessary : ObjectId → ObjectId → ObjectId → FactStatus) : FactStatus := Id.run do
  let frame := establishSpecialRegion.establishmentFrame
  let some action := frame.predicate | return .undetermined
  let some argument := frame.argumentAt? .obj | return .undetermined
  let [target] := argument.nominalFrames | return .undetermined
  let [feature] := target.directQualifications | return .undetermined
  return (qualify proposed category feature.modifier.value).and
    (establishment actor category (necessary proposed action))

private def establishedOn31 (proposed : ObjectId)
    (evidence : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) : FactStatus := Id.run do
  let frame := establishSpecialRegion.establishmentFrame
  let some actor := frame.subjectBinding?.bind (·.value) | return .undetermined
  let some action := frame.predicate | return .undetermined
  let some [target] := frame.membersAt? .obj | return .undetermined
  return evidence actor action target proposed

#guard establishment establishSpecialRegion.state establishSpecialRegion.region
  (fun basis => if basis == establishSpecialRegion.requirement then .undetermined else .negated)
  == .undetermined
#guard establishment establishSpecialRegion.state divisionOutline.kindProvince (fun _ => .established) == .negated
#guard establishment ⟨"other"⟩ establishSpecialRegion.region (fun _ => .established) == .negated

#guard article31.retainedEditions.all fun edition =>
  (establishSpecialRegion.establishmentFrame.queryAt edition).any fun q =>
    q.value.predicate == some establishSpecialRegion.establish &&
    q.value.subjectBinding?.bind (·.value) == some establishSpecialRegion.state &&
    q.value.modality? == some .power &&
    q.value.membersAt? .obj == some [establishSpecialRegion.region] &&
    (q.value.argumentAt? .obj).any (fun arg => arg.nominalFrames.any fun member =>
      member.qualifiers == [establishSpecialRegion.specialCategory])
#guard [FactStatus.established,.negated,.undetermined].all fun status =>
  establishment establishSpecialRegion.state establishSpecialRegion.region
    (fun key => if key == establishSpecialRegion.requirement then status else .undetermined) == status

private def regimePath := prescribeSpecialRegionSystem.legislativePath
#guard regimePath (.object npcOrgId) establishSpecialRegion.region prescribeSpecialRegionSystem.law
  (fun key => if key == prescribeSpecialRegionSystem.circumstances then .established else .negated)
  == .established

#guard History.supportedEditions.all fun e =>
  (ScopeEvidence.conditions article31 `prescribeSpecialRegionSystem `prescribeSpecialRegionSystem e).any
    fun plan => [FactStatus.established,.negated,.undetermined].all fun written =>
      let law := fun k => if k == `prescribeSpecialRegionSystem.law then written else .established
      plan.evaluate law == written &&
        [FactStatus.established,.negated,.undetermined].all fun doneSo =>
          (plan.evaluate law).and doneSo == written.and doneSo
#guard regimePath (.object npcOrgId) establishSpecialRegion.region prescribeSpecialRegionSystem.law
  (fun key => if key == establishSpecialRegion.requirement then .established else .undetermined)
  == .undetermined
#guard regimePath (.object npcOrgId) divisionOutline.kindCounty prescribeSpecialRegionSystem.law (fun _ => .established)
  == .negated
#guard establishSpecialRegion.termEntries.get.any (fun e => e.declaresTerm && e.spelling == "特别行政区")
#guard prescribeSpecialRegionSystem.termEntries.get.any (fun e =>
  !e.declaresTerm && e.spelling == "特别行政区")

private def proposedRegion : ObjectId := ⟨"case.proposed-region"⟩
private def anotherRegion : ObjectId := ⟨"case.other-region"⟩
private def draftRegime : ObjectId := ⟨"case.proposed-regime"⟩

#guard establishmentOn31 establishSpecialRegion.state establishSpecialRegion.region proposedRegion
  (fun id category qualifier => if id == proposedRegion && category == establishSpecialRegion.region &&
    qualifier == establishSpecialRegion.specialCategory then .established else .negated)
  (fun id _ _ => if id == anotherRegion then .established else .undetermined) == .undetermined

private def proposedLaw (scope : ObjectId) :=
  prescribeSpecialRegionSystem.legislationOn prescribeSpecialRegionSystem.legislator establishSpecialRegion.region
    prescribeSpecialRegionSystem.law proposedRegion draftRegime
    (fun id category qualifier => if id == proposedRegion && category == establishSpecialRegion.region &&
      qualifier == establishSpecialRegion.specialCategory then .established else .negated)
    (fun id proposal condition kind => if id == scope && proposal == draftRegime &&
      condition == prescribeSpecialRegionSystem.circumstances && kind == prescribeSpecialRegionSystem.particular
      then .established else .negated)
#guard proposedLaw proposedRegion == .established
#guard proposedLaw anotherRegion == .negated

private def enactedIn (region proposal : ObjectId) (status : FactStatus) :=
  prescribeSpecialRegionSystem.actualImplementationOn region proposal (fun r p regime action =>
    if r == proposedRegion && p == draftRegime && regime == prescribeSpecialRegionSystem.regime &&
      action == prescribeSpecialRegionSystem.implementedRegime then status else .undetermined)

#guard [.established, .negated, .undetermined].all (fun status =>
  enactedIn proposedRegion draftRegime status == status &&
  proposedLaw proposedRegion == .established)
#guard enactedIn anotherRegion draftRegime .established == .undetermined
#guard enactedIn proposedRegion ⟨"case.other-regime"⟩ .established == .undetermined

#guard regimePath (.object npcOrgId) establishSpecialRegion.region ⟨"not-a-law"⟩
  (fun _ => .established) == .negated

#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article31] article31 (fun site index =>
  (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.childSpellings index).any fun groups =>
    if site.source.quotation.startsWith "国家" then
      groups.contains ["在必要时", "得", "设立", "特别行政区"]
    else
      groups.contains ["在特别行政区内", "实行", "的"] &&
      groups.contains ["在特别行政区内实行的", "制度"] &&
      groups.contains ["按照具体情况", "由全国人民代表大会", "以法律", "规定"]
)).isSome

-- 必要性、制定路径均已核实，仍需各自行为的独立证据。
private def establishmentFact (region : ObjectId) (status : FactStatus) :=
  establishedOn31 region fun actor act kind target =>
    if actor == GeneralPrinciple.stateNature.subject && act == establishSpecialRegion.establish &&
       kind == establishSpecialRegion.region && target == proposedRegion then status else .undetermined

private def prescriptionFact (region : ObjectId) (status : FactStatus) :=
  prescribeSpecialRegionSystem.prescribedOn region draftRegime fun who act form target proposal =>
    if who == .object npcOrgId && act == prescribeSpecialRegionSystem.prescribe &&
        form == RuleOfLaw.constitutionalSupremacy.nationalLaw && target == proposedRegion &&
        proposal == draftRegime then status else .undetermined

#guard establishmentOn31 GeneralPrinciple.stateNature.subject
  establishSpecialRegion.region proposedRegion (fun _ _ _ => .established)
  (fun id act need => .ofBool (id == proposedRegion && act == establishSpecialRegion.establish &&
    need == establishSpecialRegion.requirement)) == .established
#guard [.established, .negated, .undetermined].all fun status =>
  establishmentFact proposedRegion status == status && proposedLaw proposedRegion == .established &&
  prescriptionFact proposedRegion status == status
#guard establishmentFact anotherRegion .established == .undetermined
#guard prescriptionFact anotherRegion .established == .undetermined
#guard regimePath (.object CnLaw.Semantics.OrganizationAuthority.stateCouncilOrgId)
  establishSpecialRegion.region prescribeSpecialRegionSystem.law (fun _ => .established) == .negated
CNLAW-END-TESTS -/
