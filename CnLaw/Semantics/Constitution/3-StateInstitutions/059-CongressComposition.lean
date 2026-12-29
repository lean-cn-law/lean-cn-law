import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 全国人大代表的选出、适当名额、选举主持和法律保留

2004 年修正案第二十五条在第一款增加特别行政区。选出单位的列名只说明本款
当版文字。区划类别、某次实际选出及其法律依据分别查证。军队不作为行政区划。
-/

namespace CnLaw.Semantics.Constitution.CongressComposition
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article59
  retained_from .enacted1982
  where
  | S composition source 59 "1"  -- AI 层级原文：句子｜全国人民代表大会由省、自治区、直辖市和军队选出的代表组成。
      -- 全国人大由本版列明的各类单位选出的代表组成。；本款列名不证明具体选举，也不排除其他法源的独立证据。
    | PROPN "全国人民代表大会" .nsubj => use_term powerOrgans.npcTerm as congress =>
        { explanation := "复用第二条的全国人大。" }
    | VERB  -- AI 层级原文：动词短语｜由省、自治区、直辖市和军队选出的代表组成
      | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜由省、自治区、直辖市和军队选出的代表
        | ADP "由", { explanation := "引出组成人员。", value := .term composition.compose }
        | NOUN .obl  -- AI 层级原文：名词短语｜省、自治区、直辖市和军队选出的代表
          | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜省、自治区、直辖市和军队选出的
            | VERB  -- AI 层级原文：动词短语｜省、自治区、直辖市和军队选出
              | NOUN .nsubj as units  -- AI 层级原文：名词短语｜省、自治区、直辖市和军队
                | NOUN "省" =>
                    model province : (ObjectRef) := (.category divisionOutline.system divisionOutline.kindProvince) =>
                      { explanation := "列为代表选出单位，不在此分配名额。" }
                | PUNCT "、"
                | NOUN "自治区" .conj =>
                    use_term divisionOutline.autonomousRegionTerm =>
                      model autonomousRegion : (ObjectRef) := (.category divisionOutline.system divisionOutline.kindAutonomousRegion) =>
                        { explanation := "列为代表选出单位，不在此分配名额。" }
                | PUNCT "、"
                | NOUN "直辖市" .conj =>
                    use_term divisionOutline.municipalityTerm =>
                      model municipality : (ObjectRef) := (.category divisionOutline.system divisionOutline.kindMunicipality) =>
                        { explanation := "列为代表选出单位，不在此分配名额。" }
                | PUNCT "、" retained_from .amended2004
                | NOUN "特别行政区" .conj retained_from .amended2004 =>
                    use_term establishSpecialRegion.specialRegionTerm =>
                      model region : (ObjectRef) := (.category divisionOutline.system establishSpecialRegion.region) =>
                        { explanation := "列为代表选出单位，不在此分配名额。" }
                | CCONJ "和",
                  { explanation := "军队与之前各单位同为选出代表的主体。", value := .term composition.elect }
                | NOUN "军队" .conj =>
                    model forces : (ObjectRef) := (.object ⟨"cn.constitution.art59.armedForces"⟩) =>
                      { explanation := "列为代表选出单位，不在此分配名额。" }
              | VERB "选出" =>
                  model elect : ObjectId := ⟨"cn.constitution.art59.elect"⟩ =>
                    { explanation := "由各单位选出代表。" }
            | PART "的", { explanation := "整个选出关系修饰代表。", value := .term composition.elect }
          | NOUN "代表" export_term deputyTerm =>
              model deputy : ObjectId := ⟨"cn.constitution.art59.deputy"⟩ =>
                { explanation := "全国人大的组成人员。" }
      | VERB "组成" =>
          model compose : ObjectId := ⟨"cn.constitution.art59.compose"⟩ =>
            { explanation := "代表组成全国人民代表大会。" }
    | PUNCT "。"
  | S minoritySeats source 59 "1" model frame  -- AI 层级原文：句子｜各少数民族都应当有适当名额的代表。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜各少数民族
      | DET "各" .det =>
          model eachGroup := protectionAndRelations.minorityScope =>
            { explanation := "逐一涉及各少数民族。" }
      | NOUN "少数民族" =>
          use_term protectionAndRelations.minorityTerm as minority =>
            { explanation := "名额保障的受益群体。" }
    | VERB  -- AI 层级原文：动词短语｜都应当有适当名额的代表
      | ADV "都" .advmod, { explanation := "全称范围覆盖每一个少数民族。", value := .term minoritySeats.eachGroup }
      | AUX "应当" .aux =>
          model obligation : NKind := .duty =>
            { explanation := "要求保障代表名额，不向少数民族课以自行产生代表的义务。" }
      | VERB "有" => model representation : ObjectId := ⟨"cn.constitution.art59.hasRepresentation"⟩ => { explanation := "名额要求指向代表。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜适当名额的代表
        | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜适当名额的
          | NOUN  -- AI 层级原文：名词短语｜适当名额
            | ADJ "适当" .amod =>
                model appropriate : CnLaw.Semantics.ComparisonConditions.QuantityCriterion :=
                  (.qualitative .count ⟨"本民族全国人大代表名额", "按本条适用解释核定的代表人数"⟩) =>
                  { explanation := "沿用名额认定标准，具体数量不能自行推定。" }
            | NOUN "名额" =>
                model seats : ObjectId := ⟨"cn.constitution.art59.seats"⟩ =>
                  { explanation := "各少数民族的代表名额。" }
          | PART "的" .case, { explanation := "适当名额限定代表。", value := .term minoritySeats.seats }
        | NOUN "代表" => use_term composition.deputyTerm as deputy => { explanation := "本条所称全国人大代表。" }
    | PUNCT "。"

  | S presiding source 59 "2"  -- AI 层级原文：句子｜全国人民代表大会代表的选举由全国人民代表大会常务委员会主持。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜全国人民代表大会代表的选举
      | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜全国人民代表大会代表的
        | NOUN  -- AI 层级原文：名词短语｜全国人民代表大会代表
          | PROPN "全国人民代表大会" .nmod => use_term powerOrgans.npcTerm as congress =>
              { explanation := "复用第二条的全国人大。" }
          | NOUN "代表" => use_term composition.deputyTerm as deputy => { explanation := "本条所称全国人大代表。" }
        | PART "的" .case, { explanation := "全国人大代表限定选举。" }
      | NOUN "选举" export_term electionTerm =>
          model election : ObjectId := ⟨"cn.constitution.art59.election"⟩ =>
            { explanation := "全国人大代表的选举。" }
    | VERB as chairFrame  -- AI 层级原文：动词短语｜由全国人民代表大会常务委员会主持
      | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜由全国人民代表大会常务委员会
        | ADP "由", { explanation := "引出主持机关。" }
        | PROPN "全国人民代表大会常务委员会" .obl => use_term standing.npcscTerm as committee =>
            { explanation := "主持机关是常委会。" }
      | VERB "主持" =>
          model chair : ObjectId := ⟨"cn.constitution.art59.presideDeputyElection"⟩ =>
            { explanation := "主持选举不等于选出代表。" }

    | PUNCT "。"
  | S reservation source 59 "3"  -- AI 层级原文：句子｜全国人民代表大会代表名额和代表产生办法由法律规定。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜全国人民代表大会代表名额和代表产生办法
      | NOUN .adjunction .nmod
        , { description := "", adjunctDistribution := .distributive }
        | PROPN "全国人民代表大会" => use_term powerOrgans.npcTerm as congress =>
            { explanation := "复用第二条的全国人大。" }
      | NOUN  -- AI 层级原文：名词短语｜代表名额和代表产生办法
        | NOUN "代表名额" =>
            model numbers : ObjectId := ⟨"cn.election.deputyQuota"⟩ =>
              { explanation := "法定名额事项，区别于个别群体名额是否适当。" }
        | CCONJ "和", { explanation := "两项都由法律规定。" }
        | NOUN "代表产生办法" .conj =>
            model method : ObjectId := ⟨"cn.election.selectionMethod"⟩ =>
              { explanation := "代表产生办法单独核对法律规定。" }
    | VERB as reservationFrame  -- AI 层级原文：动词短语｜由法律规定
      | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜由法律
        | ADP "由", { explanation := "法律保留同时适用于两项。" }
        | NOUN "法律" .obl =>
            use_term constitutionalSupremacy.nationalLawTerm as law =>
              { explanation := "沿用第五条法律概念。" }
      | VERB "规定" =>
          model prescribe : ObjectId := ⟨"cn.constitution.art59.prescribe"⟩ =>
            { explanation := "不据本条推断实际名额和办法。" }

    | PUNCT "。"

end CnLaw.Semantics.Constitution.CongressComposition

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«031-SpecialAdministrativeRegions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«059-CongressComposition»
import CnLaw.Semantics.Constitution.Tests.Semantics.InstitutionEvidence
import CnLawNational.N.Constitution.S001.Part002
import CnLaw.Kernel.Syntax.Tree.Grant
import CnLawNational.N.Constitution.S001.Part001
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Congress

namespace AssemblyTest59
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.Tests
open InstitutionEvidence CongressComposition
private def inputs := [
  GeneralPrinciple.article1,
  GeneralPrinciple.article2,
  EthnicRelations.article4,
  RuleOfLaw.article5,
  GeneralPrinciple.article30,
  GeneralPrinciple.article31,
  CongressStatus.article57,
  CongressComposition.article59]
private def registry := (History.registryFor inputs).toOption
private def sentences := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites
    [article59] article59).getD []
#guard sentences.length == 24
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
open CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.ComparisonConditions (QuantitySample)
open CnLawNational.N.Constitution.S001
private def editions59 : List Edition :=
  [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018]
private def added59 (e : Edition) := e == .amended2004 || e == .amended2018
private def units59 (e : Edition) : List (ObjectRef) :=
  let system : ObjectId := ⟨"cn.classification.administrative-division"⟩
  [.category system ⟨"cn.category.administrative-division.province"⟩,
   .category system ⟨"cn.category.administrative-division.autonomous-region"⟩,
   .category system ⟨"cn.category.administrative-division.municipality"⟩] ++
    (if added59 e then [.category system ⟨"cn.category.administrative-division.special-administrative-region"⟩] else []) ++
    [.object ⟨"cn.constitution.art59.armedForces"⟩]
private def national59 := i_127.rules ++ i_128.rules ++ i_129.rules
#guard editions59.all fun e =>
  (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSitesAt
    [article59] article59 e
    (fun site index =>
      (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.childSpellings index).any fun parts =>
        let names := if added59 e then "省、自治区、直辖市、特别行政区和军队" else "省、自治区、直辖市和军队"
        match site.source.provision.paragraph with
        | "1" => if site.source.quotation.startsWith "全国人民代表大会由" then
            parts.contains [names,"选出"] && parts.contains [names ++ "选出的","代表"]
          else
            site.source.quotation.startsWith "各少数民族" &&
            parts.contains ["各少数民族","都应当有适当名额的代表","。"] &&
            parts.contains ["适当名额的","代表"] && parts.contains ["适当","名额"]
        | "2" => parts.contains ["全国人民代表大会代表的选举","由全国人民代表大会常务委员会主持","。"]
        | "3" => parts.contains ["全国人民代表大会","代表名额和代表产生办法"] &&
            parts.contains ["代表名额","和","代表产生办法"] && parts.contains ["由法律","规定"]
        | _ => false)).any fun rows =>
    rows.map (·.source.provision.paragraph) == ["1","1","2","3"] &&
    (if added59 e then rows.map (·.source.quotation) == national59.map (·.quote)
      else (rows.drop 1).map (·.source.quotation) == (national59.drop 1).map (·.quote))

private def delegation (e : Edition) : Option (ObjectRef × List ObjectRef × ObjectId × ObjectId × ObjectId) := do
  let s ← ((← registry).atEdition (article59.key `composition) e).toOption
  let action ← loc s `composition.compose
  let vp ← action.parent?
  let body ← (← loc s `composition).role .nsubj
  let role ← (← vp.role .obl).role .obl
  let relative ← role.role .acl
  let elect ← loc s `composition.elect
  let units ← (← elect.parent?).role .nsubj
  guard (relative.node.start <= units.node.start && elect.id < relative.id &&
    units.id == (← loc s `composition.units).id && (← vp.head).id == action.id)
  let members ← (pieces units).mapM fun node => do
    (← node.binding).referent
  return (← refAt body, members, ← idAt action, ← idAt elect, ← idAt role)

#guard editions59.all fun e => (delegation e).any fun (body,units,act,elect,role) =>
  body == .object npcOrgId && units == units59 e && act == ⟨"cn.constitution.art59.compose"⟩ &&
    elect == ⟨"cn.constitution.art59.elect"⟩ && role == (⟨"cn.constitution.art59.deputy"⟩ : ObjectId)
#guard editions59.all fun e => editions59.all fun supplied => (show Option Bool from do
  let db ← registry
  let s ← (db.atEdition (article59.key `composition) e).toOption
  let other ← (db.atEdition (article59.key `composition) supplied).toOption
  return validate s s.record.site other.record.tree.rows == (added59 e == added59 supplied)) == some true
#guard (delegation .amended1980).isNone

-- 假设有独立选举证据。即使获证，也不改变 1999 年本款的列名范围。
private def event59 : ObjectId := ⟨"election"⟩
private def person59 : ObjectId := ⟨"person"⟩
private def other59 : ObjectId := ⟨"other"⟩
#guard editions59.all fun e => (delegation e).any fun (body,units,_,elect,role) =>
  let query (event person : ObjectId) (u : ObjectRef)
      (evidence : ObjectId → ObjectId → ObjectRef → ObjectId → ObjectId → ObjectRef → FactStatus) :=
    (units.contains u,evidence event person u elect role body)
  let unit := ObjectRef.category (⟨"cn.classification.administrative-division"⟩ : ObjectId) (⟨"cn.category.administrative-division.special-administrative-region"⟩ : ObjectId)
  let fact := fun ev person u act role body =>
    if ev == event59 && person == person59 && u == unit &&
      act == (⟨"cn.constitution.art59.elect"⟩ : ObjectId) &&
      role == (⟨"cn.constitution.art59.deputy"⟩ : ObjectId) &&
      body == CnLaw.Objects.ObjectRef.object npcOrgId then FactStatus.established else .undetermined
  query event59 person59 unit fact == (added59 e,.established) &&
  query other59 person59 unit fact == (added59 e,.undetermined) &&
  query event59 other59 unit fact == (added59 e,.undetermined) &&
  query event59 person59 (.category (⟨"cn.classification.administrative-division"⟩ : ObjectId) (⟨"cn.category.administrative-division.province"⟩ : ObjectId)) fact == (true,.undetermined) &&
  query event59 person59 (.category ⟨"fixture.other-system"⟩ (⟨"cn.category.administrative-division.special-administrative-region"⟩ : ObjectId))
    (fun _ _ _ _ _ _ => .established) == (false,.established) &&
  query event59 person59 (.object (⟨"cn.category.administrative-division.special-administrative-region"⟩ : ObjectId))
    (fun _ _ _ _ _ _ => .established) == (false,.established)

open CnLaw.Semantics.ComparisonConditions
private def appropriate : QuantityCriterion :=
  .qualitative .count ⟨"本民族全国人大代表名额", "按本条适用解释核定的代表人数"⟩

private def minority {db : Registry Edition} {k : ProvisionId} (s : Selected db k) : Option (CnLaw.LegalModel.ScopeQuantifier × QuantityCriterion) := do
  let verb ← loc s `minoritySeats.representation
  let p ← verb.predication.toOption
  let det ← p.subject.role .det
  let some (.quantifier scope) := (← det.binding).meaning | none
  let owner ← p.object.role .nmod
  let adjective ← qualifier owner .amod
  let some (.quantity criterion) := (← adjective.binding).meaning | none
  guard (scope == .universal && idAt p.subject == some (⟨"cn.constitution.art4.ethnicMinorities"⟩ : ObjectId) &&
    idAt verb == some ⟨"cn.constitution.art59.hasRepresentation"⟩ &&
    idAt p.object == some (⟨"cn.constitution.art59.deputy"⟩ : ObjectId) && idAt owner == some (⟨"cn.constitution.art59.seats"⟩ : ObjectId) &&
    criterion == appropriate && adjective.id == (← loc s `minoritySeats.appropriate).id &&
    (← (← (← verb.parent?).role .aux).binding).meaning == some (.modality .duty))
  return (scope,criterion)

#guard (show Option Bool from do
  let s ← ((← registry).atEdition (article59.key `minoritySeats) .amended2018).toOption
  return (minority s).isSome) == some true
-- No numerical amount supplies the absent authorized qualitative finding.
example (sample : QuantitySample) :
    CnLaw.Semantics.ComparisonConditions.assessQuantity (some appropriate) sample none =
      FactStatus.undetermined := by
  simp [appropriate, CnLaw.Semantics.ComparisonConditions.assessQuantity,
    CnLaw.Semantics.ComparisonConditions.QuantityCriterion.unit,
    CnLaw.Semantics.ComparisonConditions.QuantityCriterion.basis,
    CnLaw.Semantics.ComparisonConditions.reportedQuantity]
#guard (show Option Bool from do
  let s ← ((← registry).atEdition (article59.key `minoritySeats) .amended2018).toOption
  changedLabel (← loc s `minoritySeats.appropriate) (fun g => {g with dependency := some .advmod})
    (fun alt => some (minority alt).isSome)) == some true
private def sample59 : QuantitySample :=
  ⟨1,.count,appropriate.basis,"group-a"⟩
#guard editions59.all fun e => (show Option Bool from do
  let s ← ((← registry).atEdition (article59.key `minoritySeats) e).toOption
  let (scope,criterion) ← minority s
  let check (complete : Bool) (member : FactStatus) (finding : Option QuantityFinding)
      (groups : List String) :=
    scope.observe groups complete (fun _ => member) fun key =>
      if key == sample59.caseKey then assessQuantity (some criterion) sample59 finding else .undetermined
  return check true .established none ["group-a"] == .undetermined &&
    check true .established (some ⟨sample59,.established⟩) ["group-a"] == .established &&
    check false .established (some ⟨sample59,.established⟩) ["group-a"] == .undetermined &&
    check true .undetermined (some ⟨sample59,.negated⟩) ["group-a"] == .undetermined &&
    check true .established (some ⟨{sample59 with amount := 2},.established⟩) ["group-a"] == .undetermined &&
    check true .established (some ⟨sample59,.established⟩) ["group-a","group-b"] == .undetermined) == some true
private def chairGeometry59 (edition : Edition) : Option (ObjectRef × ObjectId × ObjectRef × ObjectId × ObjectId) := do
  let s ← ((← registry).atEdition (article59.key `presiding) edition).toOption
  let frame ← loc s `presiding.chairFrame
  let subject ← (← loc s `presiding).role .nsubj
  let deputy ← subject.role .nmod
  let body ← qualifier deputy .nmod
  let actor ← (← frame.role .obl).role .obl
  return (← refAt actor, ← idAt (← frame.head), ← refAt body, ← idAt deputy, ← idAt subject)

private def reservationGeometry59 (edition : Edition) :
    Option (ObjectRef × ObjectId × ObjectId × List ObjectId) := do
  let s ← ((← registry).atEdition (article59.key `reservation) edition).toOption
  let frame ← loc s `reservation.reservationFrame
  let subject ← (← loc s `reservation).role .nsubj
  let body ← subject.role .nmod
  let law ← (← frame.role .obl).role .obl
  return (← refAt body, ← idAt law, ← idAt (← frame.head), ← (pieces subject).mapM idAt)
#guard [Edition.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018].all fun edition =>
  chairGeometry59 edition == some (.object npcscOrgId,⟨"cn.constitution.art59.presideDeputyElection"⟩,
    .object npcOrgId,(⟨"cn.constitution.art59.deputy"⟩ : ObjectId),⟨"cn.constitution.art59.election"⟩) &&
  reservationGeometry59 edition == some (.object npcOrgId,(⟨"cn.constitution.art5.nationalLaw"⟩ : ObjectId),
    ⟨"cn.constitution.art59.prescribe"⟩,[(⟨"cn.election.deputyQuota"⟩ : ObjectId),(⟨"cn.election.selectionMethod"⟩ : ObjectId)])

private def chairedAt59 (event : ObjectId)
    (proof : ObjectId → ObjectRef → ObjectId → ObjectRef → ObjectId → ObjectId → FactStatus) : FactStatus :=
  match chairGeometry59 .amended2018 with
  | some (actor,act,body,role,target) => proof event actor act body role target
  | none => .undetermined

private def reservedMatters59 : List ObjectId :=
  ((reservationGeometry59 .amended2018).map (·.2.2.2)).getD []

private def regulatedBy59 (provision : ObjectId)
    (proof : ObjectId → ObjectRef → ObjectId → ObjectId → ObjectId → FactStatus) :
    List (ObjectId × FactStatus) :=
  match reservationGeometry59 .amended2018 with
  | some (body,basis,act,items) => items.map (fun item => (item,proof provision body basis act item))
  | none => []
#guard [npcOrgId,npcscOrgId,stateCouncilOrgId].all fun actor =>
  let result := chairedAt59 event59 fun ev who act body role target =>
    if ev == event59 && who == .object actor && act == ⟨"cn.constitution.art59.presideDeputyElection"⟩ &&
      body == .object npcOrgId && role == (⟨"cn.constitution.art59.deputy"⟩ : ObjectId) && target == (⟨"cn.constitution.art59.election"⟩ : ObjectId)
    then .established else .undetermined
  result == (if actor == npcscOrgId then .established else .undetermined)
-- 两场选举仅事件标识不同，证据独立取值。
#guard [FactStatus.established, .negated, .undetermined].all fun first =>
  [FactStatus.established, .negated, .undetermined].all fun second =>
    let another : ObjectId := ⟨"another-election"⟩
    let query (key : ObjectId) := chairedAt59 key fun supplied who act body role target =>
      if who == .object npcscOrgId && act == ⟨"cn.constitution.art59.presideDeputyElection"⟩ &&
          body == .object npcOrgId && role == (⟨"cn.constitution.art59.deputy"⟩ : ObjectId) &&
          target == (⟨"cn.constitution.art59.election"⟩ : ObjectId) then
        if supplied == event59 then first
        else if supplied == another then second else .undetermined
      else .undetermined
    query event59 == first && query another == second

private def matter59 : Congress.ReservedElectionMatter → ObjectId
  | .deputyNumbers => ⟨"cn.election.deputyQuota"⟩
  | .selectionMethod => ⟨"cn.election.selectionMethod"⟩

#guard reservedMatters59 == Congress.reservedElectionMatters.expected.map matter59
#guard reservedMatters59.all fun item =>
  regulatedBy59 event59 (fun ref body law act matter =>
    if ref == event59 && body == .object npcOrgId &&
      law == (⟨"cn.constitution.art5.nationalLaw"⟩ : ObjectId) &&
      act == ⟨"cn.constitution.art59.prescribe"⟩ && item == matter then .established else .undetermined) ==
    (Congress.reservedElectionMatters.expected.map matter59).map fun x =>
      (x,if x == item then .established else .undetermined)

private def convert59 : Congress.ElectingUnit → ObjectRef
  | .province => .category (⟨"cn.classification.administrative-division"⟩ : ObjectId) (⟨"cn.category.administrative-division.province"⟩ : ObjectId)
  | .autonomousRegion => .category (⟨"cn.classification.administrative-division"⟩ : ObjectId) (⟨"cn.category.administrative-division.autonomous-region"⟩ : ObjectId)
  | .municipality => .category (⟨"cn.classification.administrative-division"⟩ : ObjectId) (⟨"cn.category.administrative-division.municipality"⟩ : ObjectId)
  | .specialAdministrativeRegion => .category (⟨"cn.classification.administrative-division"⟩ : ObjectId) (⟨"cn.category.administrative-division.special-administrative-region"⟩ : ObjectId)
  | .armedForces => .object ⟨"cn.constitution.art59.armedForces"⟩
#guard (delegation .amended2018).any fun m =>
  i_127.rules.head?.any fun r =>
    (Congress.electingUnitsProjection.decode r.what).map (·.map convert59) == some m.2.1
#guard i_128.rules.all fun r => Congress.deputyElectionPresiderProjection.decode r.what ==
  some Congress.deputyElectionPresider.expected
#guard i_129.rules.all fun r => (Congress.reservedElectionMattersProjection.decode r.what).map (List.map matter59) ==
  some reservedMatters59

end AssemblyTest59
CNLAW-END-TESTS -/
