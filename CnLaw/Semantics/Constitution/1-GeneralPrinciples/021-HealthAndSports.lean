import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 宪法总纲：医疗卫生与体育

分别记录发展医疗卫生和医药、支持举办设施、开展卫生活动、保护健康以及体育职责。
支持兴办医疗卫生设施不等于准予营业，也不由医药类别判定具体治疗的效果或准入。
-/
namespace CnLaw.Semantics.Constitution.HealthAndSports
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article21
  retained_from .enacted1982
  where
  | S promotePublicHealth source 21 "1"
    -- AI 层级原文：句子｜国家发展医疗卫生事业，发展现代医药和我国传统医药，鼓励和支持农村集体经济组织、国家企业事业组织和街道组织举办各种医疗卫生设施，开展群众性的卫生活动，保护人民健康。
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state =>
        { explanation := "各项医疗卫生职责和支持政策共用主体；不指定个案执行机关。" }
    | VERB model modality : NKind := .duty
      -- AI 层级原文：动词短语｜发展医疗卫生事业，发展现代医药和我国传统医药，鼓励和支持农村集体经济组织、国家企业事业组织和街道组织举办各种医疗卫生设施，开展群众性的卫生活动，保护人民健康
      | VERB  -- AI 层级原文：动词短语｜发展医疗卫生事业
        | VERB "发展" =>
            model developServices : ObjectId := ⟨"cn.constitution.art21.developServices"⟩ =>
              { explanation := "发展医疗卫生事业。" }
        | NOUN .obj export_term healthServicesTerm  -- AI 层级原文：名词短语｜医疗卫生事业
          | NOUN .compound  -- AI 层级原文：名词短语｜医疗卫生
            | NOUN "医疗" =>
                model serviceCare : ObjectId := ⟨"cn.constitution.art21.medicalCare"⟩ =>
                  { explanation := "医疗是事业的一个服务方面。" }
            | NOUN "卫生" .conj =>
                model serviceHygiene : ObjectId := ⟨"cn.constitution.art21.healthServicesAspect"⟩ =>
                  { explanation := "卫生是事业的另一个方面，不直接认定个案治疗。" }
          | NOUN "事业" =>
              model healthServices : ObjectId := ⟨"cn.constitution.art21.healthServices"⟩ =>
                { explanation := "医疗卫生事业的发展任务，不直接产生给付资格。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜发展现代医药和我国传统医药
        | VERB "发展" =>
            model developMedicines : ObjectId := ⟨"cn.constitution.art21.developMedicines"⟩ =>
              { explanation := "现代医药、我国传统医药是两个发展对象。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜现代医药和我国传统医药
          | NOUN export_term modernMedicineTerm  -- AI 层级原文：名词短语｜现代医药
            | ADJ "现代" .amod =>
                model modern : ObjectId := ⟨"cn.constitution.art21.modernMedicineAspect"⟩ =>
                  { explanation := "限定第一项所指医药，不能把现代性质代给另一项。" }
            | NOUN "医药" =>
                model modernMedicine : ObjectId := ⟨"cn.constitution.art21.modernMedicine"⟩ =>
                  { explanation := "发展医药的对象之一，和本国传统医药并列。" }
          | CCONJ "和",
              { explanation := "两项均属发展对象，我国仅限后项。" }
          | NOUN .conj export_term domesticTraditionalMedicineTerm  -- AI 层级原文：名词短语｜我国传统医药
            | PRON "我国" .nmod =>
                model domesticTradition := stateNature.subject =>
                  { explanation := "只修饰本国传统医药，不修饰现代医药。" }
            | ADJ "传统" .amod =>
                model traditional : ObjectId := ⟨"cn.constitution.art21.traditionalMedicineAspect"⟩ =>
                  { explanation := "限定第二项医药的传统性质。" }
            | NOUN "医药" =>
                model traditionalMedicine : ObjectId := ⟨"cn.constitution.art21.traditionalMedicine"⟩ =>
                  { explanation := "「我国」直接限定此项；并列不代表对任一疗法作同等效果认定。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜鼓励和支持农村集体经济组织、国家企业事业组织和街道组织举办各种医疗卫生设施
        | VERB as measures  -- AI 层级原文：动词短语｜鼓励和支持
          | VERB "鼓励" =>
              model encourageFacilities : ObjectId := ⟨"cn.constitution.art21.encourageFacilities"⟩ =>
                { explanation := "政策上的鼓励；不从此认定设施审批。" }
          | CCONJ "和"
          | VERB "支持" .conj =>
              model supportFacilities : ObjectId := ⟨"cn.constitution.art21.supportFacilities"⟩ =>
                { explanation := "与鼓励共用举办设施的从句。" }
        | S .ccomp model support := NKind.purpose  -- AI 层级原文：从句｜农村集体经济组织、国家企业事业组织和街道组织举办各种医疗卫生设施
          | NOUN .nsubj .any  -- AI 层级原文：名词短语｜农村集体经济组织、国家企业事业组织和街道组织
            | NOUN condition ruralOrganization use_term boundedRuralRights.ruralCollectiveOrganizationTerm  -- AI 层级原文：名词短语｜农村集体经济组织
              | ADJ "农村" .amod =>
                  model ruralScope := ruralOperatingSystem.ruralScope =>
                    { explanation := "复用第八条的农村范围。" }
              | ADJ "集体" .amod =>
                  model collectiveScope := ruralOperatingSystem.collectiveScope =>
                    { explanation := "复用集体性质，不把同段的街道组织放入其中。" }
              | NOUN "经济" .compound =>
                  model economicScope := ruralOperatingSystem.economicScope =>
                    { explanation := "限定第一类为经济组织。" }
              | NOUN "组织" =>
                  model ruralOrganization := boundedRuralRights.participatingOrganization =>
                    { explanation := "第一类承接第八条农村集体经济组织。" }
            | PUNCT "、"
            | NOUN .conj condition stateInstitution use_term encourageSocialEducation.stateEnterpriseInstitutionTerm  -- AI 层级原文：名词短语｜国家企业事业组织
              | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜国家
                | NOUN "国家" =>
                    model nationalProvider := stateNature.subject =>
                      { explanation := "同时限定企业组织和事业组织，不引申为政府机关。" }
              | NOUN  -- AI 层级原文：名词短语｜企业事业组织
                | NOUN .adjunction .compound as stateBodies model stateKinds : CnLaw.LegalModel.ScopeQuantifier := .existential  -- AI 层级原文：名词短语·修饰｜企业事业
                  | NOUN "企业" =>
                      model enterprise := encourageSocialEducation.enterpriseBranch =>
                        { explanation := "复用第十九条国家企业事业组织的企业侧。" }
                  | NOUN "事业" .conj =>
                      model institution := encourageSocialEducation.institutionBranch =>
                        { explanation := "复用第十九条的事业侧。" }
                | NOUN "组织" =>
                    model stateInstitution := encourageSocialEducation.stateInstitution =>
                      { explanation := "第二类组织承接第十九条的范围。" }
            | CCONJ "和", { explanation := "三类举办主体任选其一，非要求共同举办。" }
            | NOUN .conj condition streetOrganization export_term streetOrganizationsTerm  -- AI 层级原文：名词短语｜街道组织
              | NOUN "街道" .nmod =>
                  model streetScope : ObjectId := ⟨"cn.constitution.art21.streetScope"⟩ =>
                    { explanation := "限定街道组织，不能凭所在地推定为街道办事处。" }
              | NOUN "组织" =>
                  model streetOrganization : ObjectId := ⟨"cn.constitution.art21.streetOrganization"⟩ =>
                    { explanation := "组织类型，并非直接指一个街道办事处。" }
          | VERB condition hostingHealthFacility  -- AI 层级原文：动词短语｜举办各种医疗卫生设施
            | VERB "举办" =>
                model hostingHealthFacility : ObjectId := ⟨"cn.constitution.art21.hostingHealthFacility"⟩ =>
                  { explanation := "所鼓励的行为是举办各种医疗卫生设施。" }
            | NOUN .obj  -- AI 层级原文：名词短语｜各种医疗卫生设施
              | DET "各种" => model facilityKinds : CnLaw.LegalModel.ScopeQuantifier := .universal =>
                  { explanation := "按适用设施种类逐项考察，不限单一种类。" }
              | NOUN .compound model facilityUses : CnLaw.LegalModel.ScopeQuantifier := .existential  -- AI 层级原文：名词短语｜医疗卫生
                | NOUN "医疗" =>
                    model facilityCare := promotePublicHealth.serviceCare =>
                      { explanation := "两种鼓励行为均指举办医疗或卫生设施。" }
                | NOUN "卫生" .conj =>
                    model facilityHygiene := promotePublicHealth.serviceHygiene =>
                      { explanation := "同一设施须有医疗卫生用途之一。" }
              | NOUN "设施" =>
                  model facility : ObjectId := ⟨"cn.constitution.art21.healthcareFacility"⟩ =>
                    { explanation := "是举办的客体，医疗卫生是其用途范围。" }
        , { description := "鼓励和支持共同作用于三类组织办设施；街道组织不径行等同于街道办事处。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜开展群众性的卫生活动
        | VERB "开展" =>
            model runHealthActivities : ObjectId := ⟨"cn.constitution.art21.runHealthActivities"⟩ =>
              { explanation := "国家开展群众性的卫生活动，独立于上一分句。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜群众性的卫生活动
          | ADJ .adjunction .amod  -- AI 层级原文：形容词短语·修饰｜群众性的
            | ADJ "群众性" =>
                model massParticipation : ObjectId := ⟨"cn.constitution.art21.massParticipation"⟩ =>
                  { explanation := "只限定卫生活动，不前移到举办设施或药品发展。" }
            | PART "的", { explanation := "群众性限定卫生活动。", value := .term promotePublicHealth.massParticipation }
          | NOUN "卫生" .nmod =>
              model activityHygiene := promotePublicHealth.serviceHygiene =>
                { explanation := "国家开展活动的卫生领域。" }
          | NOUN "活动" =>
              model healthActivities : ObjectId := ⟨"cn.constitution.art21.healthActivities"⟩ =>
                { explanation := "国家开展的群众性卫生活动，不是前项所支持的唯一设施类型。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜保护人民健康
        | VERB "保护" =>
            model protectHealth : ObjectId := ⟨"cn.constitution.art21.protectHealth"⟩ =>
              { explanation := "保护人民健康，不是给付或个案效果。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜人民健康
          | NOUN "人民" .nmod =>
              use_term popularSovereignty.peopleTerm as people =>
                { explanation := "人民是健康的主体，国家是履行职责的主体。" }
          | NOUN "健康" =>
              model publicHealth : ObjectId := ⟨"cn.constitution.art21.publicHealth"⟩ =>
                { explanation := "保护对象是人民健康；不能由此直接判定个案措施已经实现该目的。" }
      , { description := "「开展」和「保护」仍由国家承接；第二款用同样的排比列举国家职责。" }
    | PUNCT "。"

  | S promoteSports source 21 "2"  -- AI 层级原文：句子｜国家发展体育事业，开展群众性的体育活动，增强人民体质。
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state => { explanation := "体育三项职责共同的法定主体。" }
    | VERB as actions model modality : NKind := .duty  -- AI 层级原文：动词短语｜发展体育事业，开展群众性的体育活动，增强人民体质
      | VERB  -- AI 层级原文：动词短语｜发展体育事业
        | VERB "发展" =>
            model developSports : ObjectId := ⟨"cn.constitution.art21.developSports"⟩ =>
              { explanation := "发展体育事业。" }
        | NOUN .obj export_term sportsServicesTerm  -- AI 层级原文：名词短语｜体育事业
          | NOUN "体育" .nmod =>
              model sportsDomain : ObjectId := ⟨"cn.constitution.art21.sportsDomain"⟩ =>
                { explanation := "体育事业的领域，不沿用医疗卫生事业。" }
          | NOUN "事业" =>
              model sportServices : ObjectId := ⟨"cn.constitution.art21.sportServices"⟩ =>
                { explanation := "体育事业是第二款独立的职责领域。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜开展群众性的体育活动
        | VERB "开展" =>
            model runSports : ObjectId := ⟨"cn.constitution.art21.runSports"⟩ =>
              { explanation := "群众性的体育活动，与上款的卫生活动不同。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜群众性的体育活动
          | ADJ .adjunction .amod  -- AI 层级原文：形容词短语·修饰｜群众性的
            | ADJ "群众性" =>
                model massParticipation : ObjectId := ⟨"cn.constitution.art21.sportsMassParticipation"⟩ =>
                  { explanation := "此处群众性只限定体育活动，不代用卫生活动。" }
            | PART "的", { explanation := "群众性限定体育活动。" }
          | NOUN "体育" .nmod =>
              model activityDomain := promoteSports.sportsDomain =>
                { explanation := "体育活动与培养体质目的关联，非卫生设施。" }
          | NOUN "活动" =>
              model sportsActivities : ObjectId := ⟨"cn.constitution.art21.sportsActivities"⟩ =>
                { explanation := "群众性在本款限定体育活动，不复用上款卫生活动的对象。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜增强人民体质
        | VERB "增强" =>
            model strengthenPhysique : ObjectId := ⟨"cn.constitution.art21.strengthenPhysique"⟩ =>
              { explanation := "目标是人民体质，不断言个体已达标。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜人民体质
          | NOUN "人民" .nmod =>
              use_term popularSovereignty.peopleTerm as people =>
                { explanation := "人民是体质的主体，国家是履行职责的主体。" }
          | NOUN "体质" =>
              model physique : ObjectId := ⟨"cn.constitution.art21.physique"⟩ =>
                { explanation := "第三项以增强人民体质为目标，不推出具体公民的结果。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.HealthAndSports

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«006-EconomicSystem»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«008-CollectiveEconomy»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«017-CollectiveEnterprise»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«019-Education»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«021-HealthAndSports»

namespace CnLaw.StaticArticle21Checks
open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLaw.Semantics.Constitution.EthnicRelations CnLaw.Semantics.Constitution.EconomicSystem CnLaw.Semantics.Constitution.CollectiveEconomy
open CnLaw.Semantics.Constitution.CollectiveEnterprise CnLaw.Semantics.Constitution.Education
open CnLaw.Semantics.Constitution.Tests.Sources
private def states := [FactStatus.established,.negated,.undetermined]
private def state : ObjectId := ⟨"cn-prc"⟩
private def id19 (s : String) : ObjectId := ⟨"cn.constitution.art19." ++ s⟩
private def id21 (s : String) : ObjectId := ⟨"cn.constitution.art21." ++ s⟩
private def subjectPeople : ObjectId := ⟨"cn.constitution.people"⟩
open CnLaw.Semantics.Constitution.HealthAndSports
private def inputs := [article1,article2,article4,article6,article8,article17,article19,article21]
private def selectedRows (article : Article Edition Label Bindings) (e : Edition) (owner : Lean.Name)
    (actions : List Lean.Name) : Option (List (NKind × ObjectId × ObjectId × List ObjectId)) := do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (article.key owner) e).toOption
  let rows ← actions.mapM fun name => do
    let hit ← (query s name).toOption
    let frame ← hit.cursor.predication.toOption
    let kind ← frame.modality
    let keys ← (frame.participationDemands (0 : Nat)).toOption
    keys.mapM fun k => do
      let .participation p := k.role | none
      guard (p.subject.identity == .object state && p.predicate.occurrence == hit.id && k.site == s.record.site)
      return (kind,← p.predicate.identity,p.target.identity,p.qualifiers.map (·.identity))
  return rows.flatten
private def observedRows (article : Article Edition Label Bindings) (e : Edition) (owner : Lean.Name)
    (actions : List Lean.Name) (scope : FactStatus) (actor : ObjectId) (performed : ObjectId → ObjectId → FactStatus)
    (facet : ObjectId → ObjectId → ObjectId → FactStatus) (onlyActor : Bool := false) :
    Option (List (ObjectId × ObjectId × FactStatus)) := do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (article.key owner) e).toOption
  let groups ← actions.mapM fun name => do
    let frame ← (← (query s name).toOption).cursor.predication.toOption
    let keys ← (frame.participationDemands (0 : Nat)).toOption
    let rows ← keys.mapM fun k => do
      let .participation p := k.role | none
      let verb ← p.predicate.identity
      let qs ← k.participationQualificationDemands
      let details ← qs.mapM fun q => do
        let .participationQualification value := q.role | none
        return (q,facet verb p.target.identity value.edge.member.identity)
      let report ← k.qualifiedParticipationReport scope actor ((k,performed verb p.target.identity) :: details)
      return if onlyActor && .object actor != p.subject.identity then none else some (verb,p.target.identity,report.applicability.and report.observed)
    return rows.filterMap id
  return groups.flatten
private def modeAt (article : Article Edition Label Bindings) (owner field : Lean.Name) (kind : NKind) : Bool :=
  (show Option Bool from do
    let db ← (History.registryFor inputs).toOption
    let s ← (db.atEdition (article.key owner) .enacted1982).toOption
    let hit ← (query s field).toOption
    return hit.cursor.modality == some kind).getD false
private def purposeAt (article : Article Edition Label Bindings) (e : Edition) (owner field : Lean.Name)
    (provider item : ObjectId) : Option (PurposeDemand Nat) := do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (article.key owner) e).toOption
  let p ← (← (query s field).toOption).cursor.purposeFrame.toOption
  (p.demands 0 provider item).toOption
private def sites21 := (HistoricalCorpus.checkedSites inputs article21).getD []
#guard sites21.length == 12
#guard (sites21.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sites21.filter (·.source.provision.paragraph == "1")).length == 6
#guard (sites21.filter (·.source.provision.paragraph == "2")).length == 6
#guard modeAt article21 `promotePublicHealth `promotePublicHealth.modality .duty
#guard modeAt article21 `promoteSports `promoteSports.modality .duty
private def healthActions := [`promotePublicHealth.developServices,`promotePublicHealth.developMedicines,`promotePublicHealth.runHealthActivities,`promotePublicHealth.protectHealth]
private def sportsActions := [`promoteSports.developSports,`promoteSports.runSports,`promoteSports.strengthenPhysique]
private def healthShape e := selectedRows article21 e `promotePublicHealth healthActions
private def sportsShape e := selectedRows article21 e `promoteSports sportsActions
#guard (healthShape .enacted1982).any fun rows => (rows[1]?).any (fun (_,_,a,_) => (rows[2]?).any (fun (_,_,b,_) => a != b))
#guard (healthShape .enacted1982).any fun rows => (sportsShape .enacted1982).any fun sports => (rows[3]?).any (fun (_,_,a,_) => (sports[1]?).any (fun (_,_,b,_) => a != b))
private def organizer : ObjectId := ⟨"case.neighborhood-organization"⟩
private def clinic : ObjectId := ⟨"case.clinic"⟩
private def supportKeys := [`promotePublicHealth.ruralOrganization,`promotePublicHealth.stateInstitution,`promotePublicHealth.streetOrganization,`promotePublicHealth.hostingHealthFacility]
private def purpose21 e := purposeAt article21 e `promotePublicHealth `promotePublicHealth.support organizer clinic
private def supportStatus (scope a b c host : FactStatus) : Option FactStatus := do
  let d ← purpose21 .enacted1982
  guard (d.plan.inputs == supportKeys)
  return (d.assessment scope (d.premises.map (·.direct) |>.zip [a,b,c,host])).status
#guard modeAt article21 `promotePublicHealth `promotePublicHealth.support .purpose
#guard supportStatus .established .established .negated .negated .established == some .established
#guard supportStatus .established .negated .established .negated .established == some .established
#guard supportStatus .established .negated .negated .established .established == some .established
#guard supportStatus .established .negated .negated .undetermined .established == some .undetermined
#guard supportStatus .established .established .negated .negated .negated == some .negated
private def expectedMeasures (status : FactStatus) : List (NKind × ObjectId × FactStatus) := [(.purpose,id21 "encourageFacilities",status),(.purpose,id21 "supportFacilities",status)]
private def facilities (category : ObjectId) (hosts : FactStatus) : Option (List (NKind × ObjectId × FactStatus)) := do
  let d ← purpose21 .enacted1982
  let [rural,national,street,conduct] := d.premises | none
  let facts ← [rural,national,street].mapM fun p => do
    let .qualifiedMembership provider source _ := p.direct.role | none
    guard (provider == organizer)
    return (p.direct,FactStatus.ofBool (source.identity == category))
  let .qualifiedRelation provider op target asset := conduct.direct.role | none
  guard (provider == organizer && op == id21 "hostingHealthFacility" && target == id21 "healthcareFacility" && asset == clinic)
  return d.applicability state .established (facts ++ [(conduct.direct,hosts)])
#guard [⟨"cn.constitution.art8.ruralCollectiveEconomicOrganization"⟩,id19 "stateInstitution",id21 "streetOrganization"].all fun category => facilities category .established == some (expectedMeasures .established)
#guard facilities (id21 "streetOrganization") .undetermined == some (expectedMeasures .undetermined)
#guard facilities (id21 "healthActivities") .established == some (expectedMeasures .negated)
#guard History.supportedEditions.all fun e => (healthShape e).any fun rows => rows.map (fun (_,a,t,_) => (a,t)) == [(id21 "developServices",id21 "healthServices"),(id21 "developMedicines",id21 "modernMedicine"),(id21 "developMedicines",id21 "traditionalMedicine"),(id21 "runHealthActivities",id21 "healthActivities"),(id21 "protectHealth",id21 "publicHealth")]
private def healthRows actor evidence := observedRows article21 .enacted1982 `promotePublicHealth healthActions .established actor (fun _ _ => .established) evidence true
private def sportsRows actor evidence := observedRows article21 .enacted1982 `promoteSports sportsActions .established actor (fun _ _ => .established) evidence true
#guard (sportsRows state (fun _ _ _ => .established)).map (List.map (·.2.1)) == some [id21 "sportServices",id21 "sportsActivities",id21 "physique"]
private def refinedFacility (classified : ObjectId) (typeEvidence : FactStatus) (branch : Option ObjectId := none)
    (authority : ObjectId := state) (missing : Option ObjectId := none) : Option (List (NKind × ObjectId × FactStatus)) := do
  let d ← purpose21 .enacted1982
  let [rural,national,street,conduct] := d.premises | none
  let [hosting,care,hygiene] := conduct.refinements | none
  let .relation who op asset := hosting.role | none
  let .association assetC categoryC useC := care.role | none
  let .association assetH categoryH useH := hygiene.role | none
  guard (who == organizer && asset == clinic && op == id21 "hostingHealthFacility" && assetC == clinic && assetH == clinic && categoryC == id21 "healthcareFacility" && categoryH == categoryC && useC == id21 "medicalCare" && useH == id21 "healthServicesAspect")
  let facts ← national.refinements.mapM fun key => do
    let .membership who country kind := key.role | none
    guard (who == organizer && country == state)
    return (key,FactStatus.ofBool (some kind == branch))
  let .qualifiedMembership who streetClass _ := street.direct.role | none
  guard (who == organizer && streetClass.identity == id21 "streetOrganization")
  let measures ← d.measures.mapM fun (action,key) => do
    let .qualifiedRelation issuer verb who asset := key.role | none
    guard (issuer == state && verb == action && who == organizer && asset == clinic)
    return (key,if some action == missing then .undetermined else .established)
  let obs := [(rural.direct,.negated),(street.direct,.ofBool branch.isNone),(hosting,.established),
    (care,if branch.isSome && classified == clinic then typeEvidence else .negated),
    (hygiene,if branch.isNone && classified == clinic then typeEvidence else .negated)] ++ facts ++ measures
  return d.performance authority .established obs
#guard refinedFacility clinic .established == some (expectedMeasures .established)
#guard refinedFacility clinic .undetermined == some (expectedMeasures .undetermined)
#guard refinedFacility organizer .established == some (expectedMeasures .negated)
private def sportsScope21 (actor : ObjectId) (evidence : ObjectId → ObjectId → ObjectId → FactStatus) : Option (NKind × FactStatus) := do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (article21.key `promoteSports) .enacted1982).toOption
  let verb ← (query s `promoteSports.runSports).toOption
  let frame ← verb.cursor.predication.toOption
  let kind ← frame.modality
  let [key] ← (frame.participationDemands (0 : Nat)).toOption | none
  let .participation p := key.role | none
  guard (p.subject.identity == .object actor && kind == .duty)
  let qs ← key.participationQualificationDemands
  let [amod] := qs.filter (fun q => match q.role with | .participationQualification v => v.edge.relation == .amod | _ => false) | none
  let .participationQualification v := amod.role | none
  let action ← p.predicate.identity
  return (kind,amod.read [(amod,evidence action p.target.identity v.edge.member.identity)])
#guard sportsScope21 state (fun act target style => if (act,target,style) == (id21 "runSports",id21 "sportsActivities",id21 "sportsMassParticipation") then .established else .negated) == some (.duty,.established)
#guard (HistoricalCorpus.checkedSites inputs article21).isSome
#guard (HistoricalCorpus.checkedSites inputs article21 (fun site index => if site.source.provision.paragraph == "1" then
 (HistoricalCorpus.childSpellings index).any fun groups => groups.contains ["群众性的","卫生","活动"] && groups.contains ["现代医药","和","我国传统医药"] && groups.contains ["农村集体经济组织、国家企业事业组织和街道组织","举办各种医疗卫生设施"] else true)).isSome
#guard (HistoricalCorpus.checkedSites inputs article21 (fun site index => if site.source.provision.paragraph == "2" then
 (HistoricalCorpus.childSpellings index).any fun groups => groups.contains ["群众性的","体育","活动"] else true)).isSome
#guard (healthRows state (fun _ _ key => if key == id21 "massParticipation" then .undetermined else .established)).map (List.filter (·.2.2 != .established)) == some [(id21 "runHealthActivities",id21 "healthActivities",.undetermined)]
#guard (healthRows state (fun _ target key => if target == id21 "traditionalMedicine" && key == state then .undetermined else .established)).map (List.filter (·.2.2 != .established)) == some [(id21 "developMedicines",id21 "traditionalMedicine",.undetermined)]
#guard (healthRows state (fun act obj key => if act == id21 "developServices" && obj == id21 "healthServices" && key == id21 "healthServicesAspect" then .negated else .established)).map (List.filter (·.2.2 != .established)) == some [(id21 "developServices",id21 "healthServices",.negated)]
#guard (sportsRows state (fun _ _ key => if key == subjectPeople then .undetermined else .established)).map (List.filter (·.2.2 != .established)) == some [(id21 "strengthenPhysique",id21 "physique",.undetermined)]
#guard healthRows ⟨"other"⟩ (fun _ _ _ => .established) == some [] && sportsRows ⟨"other"⟩ (fun _ _ _ => .established) == some []
#guard History.supportedEditions.all fun e => (sportsShape e).any fun rows => rows == [(.duty,id21 "developSports",id21 "sportServices",[id21 "sportsDomain"]),(.duty,id21 "runSports",id21 "sportsActivities",[id21 "sportsMassParticipation",id21 "sportsDomain"]),(.duty,id21 "strengthenPhysique",id21 "physique",[subjectPeople])]
#guard (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (article21.key `promoteSports) .enacted1982).toOption
  let hit ← (query s `promoteSports.runSports).toOption
  let frame ← hit.cursor.predication.toOption
  let changed := s.record.tree.rows.zipIdx.map fun (row,i) => if i == frame.object.id then {row with grammar := {row.grammar with dependency := some .obl}} else row
  let cert ← certify changed
  return cert.index.text == s.record.tree.index.text && !validate s s.record.site changed).getD false
#guard [id19 "educationEnterpriseOrganizer",id19 "educationInstitutionOrganizer"].all fun branch => [id21 "encourageFacilities",id21 "supportFacilities"].all fun missing =>
  (refinedFacility clinic .established (some branch) state (some missing)).any fun results => results.map (·.2.1) == [id21 "encourageFacilities",id21 "supportFacilities"] && results.filter (·.2.2 != .established) == [(.purpose,missing,.undetermined)]
#guard refinedFacility clinic .established (some (id19 "educationInstitutionOrganizer")) ⟨"other"⟩ (some (id21 "supportFacilities")) == some [] && refinedFacility clinic .established (some (id21 "healthActivities")) state (some (id21 "encourageFacilities")) == some (expectedMeasures .negated)
#guard states.all fun a => states.all fun b => states.all fun c => states.all fun d => supportStatus .established a b c d == some ((a.or (b.or c)).and d)

end CnLaw.StaticArticle21Checks
CNLAW-END-TESTS -/
