-- @audit-tag preamble-sources
import CnLaw.Kernel.Syntax.Tree.Predication
import CnLaw.Kernel.Syntax.Tree.DirectExport
import CnLaw.Kernel.Syntax.Compiler.StaticRoster
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«015-EconomicOrder»
import CnLaw.Semantics.Constitution.«0-Preamble».«001-HistoricalOrigins»
import CnLaw.Semantics.Constitution.«0-Preamble».«002-ModernTransformation»
import CnLaw.Semantics.Constitution.«0-Preamble».«003-TwentiethCentury»
import CnLaw.Semantics.Constitution.«0-Preamble».«004-XinhaiRevolution»
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Semantics.Constitution.«0-Preamble».«006-SocialistTransformation»
import CnLaw.Semantics.Constitution.«0-Preamble».«007-FundamentalTasks»
import CnLaw.Semantics.Constitution.«0-Preamble».«008-DefenseOfPoliticalSystem»
import CnLaw.Semantics.Constitution.«0-Preamble».«009-NationalReunification»
import CnLaw.Semantics.Constitution.«0-Preamble».«010-UnitedFront»
import CnLaw.Semantics.Constitution.«0-Preamble».«011-EthnicRelations»
import CnLaw.Semantics.Constitution.«0-Preamble».«012-InternationalRelations»
import CnLaw.Semantics.Constitution.«0-Preamble».«013-ConstitutionalStatusAndDuty»

namespace CheckPreamble
open CnLaw CnLaw.Syntax.Static CnLaw.Objects CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.Preamble
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

-- The generic compiled source roster includes actual imported declarations;
-- no hand-written list of author values or duplicate aggregate.
private def articles : List (Article Edition Label Bindings) := registered_articles%
private def shards := articles.filter (·.name == Paragraph01.preamble.name)
private def bodyKey (owner : Lean.Name) := Paragraph01.preamble.key owner
private def registry := registryFor articles
private def identitiesAt (e : Edition) : Option Bool := do
  let db ← registry.toOption
  let pla ← (db.atEdition (bodyKey `plaHistory) e).toOption
  let cppcc ← (db.atEdition (bodyKey `cppccRole) e).toOption
  let a ← (pla.term `plaHistory.plaTerm).toOption
  let b ← (cppcc.term `cppccRole.cppccTerm).toOption
  guard (a.origin.objectId.toOption == some ⟨"cn-pla"⟩ &&
    b.origin.objectId.toOption == some ⟨"cn-cppcc"⟩ && a.origin.modality.isNone && b.origin.modality.isNone)
  guard (a.spelling == "中国人民解放军" && b.spelling == "中国人民政治协商会议" &&
    pla.record.site.address == .sentence "6" 4 [] && cppcc.record.site.address == .sentence "10" 3 [])
  guard (pla.record.site.source.provision.article == ArticleId.body &&
    cppcc.record.site.source.provision.article == ArticleId.body)
  -- Equal text cannot change an unnumbered body into a numbered article.
  let site := pla.record.site
  let wrong : Site := {site with
    position := {site.position with article := .ordinary 1}
    source := {site.source with provision := {site.source.provision with article := .ordinary 1}}}
  guard (!validate pla wrong pla.record.tree.rows)
  let closing ← (db.atEdition (bodyKey `constitutionalDuty) e).toOption
  let must ← (query closing `constitutionalDuty.duty).toOption
  let duties ← (query closing `constitutionalDuty.implementationKind).toOption
  guard (must.cursor.spelling == "必须" && must.cursor.modality == some .duty &&
    duties.cursor.spelling == "职责" && duties.cursor.modality == some .duty)
  let source ← (db.atEdition (bodyKey `constitutionStatus) e).toOption
  let basic ← (query source `constitutionStatus.basicLaw).toOption
  let [status] ← basic.cursor.copularPredications.toOption | none
  guard (status.copula.modality.isNone && status.nominal.spelling == "国家的根本法")
  return true

#guard shards.length == 13
#guard (shards.flatMap (·.sentences)).length == 53
#guard shards.all (fun a => a.name == Paragraph01.preamble.name && a.instrument == Paragraph01.preamble.instrument)
#guard supportedEditions.all fun e => identitiesAt e == some true
#guard (shards.mapM (fun part => checkedSites articles part)).any fun grouped =>
  let sites := grouped.flatten
  sites.length == 218 && sites.all (fun s => s.source.provision.article == ArticleId.body)
#guard supportedEditions.all fun e =>
  (shards.mapM (fun part => checkedSitesAt articles part e)).any fun grouped =>
    let sites := grouped.flatten
    sites.length == (if e == .enacted1982 || e == .amended1988 then 35 else 37) &&
    (sites.map (·.position.path)).eraseDups.length == sites.length &&
    (sites.map (·.address.key)).eraseDups.length == sites.length

-- Genuine markers and exact source/edition: the same named organization is
-- not an assertion that a later Article 1 interpretation existed earlier.
private def sourceMarkersAt (e : Edition) : Option Bool := do
  let db ← registry.toOption
  let names : List Lean.Name := [`paragraph5sentence1_1982,
    `paragraph7sentence1_1982,
    `paragraph7sentence1_1999,
    `paragraph7sentence3_1982,
    `paragraph7sentence4_1993,
    `paragraph7sentence4_1999,
    `paragraph7sentence4_2004,
    `paragraph7sentence4_2018,
    `paragraph10sentence2_1982,
    `paragraph10sentence2_2004,
    `paragraph10sentence2_2018,
    `paragraph10sentence4_1993]
  let mut count := 0
  for name in names do
    if let .ok selected := db.atEdition (bodyKey name) e then
      let choice ← (query selected (name ++ `party)).toOption
      guard (choice.cursor.spelling == "中国共产党" &&
        choice.cursor.objectId.toOption == some ⟨"cn-cpc"⟩ &&
        choice.cursor.modality.isNone && selected.record.site.source.provision.article == ArticleId.body)
      count := count + 1
  guard (count == (if e == .enacted1982 || e == .amended1988 then 4 else 5))
  let numberSources : List (Lean.Name × Nat) := [(`paragraph2sentence1_1982, 1840),
    (`paragraph2sentence1_2004, 1840),
    (`paragraph2sentence1_2018, 1840),
    (`paragraph3sentence1_1982, 20)]
  let mut numbers := 0
  for (name, amount) in numberSources do
    if let .ok selected := db.atEdition (bodyKey name) e then
      let hit ← (query selected (name ++ `historicalNumber)).toOption
      guard (hit.cursor.binding.bind (·.meaning) == some (.quantityMagnitude amount) &&
        hit.cursor.modality.isNone && selected.record.site.source.provision.article == ArticleId.body)
      numbers := numbers + 1
  guard (numbers == 2)
  let quantified : List (Lean.Name × Lean.Name) := [(`paragraph7sentence1_1982, `both),
    (`constructionDuty, `allEligible),
    (`constitutionalDuty, `allInstitutions),
    (`constitutionalDuty, `allParties),
    (`constitutionalDuty, `allAssociations),
    (`constitutionalDuty, `allUnits)]
  let mut quantifierCount := 0
  for (name, field) in quantified do
    if let .ok selected := db.atEdition (bodyKey name) e then
      let hit ← (query selected (name ++ field)).toOption
      guard (hit.cursor.binding.bind (·.meaning) == some (.quantifier .universal) &&
        hit.cursor.modality.isNone && selected.record.site.source.provision.article == ArticleId.body)
      quantifierCount := quantifierCount + 1
  guard (quantifierCount == (if e == .enacted1982 || e == .amended1988 || e == .amended1993 then 6 else 5))
  return true
#guard supportedEditions.all fun e => sourceMarkersAt e == some true

-- The source-local typed identities are concepts / act types, not facts that
-- those acts occurred, or new authority / obligations. Check every exact selected
-- occurrence in all six historical versions, including distinct policy revisions.
private def conceptMarkersAt (e : Edition) : Option Nat := do
  let db ← registry.toOption
  let rows : List (Lean.Name × Lean.Name × String × String) := [(`paragraph6sentence3_1982, `regime, "cn.constitution.peoplesDemocraticDictatorship", "人民民主专政"),
    (`paragraph7sentence2_1982, `conductModernization, "cn.preamble.conductModernization", "进行"),
    (`paragraph7sentence2_1982, `modernization, "cn.preamble.socialistModernization", "社会主义现代化建设"),
    (`paragraph7sentence2_1993, `initialStage, "cn.preamble.socialismInitialStage", "社会主义初级阶段"),
    (`paragraph7sentence2_1999, `initialStage, "cn.preamble.socialismInitialStage", "社会主义初级阶段"),
    (`paragraph7sentence3_1982, `maintainRegime, "cn.preamble.maintainRegime", "坚持"),
    (`paragraph7sentence3_1982, `regime, "cn.constitution.peoplesDemocraticDictatorship", "人民民主专政"),
    (`paragraph7sentence3_1982, `maintainSocialistRoad, "cn.preamble.maintainSocialistRoad", "坚持"),
    (`paragraph7sentence3_1982, `socialistRoad, "cn.preamble.socialistRoad", "社会主义道路"),
    (`paragraph7sentence3_1982, `improveSocialistInstitutions, "cn.preamble.improveSocialistInstitutions", "完善"),
    (`paragraph7sentence3_1982, `socialistInstitutions, "cn.preamble.socialistInstitutions", "社会主义的各项制度"),
    (`paragraph7sentence3_1982, `developSocialistDemocracy, "cn.preamble.developSocialistDemocracy", "发展"),
    (`paragraph7sentence3_1982, `socialistDemocracy, "cn.preamble.socialistDemocracy", "社会主义民主"),
    (`paragraph7sentence3_1982, `strengthenSocialistLegalSystem, "cn.preamble.strengthenSocialistLegalSystem", "健全"),
    (`paragraph7sentence3_1982, `socialistLegalSystem, "cn.preamble.socialistLegalSystem", "社会主义法制"),
    (`paragraph7sentence3_1982, `realizeSectorModernization, "cn.preamble.realizeSectorModernization", "实现"),
    (`paragraph7sentence3_1982, `sectorModernization, "cn.preamble.fourSectorModernization", "工业、农业、国防和科学技术的现代化"),
    (`paragraph7sentence3_1982, `developmentGoal, "cn.preamble.highCivilizationDemocracyGoal", "高度文明、高度民主的社会主义国家"),
    (`paragraph7sentence3_1993, `conductModernization, "cn.preamble.conductModernization", "进行"),
    (`paragraph7sentence3_1993, `modernization, "cn.preamble.socialistModernization", "社会主义现代化建设"),
    (`paragraph7sentence3_1999, `conductModernization, "cn.preamble.conductModernization", "进行"),
    (`paragraph7sentence3_1999, `modernization, "cn.preamble.socialistModernization", "社会主义现代化建设"),
    (`paragraph7sentence3_2004, `conductModernization, "cn.preamble.conductModernization", "进行"),
    (`paragraph7sentence3_2004, `modernization, "cn.preamble.socialistModernization", "社会主义现代化建设"),
    (`paragraph7sentence4_1993, `maintainRegime, "cn.preamble.maintainRegime", "坚持"),
    (`paragraph7sentence4_1993, `regime, "cn.constitution.peoplesDemocraticDictatorship", "人民民主专政"),
    (`paragraph7sentence4_1993, `maintainSocialistRoad, "cn.preamble.maintainSocialistRoad", "坚持"),
    (`paragraph7sentence4_1993, `socialistRoad, "cn.preamble.socialistRoad", "社会主义道路"),
    (`paragraph7sentence4_1993, `maintainReformOpening, "cn.preamble.maintainReformOpening", "坚持"),
    (`paragraph7sentence4_1993, `reformOpening, "cn.preamble.reformOpening", "改革开放"),
    (`paragraph7sentence4_1993, `improveSocialistInstitutions, "cn.preamble.improveSocialistInstitutions", "完善"),
    (`paragraph7sentence4_1993, `socialistInstitutions, "cn.preamble.socialistInstitutions", "社会主义的各项制度"),
    (`paragraph7sentence4_1993, `developSocialistDemocracy, "cn.preamble.developSocialistDemocracy", "发展"),
    (`paragraph7sentence4_1993, `socialistDemocracy, "cn.preamble.socialistDemocracy", "社会主义民主"),
    (`paragraph7sentence4_1993, `strengthenSocialistLegalSystem, "cn.preamble.strengthenSocialistLegalSystem", "健全"),
    (`paragraph7sentence4_1993, `socialistLegalSystem, "cn.preamble.socialistLegalSystem", "社会主义法制"),
    (`paragraph7sentence4_1993, `realizeSectorModernization, "cn.preamble.realizeSectorModernization", "实现"),
    (`paragraph7sentence4_1993, `sectorModernization, "cn.preamble.fourSectorModernization", "工业、农业、国防和科学技术的现代化"),
    (`paragraph7sentence4_1993, `developmentGoal, "cn.preamble.prosperousDemocraticCivilizedGoal", "富强、民主、文明的社会主义国家"),
    (`paragraph7sentence4_1999, `maintainRegime, "cn.preamble.maintainRegime", "坚持"),
    (`paragraph7sentence4_1999, `regime, "cn.constitution.peoplesDemocraticDictatorship", "人民民主专政"),
    (`paragraph7sentence4_1999, `maintainSocialistRoad, "cn.preamble.maintainSocialistRoad", "坚持"),
    (`paragraph7sentence4_1999, `socialistRoad, "cn.preamble.socialistRoad", "社会主义道路"),
    (`paragraph7sentence4_1999, `maintainReformOpening, "cn.preamble.maintainReformOpening", "坚持"),
    (`paragraph7sentence4_1999, `reformOpening, "cn.preamble.reformOpening", "改革开放"),
    (`paragraph7sentence4_1999, `improveSocialistInstitutions, "cn.preamble.improveSocialistInstitutions", "完善"),
    (`paragraph7sentence4_1999, `socialistInstitutions, "cn.preamble.socialistInstitutions", "社会主义的各项制度"),
    (`paragraph7sentence4_1999, `developSocialistMarketEconomy, "cn.preamble.developSocialistMarketEconomy", "发展"),
    (`paragraph7sentence4_1999, `marketEconomy, "cn.constitution.art11.socialistMarketEconomy", "社会主义市场经济"),
    (`paragraph7sentence4_1999, `developSocialistDemocracy, "cn.preamble.developSocialistDemocracy", "发展"),
    (`paragraph7sentence4_1999, `socialistDemocracy, "cn.preamble.socialistDemocracy", "社会主义民主"),
    (`paragraph7sentence4_1999, `strengthenSocialistLegalSystem, "cn.preamble.strengthenSocialistLegalSystem", "健全"),
    (`paragraph7sentence4_1999, `socialistLegalSystem, "cn.preamble.socialistLegalSystem", "社会主义法制"),
    (`paragraph7sentence4_1999, `realizeSectorModernization, "cn.preamble.realizeSectorModernization", "实现"),
    (`paragraph7sentence4_1999, `sectorModernization, "cn.preamble.fourSectorModernization", "工业、农业、国防和科学技术的现代化"),
    (`paragraph7sentence4_1999, `developmentGoal, "cn.preamble.prosperousDemocraticCivilizedGoal", "富强、民主、文明的社会主义国家"),
    (`paragraph7sentence4_2004, `maintainRegime, "cn.preamble.maintainRegime", "坚持"),
    (`paragraph7sentence4_2004, `regime, "cn.constitution.peoplesDemocraticDictatorship", "人民民主专政"),
    (`paragraph7sentence4_2004, `maintainSocialistRoad, "cn.preamble.maintainSocialistRoad", "坚持"),
    (`paragraph7sentence4_2004, `socialistRoad, "cn.preamble.socialistRoad", "社会主义道路"),
    (`paragraph7sentence4_2004, `maintainReformOpening, "cn.preamble.maintainReformOpening", "坚持"),
    (`paragraph7sentence4_2004, `reformOpening, "cn.preamble.reformOpening", "改革开放"),
    (`paragraph7sentence4_2004, `improveSocialistInstitutions, "cn.preamble.improveSocialistInstitutions", "完善"),
    (`paragraph7sentence4_2004, `socialistInstitutions, "cn.preamble.socialistInstitutions", "社会主义的各项制度"),
    (`paragraph7sentence4_2004, `developSocialistMarketEconomy, "cn.preamble.developSocialistMarketEconomy", "发展"),
    (`paragraph7sentence4_2004, `marketEconomy, "cn.constitution.art11.socialistMarketEconomy", "社会主义市场经济"),
    (`paragraph7sentence4_2004, `developSocialistDemocracy, "cn.preamble.developSocialistDemocracy", "发展"),
    (`paragraph7sentence4_2004, `socialistDemocracy, "cn.preamble.socialistDemocracy", "社会主义民主"),
    (`paragraph7sentence4_2004, `strengthenSocialistLegalSystem, "cn.preamble.strengthenSocialistLegalSystem", "健全"),
    (`paragraph7sentence4_2004, `socialistLegalSystem, "cn.preamble.socialistLegalSystem", "社会主义法制"),
    (`paragraph7sentence4_2004, `realizeSectorModernization, "cn.preamble.realizeSectorModernization", "实现"),
    (`paragraph7sentence4_2004, `sectorModernization, "cn.preamble.fourSectorModernization", "工业、农业、国防和科学技术的现代化"),
    (`paragraph7sentence4_2004, `promoteThreeCivilizations, "cn.preamble.promoteThreeCivilizations", "推动"),
    (`paragraph7sentence4_2004, `civilizationsCoordination, "cn.preamble.threeCivilizationsCoordination", "物质文明、政治文明和精神文明协调发展"),
    (`paragraph7sentence4_2004, `developmentGoal, "cn.preamble.prosperousDemocraticCivilizedGoal", "富强、民主、文明的社会主义国家"),
    (`paragraph7sentence4_2018, `maintainRegime, "cn.preamble.maintainRegime", "坚持"),
    (`paragraph7sentence4_2018, `regime, "cn.constitution.peoplesDemocraticDictatorship", "人民民主专政"),
    (`paragraph7sentence4_2018, `maintainSocialistRoad, "cn.preamble.maintainSocialistRoad", "坚持"),
    (`paragraph7sentence4_2018, `socialistRoad, "cn.preamble.socialistRoad", "社会主义道路"),
    (`paragraph7sentence4_2018, `maintainReformOpening, "cn.preamble.maintainReformOpening", "坚持"),
    (`paragraph7sentence4_2018, `reformOpening, "cn.preamble.reformOpening", "改革开放"),
    (`paragraph7sentence4_2018, `improveSocialistInstitutions, "cn.preamble.improveSocialistInstitutions", "完善"),
    (`paragraph7sentence4_2018, `socialistInstitutions, "cn.preamble.socialistInstitutions", "社会主义的各项制度"),
    (`paragraph7sentence4_2018, `developSocialistMarketEconomy, "cn.preamble.developSocialistMarketEconomy", "发展"),
    (`paragraph7sentence4_2018, `marketEconomy, "cn.constitution.art11.socialistMarketEconomy", "社会主义市场经济"),
    (`paragraph7sentence4_2018, `developSocialistDemocracy, "cn.preamble.developSocialistDemocracy", "发展"),
    (`paragraph7sentence4_2018, `socialistDemocracy, "cn.preamble.socialistDemocracy", "社会主义民主"),
    (`paragraph7sentence4_2018, `strengthenSocialistRuleOfLaw, "cn.preamble.strengthenSocialistRuleOfLaw", "健全"),
    (`paragraph7sentence4_2018, `socialistRuleOfLaw, "cn.preamble.socialistRuleOfLaw", "社会主义法治"),
    (`paragraph7sentence4_2018, `implementNewDevelopmentConcept, "cn.preamble.implementNewDevelopmentConcept", "贯彻"),
    (`paragraph7sentence4_2018, `newDevelopmentConcept, "cn.preamble.newDevelopmentConcept", "新发展理念"),
    (`paragraph7sentence4_2018, `realizeSectorModernization, "cn.preamble.realizeSectorModernization", "实现"),
    (`paragraph7sentence4_2018, `sectorModernization, "cn.preamble.fourSectorModernization", "工业、农业、国防和科学技术的现代化"),
    (`paragraph7sentence4_2018, `promoteFiveCivilizations, "cn.preamble.promoteFiveCivilizations", "推动"),
    (`paragraph7sentence4_2018, `civilizationsCoordination, "cn.preamble.fiveCivilizationsCoordination", "物质文明、政治文明、精神文明、社会文明、生态文明协调发展"),
    (`paragraph7sentence4_2018, `developmentGoal, "cn.preamble.modernPowerGoal", "富强民主文明和谐美丽的社会主义现代化强国"),
    (`paragraph7sentence4_2018, `realizeNationalRejuvenation, "cn.preamble.realizeNationalRejuvenation", "实现"),
    (`paragraph7sentence4_2018, `nationalRejuvenation, "cn.preamble.nationalRejuvenation", "中华民族伟大复兴"),
    (`paragraph10sentence2_1982, `democraticParties, "cn.preamble.democraticParties", "各民主党派"),
    (`paragraph10sentence2_1982, `peoplesGroups, "cn.preamble.peoplesGroups", "各人民团体"),
    (`paragraph10sentence2_1982, `unitedFront, "cn.preamble.patrioticUnitedFront", "爱国统一战线"),
    (`paragraph10sentence2_2004, `democraticParties, "cn.preamble.democraticParties", "各民主党派"),
    (`paragraph10sentence2_2004, `peoplesGroups, "cn.preamble.peoplesGroups", "各人民团体"),
    (`paragraph10sentence2_2004, `unitedFront, "cn.preamble.patrioticUnitedFront", "爱国统一战线"),
    (`paragraph10sentence2_2018, `democraticParties, "cn.preamble.democraticParties", "各民主党派"),
    (`paragraph10sentence2_2018, `peoplesGroups, "cn.preamble.peoplesGroups", "各人民团体"),
    (`paragraph10sentence2_2018, `unitedFront, "cn.preamble.patrioticUnitedFront", "爱国统一战线"),
    (`cppccRole, `broadRepresentation, "cn.preamble.broadRepresentation", "广泛代表性"),
    (`paragraph10sentence4_1993, `multipartyCooperation, "cn.preamble.multipartyCooperation", "多党合作"),
    (`paragraph10sentence4_1993, `politicalConsultationSystem, "cn.preamble.politicalConsultationSystem", "政治协商制度"),
    (`paragraph11sentence2_1982, `ethnicRelations, "cn.preamble.socialistEthnicRelations", "社会主义民族关系"),
    (`paragraph11sentence2_2018, `ethnicRelations, "cn.preamble.socialistEthnicRelations", "社会主义民族关系"),
    (`paragraph11sentence3_1982, `maintainEthnicUnity, "cn.preamble.maintainEthnicUnity", "维护"),
    (`paragraph11sentence3_1982, `ethnicUnity, "cn.preamble.ethnicUnity", "民族团结"),
    (`paragraph11sentence3_1982, `opposeMajorEthnicChauvinism, "cn.preamble.opposeMajorEthnicChauvinism", "反对"),
    (`paragraph11sentence3_1982, `majorEthnicChauvinism, "cn.preamble.majorEthnicChauvinism", "大民族主义"),
    (`paragraph11sentence3_1982, `hanChauvinism, "cn.preamble.hanChauvinism", "大汉族主义"),
    (`paragraph11sentence3_1982, `opposeLocalEthnicChauvinism, "cn.preamble.opposeLocalEthnicChauvinism", "反对"),
    (`paragraph11sentence3_1982, `localEthnicChauvinism, "cn.preamble.localEthnicChauvinism", "地方民族主义"),
    (`paragraph11sentence4_1982, `promoteEthnicCommonProsperity, "cn.preamble.promoteEthnicCommonProsperity", "促进"),
    (`paragraph11sentence4_1982, `commonProsperity, "cn.preamble.ethnicCommonProsperity", "全国各民族的共同繁荣"),
    (`paragraph12sentence3_1982, `maintainIndependentForeignPolicy, "cn.preamble.maintainIndependentForeignPolicy", "坚持"),
    (`paragraph12sentence3_1982, `independentForeignPolicy, "cn.preamble.independentForeignPolicy", "独立自主的对外政策"),
    (`paragraph12sentence3_1982, `maintainFivePrinciples, "cn.preamble.maintainFivePrinciples", "坚持"),
    (`paragraph12sentence3_1982, `peacefulCoexistence, "cn.preamble.fivePrinciplesPeacefulCoexistence", "互相尊重主权和领土完整、互不侵犯、互不干涉内政、平等互利、和平共处的五项原则"),
    (`paragraph12sentence3_1982, `developForeignRelationsExchange, "cn.preamble.developForeignRelationsExchange", "发展"),
    (`paragraph12sentence3_1982, `opposeImperialismHegemonyColonialism, "cn.preamble.opposeImperialismHegemonyColonialism", "反对"),
    (`paragraph12sentence3_1982, `strengthenInternationalSolidarity, "cn.preamble.strengthenInternationalSolidarity", "加强"),
    (`paragraph12sentence3_1982, `internationalSolidarity, "cn.preamble.internationalSolidarity", "同世界各国人民的团结"),
    (`paragraph12sentence3_1982, `supportSelfDeterminationStruggle, "cn.preamble.supportSelfDeterminationStruggle", "支持"),
    (`paragraph12sentence3_2018, `maintainIndependentForeignPolicy, "cn.preamble.maintainIndependentForeignPolicy", "坚持"),
    (`paragraph12sentence3_2018, `independentForeignPolicy, "cn.preamble.independentForeignPolicy", "独立自主的对外政策"),
    (`paragraph12sentence3_2018, `maintainFivePrinciples, "cn.preamble.maintainFivePrinciples", "坚持"),
    (`paragraph12sentence3_2018, `peacefulCoexistence, "cn.preamble.fivePrinciplesPeacefulCoexistence", "互相尊重主权和领土完整、互不侵犯、互不干涉内政、平等互利、和平共处的五项原则"),
    (`paragraph12sentence3_2018, `maintainPeacefulDevelopmentRoad, "cn.preamble.maintainPeacefulDevelopmentRoad", "坚持"),
    (`paragraph12sentence3_2018, `peacefulDevelopmentRoad, "cn.preamble.peacefulDevelopmentRoad", "和平发展道路"),
    (`paragraph12sentence3_2018, `maintainMutualBenefitOpening, "cn.preamble.maintainMutualBenefitOpening", "坚持"),
    (`paragraph12sentence3_2018, `mutualBenefitOpening, "cn.preamble.mutualBenefitOpening", "互利共赢开放战略"),
    (`paragraph12sentence3_2018, `developForeignRelationsExchange, "cn.preamble.developForeignRelationsExchange", "发展"),
    (`paragraph12sentence3_2018, `promoteSharedFutureCommunity, "cn.preamble.promoteSharedFutureCommunity", "推动"),
    (`paragraph12sentence3_2018, `humanCommunity, "cn.preamble.buildingSharedFutureCommunity", "构建人类命运共同体"),
    (`paragraph12sentence3_2018, `opposeImperialismHegemonyColonialism, "cn.preamble.opposeImperialismHegemonyColonialism", "反对"),
    (`paragraph12sentence3_2018, `strengthenInternationalSolidarity, "cn.preamble.strengthenInternationalSolidarity", "加强"),
    (`paragraph12sentence3_2018, `internationalSolidarity, "cn.preamble.internationalSolidarity", "同世界各国人民的团结"),
    (`paragraph12sentence3_2018, `supportSelfDeterminationStruggle, "cn.preamble.supportSelfDeterminationStruggle", "支持"),
    (`paragraph4sentence1_1982, `sunYatSen, "cn.preamble.sunYatSen", "孙中山先生"),
    (`paragraph4sentence1_1982, `leadRevolution, "cn.preamble.leadXinhaiRevolution", "领导"),
    (`paragraph4sentence1_1982, `xinhaiRevolution, "cn.preamble.xinhaiRevolution", "辛亥革命"),
    (`paragraph4sentence1_1982, `abolishEmperorSystem, "cn.preamble.abolishFeudalImperialSystem", "废除"),
    (`paragraph4sentence1_1982, `imperialSystem, "cn.preamble.feudalImperialSystem", "封建帝制"),
    (`paragraph4sentence1_1982, `establishRepublic, "cn.preamble.establishRepublicOfChina", "创立"),
    (`paragraph4sentence1_1982, `republic, "cn.preamble.republicOfChina", "中华民国"),
    (`paragraph5sentence1_1982, `maoZedong, "cn.preamble.maoZedong", "毛泽东主席"),
    (`paragraph5sentence1_1982, `leadershipRole, "cn.preamble.leadershipRole", "为"),
    (`paragraph5sentence1_1982, `leader, "cn.preamble.leaderRole", "领袖"),
    (`paragraph5sentence1_1982, `leadPeoples, "cn.preamble.leadChineseEthnicPeoples", "领导"),
    (`paragraph5sentence1_1982, `overthrowRule, "cn.preamble.overthrowImperialistFeudalBureaucraticRule", "推翻"),
    (`paragraph5sentence1_1982, `overthrownRule, "cn.preamble.imperialistFeudalBureaucraticRule", "帝国主义、封建主义和官僚资本主义的统治"),
    (`paragraph5sentence1_1982, `obtainVictory, "cn.preamble.obtainNewDemocraticVictory", "取得"),
    (`paragraph5sentence1_1982, `victory, "cn.preamble.newDemocraticVictory", "新民主主义革命的伟大胜利"),
    (`paragraph5sentence1_1982, `establishPRC, "cn.preamble.establishPRC", "建立"),
    (`paragraph6sentence1_1982, `realizeTransition, "cn.preamble.realizeNewDemocraticSocialistTransition", "实现"),
    (`paragraph6sentence1_1982, `transition, "cn.preamble.newDemocraticSocialistTransition", "由新民主主义到社会主义的过渡"),
    (`paragraph6sentence2_1982, `socialistTransformation, "cn.preamble.socialistTransformationPrivateProductionMeans", "生产资料私有制的社会主义改造"),
    (`paragraph6sentence2_1982, `completeTransformation, "cn.preamble.completeSocialistTransformation", "完成"),
    (`paragraph6sentence2_1982, `exploitationSystem, "cn.preamble.personExploitingPersonSystem", "人剥削人的制度"),
    (`paragraph6sentence2_1982, `abolishExploitation, "cn.preamble.abolishPersonExploitationSystem", "消灭"),
    (`paragraph6sentence2_1982, `socialistSystem, "cn.constitution.socialistSystem", "社会主义制度"),
    (`paragraph6sentence2_1982, `establishSystem, "cn.preamble.establishSocialistSystem", "确立"),
    (`paragraph6sentence3_1982, `proletarianDictatorship, "cn.preamble.proletarianDictatorship", "无产阶级专政"),
    (`plaHistory, `defeatAggression, "cn.preamble.defeatImperialistHegemonistAggression", "战胜"),
    (`plaHistory, `maintainIndependenceSecurity, "cn.preamble.maintainNationalIndependenceSecurity", "维护"),
    (`plaHistory, `independenceSecurity, "cn.preamble.nationalIndependenceSecurity", "国家的独立和安全"),
    (`plaHistory, `strengthenDefense, "cn.preamble.strengthenDefense", "增强"),
    (`plaHistory, `defense, "cn.preamble.nationalDefense", "国防"),
    (`paragraph6sentence5_1982, `industrialSystem, "cn.preamble.independentSocialistIndustrialSystem", "独立的、比较完整的社会主义工业体系"),
    (`paragraph6sentence5_1982, `formIndustrialSystem, "cn.preamble.formIndustrialSystem", "形成"),
    (`paragraph6sentence5_1982, `agriculture, "cn.preamble.agriculturalProduction", "农业生产"),
    (`paragraph6sentence5_1982, `improveAgriculture, "cn.preamble.improveAgriculturalProduction", "提高"),
    (`paragraph6sentence6_1982, `ideologicalEducation, "cn.preamble.socialistIdeologicalEducation", "社会主义思想教育"),
    (`paragraph6sentence6_1982, `achieveEducationEffect, "cn.preamble.achieveSocialistIdeologicalEducationEffect", "取得"),
    (`paragraph7sentence3_1982, `partyLeadership, "cn.preamble.partyLeadership", "领导"),
    (`paragraph7sentence4_1993, `partyLeadership, "cn.preamble.partyLeadership", "领导"),
    (`paragraph7sentence4_1999, `partyLeadership, "cn.preamble.partyLeadership", "领导"),
    (`paragraph7sentence4_2004, `partyLeadership, "cn.preamble.partyLeadership", "领导"),
    (`paragraph7sentence4_2018, `partyLeadership, "cn.preamble.partyLeadership", "领导"),
    (`paragraph7sentence3_1982, `selfReliance, "cn.preamble.selfReliance", "自力更生"),
    (`paragraph7sentence3_1982, `hardWork, "cn.preamble.hardWork", "艰苦奋斗"),
    (`paragraph7sentence4_1993, `selfReliance, "cn.preamble.selfReliance", "自力更生"),
    (`paragraph7sentence4_1993, `hardWork, "cn.preamble.hardWork", "艰苦奋斗"),
    (`paragraph7sentence4_1999, `selfReliance, "cn.preamble.selfReliance", "自力更生"),
    (`paragraph7sentence4_1999, `hardWork, "cn.preamble.hardWork", "艰苦奋斗"),
    (`paragraph7sentence4_2004, `selfReliance, "cn.preamble.selfReliance", "自力更生"),
    (`paragraph7sentence4_2004, `hardWork, "cn.preamble.hardWork", "艰苦奋斗"),
    (`paragraph7sentence4_2018, `selfReliance, "cn.preamble.selfReliance", "自力更生"),
    (`paragraph7sentence4_2018, `hardWork, "cn.preamble.hardWork", "艰苦奋斗"),
    (`paragraph10sentence2_1982, `formFront, "cn.preamble.formPatrioticUnitedFront", "结成"),
    (`paragraph10sentence2_2004, `formFront, "cn.preamble.formPatrioticUnitedFront", "结成"),
    (`paragraph10sentence2_2018, `formFront, "cn.preamble.formPatrioticUnitedFront", "结成"),
    (`paragraph10sentence2_1982, `participateFront, "cn.preamble.participatePatrioticUnitedFront", "参加"),
    (`paragraph10sentence2_2004, `participateFront, "cn.preamble.participatePatrioticUnitedFront", "参加"),
    (`paragraph10sentence2_2018, `participateFront, "cn.preamble.participatePatrioticUnitedFront", "参加"),
    (`paragraph10sentence2_1982, `consolidateFront, "cn.preamble.consolidatePatrioticUnitedFront", "巩固"),
    (`paragraph10sentence2_2004, `consolidateFront, "cn.preamble.consolidatePatrioticUnitedFront", "巩固"),
    (`paragraph10sentence2_2018, `consolidateFront, "cn.preamble.consolidatePatrioticUnitedFront", "巩固"),
    (`paragraph10sentence2_1982, `developFront, "cn.preamble.developPatrioticUnitedFront", "发展"),
    (`paragraph10sentence2_2004, `developFront, "cn.preamble.developPatrioticUnitedFront", "发展"),
    (`paragraph10sentence2_2018, `developFront, "cn.preamble.developPatrioticUnitedFront", "发展"),
    (`paragraph11sentence2_2018, `establishEthnicRelations, "cn.preamble.establishSocialistEthnicRelations", "确立"),
    (`paragraph11sentence2_2018, `strengthenEthnicRelations, "cn.preamble.strengthenSocialistEthnicRelations", "加强"),
    (`paragraph10sentence2_1982, `referredFront, "cn.preamble.patrioticUnitedFront", "这个统一战线"),
    (`paragraph10sentence2_2004, `referredFront, "cn.preamble.patrioticUnitedFront", "这个统一战线"),
    (`paragraph10sentence2_2018, `referredFront, "cn.preamble.patrioticUnitedFront", "这个统一战线")]
  let mut count := 0
  for (name, field, identity, spelling) in rows do
    if let .ok selected := db.atEdition (bodyKey name) e then
      let hit ← (query selected (name ++ field)).toOption
      guard (hit.cursor.objectId.toOption == some ⟨identity⟩ && hit.cursor.spelling == spelling &&
        hit.cursor.modality.isNone && selected.record.site.source.provision.article == ArticleId.body)
      count := count + 1
  return count
#guard supportedEditions.map conceptMarkersAt == [some 83, some 83, some 88, some 90, some 92, some 104]

-- Independent source-bound identities and exact written historical-year data.
-- In particular present-state deixis is not the ancient or nineteenth-century China.
private def furtherMarkersAt (e : Edition) : Option Nat := do
  let db ← registry.toOption
  let rows : List (Lean.Name × Lean.Name × String × Option ObjectId × Option CnLaw.Syntax.SourceAtomicMeaning) := [(`paragraph1sentence2_1982, `ethnicPeoples, "中国各族人民", some ⟨"cn.preamble.chineseEthnicPeoples"⟩, none),
    (`paragraph1sentence2_1982, `createCulture, "创造", some ⟨"cn.preamble.createChineseCulture"⟩, none),
    (`paragraph1sentence2_1982, `culture, "光辉灿烂的文化", some ⟨"cn.preamble.chineseCulture"⟩, none),
    (`paragraph1sentence2_1982, `possessTradition, "具有", some ⟨"cn.preamble.possessRevolutionaryTradition"⟩, none),
    (`paragraph1sentence2_1982, `tradition, "光荣的革命传统", some ⟨"cn.preamble.revolutionaryTradition"⟩, none),
    (`paragraph2sentence1_1982, `yearUnit, "年", none, some (.quantityUnit .calendarYear)),
    (`paragraph2sentence1_2004, `yearUnit, "年", none, some (.quantityUnit .calendarYear)),
    (`paragraph2sentence1_2018, `yearUnit, "年", none, some (.quantityUnit .calendarYear)),
    (`paragraph2sentence2_1982, `chinesePeople, "中国人民", some ⟨"cn.preamble.chinesePeople"⟩, none),
    (`paragraph2sentence2_1982, `struggleGoals, "为国家独立、民族解放和民主自由", some ⟨"cn.preamble.independenceLiberationFreedomGoals"⟩, none),
    (`paragraph2sentence2_1982, `conductStruggle, "进行", some ⟨"cn.preamble.conductHistoricLiberationStruggle"⟩, none),
    (`paragraph2sentence2_1982, `historicStruggle, "前仆后继的英勇奋斗", some ⟨"cn.preamble.historicLiberationStruggle"⟩, none),
    (`paragraph3sentence1_1982, `undergoChange, "发生", some ⟨"cn.preamble.undergoTwentiethCenturyChange"⟩, none),
    (`paragraph3sentence1_1982, `historicalChange, "历史变革", some ⟨"cn.preamble.twentiethCenturyHistoricalChange"⟩, none),
    (`paragraph4sentence1_1982, `yearNumber, "一九一一年", none, some (.quantityMagnitude 1911)),
    (`paragraph4sentence2_1982, `chinesePeople, "中国人民", some ⟨"cn.preamble.chinesePeople"⟩, none),
    (`paragraph4sentence2_1982, `opposeOldRule, "反对", some ⟨"cn.preamble.opposeImperialismFeudalism"⟩, none),
    (`paragraph4sentence2_1982, `imperialism, "帝国主义", some ⟨"cn.preamble.imperialism"⟩, none),
    (`paragraph4sentence2_1982, `feudalism, "封建主义", some ⟨"cn.preamble.feudalism"⟩, none),
    (`paragraph4sentence2_1982, `historicTask, "历史任务", some ⟨"cn.preamble.antiImperialistFeudalHistoricTask"⟩, none),
    (`paragraph4sentence2_1982, `completeTask, "完成", some ⟨"cn.preamble.completeHistoricTask"⟩, none),
    (`paragraph5sentence1_1982, `yearNumber, "一九四九年", none, some (.quantityMagnitude 1949)),
    (`paragraph5sentence1_1982, `ethnicPeoples, "中国各族人民", some ⟨"cn.preamble.chineseEthnicPeoples"⟩, none),
    (`paragraph5sentence1_1982, `state, "中华人民共和国", some ⟨"cn-prc"⟩, none),
    (`paragraph5sentence2_1982, `chinesePeople, "中国人民", some ⟨"cn.preamble.chinesePeople"⟩, none),
    (`paragraph5sentence2_1982, `acquirePower, "掌握", some ⟨"cn.preamble.acquireStatePower"⟩, none),
    (`paragraph5sentence2_1982, `statePower, "国家的权力", some ⟨"cn.preamble.statePower"⟩, none),
    (`paragraph5sentence2_1982, `becomeMaster, "成为", some ⟨"cn.preamble.becomeMasterOfState"⟩, none),
    (`paragraph5sentence2_1982, `stateMaster, "国家的主人", some ⟨"cn.preamble.masterOfState"⟩, none),
    (`paragraph6sentence3_1982, `workers, "工人阶级", some ⟨"cn.constitution.workerClass"⟩, none),
    (`paragraph6sentence3_1982, `workerLeadership, "领导", some ⟨"cn.constitution.art1.workerLeadership"⟩, none),
    (`paragraph6sentence3_1982, `alliance, "工农联盟", some ⟨"cn.constitution.workerPeasantAlliance"⟩, none),
    (`paragraph6sentence3_1982, `foundation, "基础", some ⟨"cn.constitution.art1.foundation"⟩, none),
    (`paragraph6sentence3_1982, `obtainDevelopment, "得到", some ⟨"cn.preamble.obtainRegimeConsolidationDevelopment"⟩, none),
    (`paragraph6sentence3_1982, `consolidation, "巩固", some ⟨"cn.preamble.regimeConsolidation"⟩, none),
    (`paragraph6sentence3_1982, `development, "发展", some ⟨"cn.preamble.regimeDevelopment"⟩, none),
    (`plaHistory, `chinesePeople, "中国人民", some ⟨"cn.preamble.chinesePeople"⟩, none),
    (`plaHistory, `aggression, "帝国主义、霸权主义的侵略", some ⟨"cn.preamble.imperialistHegemonistAggression"⟩, none),
    (`plaHistory, `disruption, "破坏", some ⟨"cn.preamble.imperialistHegemonistDisruption"⟩, none),
    (`plaHistory, `armedProvocation, "武装挑衅", some ⟨"cn.preamble.armedProvocation"⟩, none),
    (`paragraph6sentence5_1982, `economicConstruction, "经济建设", some ⟨"cn.preamble.economicConstruction"⟩, none),
    (`paragraph6sentence5_1982, `achieveResult, "取得", some ⟨"cn.preamble.achieveEconomicConstructionResults"⟩, none),
    (`paragraph6sentence5_1982, `results, "重大的成就", some ⟨"cn.preamble.economicConstructionResults"⟩, none),
    (`paragraph6sentence6_1982, `educationScienceCulture, "教育、科学、文化等事业", some ⟨"cn.preamble.educationScienceCultureUndertakings"⟩, none),
    (`paragraph6sentence6_1982, `experienceDevelopment, "有", some ⟨"cn.preamble.experienceEducationScienceCultureDevelopment"⟩, none),
    (`paragraph6sentence6_1982, `development, "很大的发展", some ⟨"cn.preamble.educationScienceCultureDevelopment"⟩, none),
    (`paragraph6sentence6_1982, `outcome, "明显的成效", some ⟨"cn.preamble.socialistIdeologicalEducationOutcome"⟩, none),
    (`paragraph6sentence7_1982, `peopleLivingConditions, "广大人民的生活", some ⟨"cn.preamble.peoplesLivingConditions"⟩, none),
    (`paragraph6sentence7_1982, `experienceImprovement, "有", some ⟨"cn.preamble.experienceLivingConditionsImprovement"⟩, none),
    (`paragraph6sentence7_1982, `improvement, "较大的改善", some ⟨"cn.preamble.livingConditionsImprovement"⟩, none),
    (`paragraph7sentence1_1982, `victory, "中国新民主主义革命的胜利", some ⟨"cn.preamble.newDemocraticVictory"⟩, none),
    (`paragraph7sentence1_1982, `socialistAchievements, "社会主义事业的成就", some ⟨"cn.preamble.socialistUndertakingsAchievements"⟩, none),
    (`paragraph7sentence1_1982, `leadPeoples, "领导", some ⟨"cn.preamble.leadChineseEthnicPeoples"⟩, none),
    (`paragraph7sentence1_1982, `ethnicPeoples, "中国各族人民", some ⟨"cn.preamble.chineseEthnicPeoples"⟩, none),
    (`paragraph7sentence1_1982, `persistTruth, "坚持", some ⟨"cn.preamble.persistTruth"⟩, none),
    (`paragraph7sentence1_1982, `truth, "真理", some ⟨"cn.preamble.truthInHistoricalNarrative"⟩, none),
    (`paragraph7sentence1_1982, `correctErrors, "修正", some ⟨"cn.preamble.correctErrors"⟩, none),
    (`paragraph7sentence1_1982, `errors, "错误", some ⟨"cn.preamble.errorsInHistoricalNarrative"⟩, none),
    (`paragraph7sentence1_1982, `overcomeDifficulties, "战胜", some ⟨"cn.preamble.overcomeDifficulties"⟩, none),
    (`paragraph7sentence1_1982, `difficulties, "许多艰难险阻", some ⟨"cn.preamble.historicDifficulties"⟩, none),
    (`paragraph7sentence1_1982, `achieve, "取得", some ⟨"cn.preamble.achieveHistoricVictoryAndResults"⟩, none),
    (`paragraph7sentence1_1999, `victory, "中国新民主主义革命的胜利", some ⟨"cn.preamble.newDemocraticVictory"⟩, none),
    (`paragraph7sentence1_1999, `socialistAchievements, "社会主义事业的成就", some ⟨"cn.preamble.socialistUndertakingsAchievements"⟩, none),
    (`paragraph7sentence1_1999, `leadPeoples, "领导", some ⟨"cn.preamble.leadChineseEthnicPeoples"⟩, none),
    (`paragraph7sentence1_1999, `ethnicPeoples, "中国各族人民", some ⟨"cn.preamble.chineseEthnicPeoples"⟩, none),
    (`paragraph7sentence1_1999, `persistTruth, "坚持", some ⟨"cn.preamble.persistTruth"⟩, none),
    (`paragraph7sentence1_1999, `truth, "真理", some ⟨"cn.preamble.truthInHistoricalNarrative"⟩, none),
    (`paragraph7sentence1_1999, `correctErrors, "修正", some ⟨"cn.preamble.correctErrors"⟩, none),
    (`paragraph7sentence1_1999, `errors, "错误", some ⟨"cn.preamble.errorsInHistoricalNarrative"⟩, none),
    (`paragraph7sentence1_1999, `overcomeDifficulties, "战胜", some ⟨"cn.preamble.overcomeDifficulties"⟩, none),
    (`paragraph7sentence1_1999, `difficulties, "许多艰难险阻", some ⟨"cn.preamble.historicDifficulties"⟩, none),
    (`paragraph7sentence1_1999, `achieve, "取得", some ⟨"cn.preamble.achieveHistoricVictoryAndResults"⟩, none),
    (`paragraph7sentence2_1982, `state, "国家", some ⟨"cn-prc"⟩, none),
    (`paragraph7sentence2_1982, `fundamentalTask, "任务", some ⟨"cn.preamble.nationalFundamentalTask"⟩, none),
    (`paragraph7sentence2_1982, `concentrateEffort, "集中", some ⟨"cn.preamble.concentrateModernizationEfforts"⟩, none),
    (`paragraph7sentence2_1982, `effort, "力量", some ⟨"cn.preamble.modernizationEffort"⟩, none),
    (`paragraph7sentence2_1993, `state, "我国", some ⟨"cn-prc"⟩, none),
    (`paragraph7sentence2_1993, `beInInitialStage, "处于", some ⟨"cn.preamble.beInInitialStage"⟩, none),
    (`paragraph7sentence2_1999, `state, "我国", some ⟨"cn-prc"⟩, none),
    (`paragraph7sentence2_1999, `beInInitialStage, "处于", some ⟨"cn.preamble.beInInitialStage"⟩, none),
    (`paragraph7sentence3_1982, `ethnicPeoples, "中国各族人民", some ⟨"cn.preamble.chineseEthnicPeoples"⟩, none),
    (`paragraph7sentence3_1982, `state, "我国", some ⟨"cn-prc"⟩, none),
    (`paragraph7sentence3_1982, `constructGoal, "建设", some ⟨"cn.preamble.constructSocialistDevelopmentGoal"⟩, none),
    (`paragraph7sentence3_1982, `becomeGoal, "成为", some ⟨"cn.preamble.becomeSocialistDevelopmentGoal"⟩, none),
    (`paragraph7sentence3_1993, `state, "国家", some ⟨"cn-prc"⟩, none),
    (`paragraph7sentence3_1993, `fundamentalTask, "任务", some ⟨"cn.preamble.nationalFundamentalTask"⟩, none),
    (`paragraph7sentence3_1993, `concentrateEffort, "集中", some ⟨"cn.preamble.concentrateModernizationEfforts"⟩, none),
    (`paragraph7sentence3_1993, `effort, "力量", some ⟨"cn.preamble.modernizationEffort"⟩, none),
    (`paragraph7sentence3_1999, `state, "国家", some ⟨"cn-prc"⟩, none),
    (`paragraph7sentence3_1999, `fundamentalTask, "任务", some ⟨"cn.preamble.nationalFundamentalTask"⟩, none),
    (`paragraph7sentence3_1999, `concentrateEffort, "集中", some ⟨"cn.preamble.concentrateModernizationEfforts"⟩, none),
    (`paragraph7sentence3_1999, `effort, "力量", some ⟨"cn.preamble.modernizationEffort"⟩, none),
    (`paragraph7sentence3_2004, `state, "国家", some ⟨"cn-prc"⟩, none),
    (`paragraph7sentence3_2004, `fundamentalTask, "任务", some ⟨"cn.preamble.nationalFundamentalTask"⟩, none),
    (`paragraph7sentence3_2004, `concentrateEffort, "集中", some ⟨"cn.preamble.concentrateModernizationEfforts"⟩, none),
    (`paragraph7sentence3_2004, `effort, "力量", some ⟨"cn.preamble.modernizationEffort"⟩, none),
    (`paragraph7sentence4_1993, `ethnicPeoples, "中国各族人民", some ⟨"cn.preamble.chineseEthnicPeoples"⟩, none),
    (`paragraph7sentence4_1993, `state, "我国", some ⟨"cn-prc"⟩, none),
    (`paragraph7sentence4_1993, `constructGoal, "建设", some ⟨"cn.preamble.constructSocialistDevelopmentGoal"⟩, none),
    (`paragraph7sentence4_1993, `becomeGoal, "成为", some ⟨"cn.preamble.becomeSocialistDevelopmentGoal"⟩, none),
    (`paragraph7sentence4_1999, `ethnicPeoples, "中国各族人民", some ⟨"cn.preamble.chineseEthnicPeoples"⟩, none),
    (`paragraph7sentence4_1999, `state, "我国", some ⟨"cn-prc"⟩, none),
    (`paragraph7sentence4_1999, `constructGoal, "建设", some ⟨"cn.preamble.constructSocialistDevelopmentGoal"⟩, none),
    (`paragraph7sentence4_1999, `becomeGoal, "成为", some ⟨"cn.preamble.becomeSocialistDevelopmentGoal"⟩, none),
    (`paragraph7sentence4_2004, `ethnicPeoples, "中国各族人民", some ⟨"cn.preamble.chineseEthnicPeoples"⟩, none),
    (`paragraph7sentence4_2004, `state, "我国", some ⟨"cn-prc"⟩, none),
    (`paragraph7sentence4_2004, `constructGoal, "建设", some ⟨"cn.preamble.constructSocialistDevelopmentGoal"⟩, none),
    (`paragraph7sentence4_2004, `becomeGoal, "成为", some ⟨"cn.preamble.becomeSocialistDevelopmentGoal"⟩, none),
    (`paragraph7sentence4_2018, `ethnicPeoples, "中国各族人民", some ⟨"cn.preamble.chineseEthnicPeoples"⟩, none),
    (`paragraph7sentence4_2018, `state, "我国", some ⟨"cn-prc"⟩, none),
    (`paragraph7sentence4_2018, `constructGoal, "建设", some ⟨"cn.preamble.constructSocialistDevelopmentGoal"⟩, none),
    (`paragraph7sentence4_2018, `becomeGoal, "成为", some ⟨"cn.preamble.becomeSocialistDevelopmentGoal"⟩, none),
    (`paragraph8sentence1_1982, `state, "我国", some ⟨"cn-prc"⟩, none),
    (`paragraph8sentence1_1982, `exploitingClass, "剥削阶级", some ⟨"cn.preamble.exploitingClass"⟩, none),
    (`paragraph8sentence1_1982, `eliminateClass, "消灭", some ⟨"cn.preamble.eliminateExploitingClassAsClass"⟩, none),
    (`paragraph8sentence1_1982, `classStruggle, "阶级斗争", some ⟨"cn.preamble.classStruggle"⟩, none),
    (`paragraph8sentence1_1982, `persistClassStruggle, "存在", some ⟨"cn.preamble.persistClassStruggle"⟩, none),
    (`literalStruggleDuty, `chinesePeople, "中国人民", some ⟨"cn.preamble.chinesePeople"⟩, none),
    (`literalStruggleDuty, `hostility, "敌视", some ⟨"cn.preamble.hostilityTowardSocialistSystem"⟩, none),
    (`literalStruggleDuty, `disrupt, "破坏", some ⟨"cn.preamble.disruptSocialistSystem"⟩, none),
    (`literalStruggleDuty, `socialistSystem, "我国社会主义制度", some ⟨"cn.constitution.socialistSystem"⟩, none),
    (`literalStruggleDuty, `hostileForces, "国内外的敌对势力", some ⟨"cn.preamble.hostileForces"⟩, none),
    (`literalStruggleDuty, `hostileElements, "敌对分子", some ⟨"cn.preamble.hostileElements"⟩, none),
    (`literalStruggleDuty, `conductStruggle, "进行", some ⟨"cn.preamble.conductStruggleAgainstHostileForces"⟩, none),
    (`literalStruggleDuty, `struggle, "斗争", some ⟨"cn.preamble.struggleAgainstHostileForces"⟩, none),
    (`paragraph9sentence1_1982, `taiwan, "台湾", some ⟨"cn.preamble.taiwanTerritorialReferent"⟩, none),
    (`paragraph9sentence1_1982, `territory, "领土", some ⟨"cn.preamble.prcTerritory"⟩, none),
    (`paragraph9sentence1_1982, `part, "部分", some ⟨"cn.preamble.territorialPart"⟩, none),
    (`unityDuty, `completeReunification, "完成", some ⟨"cn.preamble.completeNationalReunification"⟩, none),
    (`unityDuty, `reunification, "统一祖国的大业", some ⟨"cn.preamble.nationalReunification"⟩, none),
    (`unityDuty, `includeCompatriots, "包括", some ⟨"cn.preamble.includeTaiwanCompatriots"⟩, none),
    (`unityDuty, `taiwanCompatriots, "台湾同胞", some ⟨"cn.preamble.taiwanCompatriots"⟩, none),
    (`unityDuty, `allChinesePeople, "全中国人民", some ⟨"cn.preamble.allChinesePeople"⟩, none),
    (`constructionDuty, `construction, "建设事业", some ⟨"cn.preamble.socialistConstruction"⟩, none),
    (`constructionDuty, `relyOn, "依靠", some ⟨"cn.preamble.relyOnWorkersPeasantsIntellectuals"⟩, none),
    (`constructionDuty, `workers, "工人", some ⟨"cn.preamble.workerPersons"⟩, none),
    (`constructionDuty, `peasants, "农民", some ⟨"cn.preamble.peasantPersons"⟩, none),
    (`constructionDuty, `intellectuals, "知识分子", some ⟨"cn.preamble.intellectualPersons"⟩, none),
    (`constructionDuty, `uniteEligibleForces, "团结", some ⟨"cn.preamble.uniteEligibleForces"⟩, none),
    (`constructionDuty, `unite, "团结", some ⟨"cn.preamble.uniteEligibleForcesCapability"⟩, none),
    (`constructionDuty, `eligibleForces, "力量", some ⟨"cn.preamble.unitableForces"⟩, none),
    (`paragraph10sentence2_1982, `leadFront, "领导", some ⟨"cn.preamble.leadPatrioticUnitedFront"⟩, none),
    (`paragraph10sentence2_1982, `includeParticipants, "包括", some ⟨"cn.preamble.includePatrioticUnitedFrontParticipants"⟩, none),
    (`paragraph10sentence2_1982, `memberScope, "全体社会主义劳动者、拥护社会主义的爱国者和拥护祖国统一的爱国者", some ⟨"cn.preamble.frontMembershipScope1982"⟩, none),
    (`paragraph10sentence2_2004, `leadFront, "领导", some ⟨"cn.preamble.leadPatrioticUnitedFront"⟩, none),
    (`paragraph10sentence2_2004, `includeParticipants, "包括", some ⟨"cn.preamble.includePatrioticUnitedFrontParticipants"⟩, none),
    (`paragraph10sentence2_2004, `memberScope, "全体社会主义劳动者、社会主义事业的建设者、拥护社会主义的爱国者和拥护祖国统一的爱国者", some ⟨"cn.preamble.frontMembershipScope2004"⟩, none),
    (`paragraph10sentence2_2018, `leadFront, "领导", some ⟨"cn.preamble.leadPatrioticUnitedFront"⟩, none),
    (`paragraph10sentence2_2018, `includeParticipants, "包括", some ⟨"cn.preamble.includePatrioticUnitedFrontParticipants"⟩, none),
    (`paragraph10sentence2_2018, `memberScope, "全体社会主义劳动者、社会主义事业的建设者、拥护社会主义的爱国者、拥护祖国统一和致力于中华民族伟大复兴的爱国者", some ⟨"cn.preamble.frontMembershipScope2018"⟩, none),
    (`cppccRole, `possessRepresentation, "有", some ⟨"cn.preamble.possessBroadRepresentation"⟩, none),
    (`cppccRole, `frontOrganization, "统一战线组织", some ⟨"cn.preamble.unitedFrontOrganization"⟩, none),
    (`cppccRole, `performHistoricalRole, "发挥", some ⟨"cn.preamble.performCppccHistoricalRole"⟩, none),
    (`cppccRole, `historicRole, "重要的历史作用", some ⟨"cn.preamble.cppccHistoricRole"⟩, none),
    (`cppccRole, `performFutureRole, "发挥", some ⟨"cn.preamble.performCppccFutureRole"⟩, none),
    (`cppccRole, `futureRole, "它的重要作用", some ⟨"cn.preamble.cppccFutureRole"⟩, none),
    (`paragraph10sentence4_1993, `leadCooperation, "领导", some ⟨"cn.preamble.leadMultipartyCooperationConsultation"⟩, none),
    (`paragraph10sentence4_1993, `continueExistence, "存在", some ⟨"cn.preamble.continueMultipartyCooperationExistence"⟩, none),
    (`paragraph10sentence4_1993, `continueDevelopment, "发展", some ⟨"cn.preamble.continueMultipartyCooperationDevelopment"⟩, none),
    (`paragraph11sentence1_1982, `allEthnicPeoples, "全国各族人民", some ⟨"cn.preamble.allEthnicPeoples"⟩, none),
    (`paragraph11sentence1_1982, `createPRC, "缔造", some ⟨"cn.preamble.createPRC"⟩, none),
    (`paragraph11sentence2_1982, `establishEthnicRelations, "确立", some ⟨"cn.preamble.establishSocialistEthnicRelations"⟩, none),
    (`paragraph11sentence2_1982, `strengthenEthnicRelations, "加强", some ⟨"cn.preamble.strengthenSocialistEthnicRelations"⟩, none),
    (`paragraph11sentence3_1982, `unityStruggle, "斗争", some ⟨"cn.preamble.ethnicUnityStruggle"⟩, none),
    (`paragraph11sentence4_1982, `state, "国家", some ⟨"cn-prc"⟩, none),
    (`paragraph11sentence4_1982, `makeEfforts, "尽", some ⟨"cn.preamble.makeEffortsForEthnicProsperity"⟩, none),
    (`paragraph11sentence4_1982, `efforts, "一切努力", some ⟨"cn.preamble.effortsForEthnicProsperity"⟩, none),
    (`paragraph12sentence1_1982, `nationalAchievements, "中国革命和建设的成就", some ⟨"cn.preamble.revolutionConstructionAchievements"⟩, none),
    (`paragraph12sentence1_1982, `worldPeople, "世界人民", some ⟨"cn.preamble.worldPeople"⟩, none),
    (`paragraph12sentence1_1982, `worldSupport, "支持", some ⟨"cn.preamble.supportFromWorldPeople"⟩, none),
    (`paragraph12sentence1_1982, `inseparable, "分不开", some ⟨"cn.preamble.inseparableFromWorldSupport"⟩, none),
    (`paragraph12sentence1_2018, `nationalAchievements, "中国革命、建设、改革的成就", some ⟨"cn.preamble.revolutionConstructionReformAchievements"⟩, none),
    (`paragraph12sentence1_2018, `worldPeople, "世界人民", some ⟨"cn.preamble.worldPeople"⟩, none),
    (`paragraph12sentence1_2018, `worldSupport, "支持", some ⟨"cn.preamble.supportFromWorldPeople"⟩, none),
    (`paragraph12sentence1_2018, `inseparable, "分不开", some ⟨"cn.preamble.inseparableFromWorldSupport"⟩, none),
    (`paragraph12sentence2_1982, `chinaFuture, "前途", some ⟨"cn.preamble.chinaFuture"⟩, none),
    (`paragraph12sentence2_1982, `worldFuture, "前途", some ⟨"cn.preamble.worldFuture"⟩, none),
    (`paragraph12sentence2_1982, `connectFutures, "联系", some ⟨"cn.preamble.connectChinaWorldFutures"⟩, none),
    (`paragraph12sentence3_1982, `state, "中国", some ⟨"cn-prc"⟩, none),
    (`paragraph12sentence3_1982, `foreignExchange, "同各国的外交关系和经济、文化的交流", some ⟨"cn.preamble.foreignRelationsCulturalEconomicExchange"⟩, none),
    (`paragraph12sentence3_1982, `continueOpposition, "坚持", some ⟨"cn.preamble.maintainOppositionToImperialismHegemonyColonialism"⟩, none),
    (`paragraph12sentence3_1982, `opposedIdeologies, "帝国主义、霸权主义、殖民主义", some ⟨"cn.preamble.imperialismHegemonyColonialism"⟩, none),
    (`paragraph12sentence3_1982, `supportedStruggle, "被压迫民族和发展中国家争取和维护民族独立、发展民族经济的正义斗争", some ⟨"cn.preamble.selfDeterminationEconomicDevelopmentStruggle"⟩, none),
    (`paragraph12sentence3_1982, `peaceProgressGoals, "为维护世界和平和促进人类进步事业", some ⟨"cn.preamble.worldPeaceHumanProgressGoals"⟩, none),
    (`paragraph12sentence3_1982, `striveForGoals, "努力", some ⟨"cn.preamble.striveForWorldPeaceHumanProgress"⟩, none),
    (`paragraph12sentence3_2018, `state, "中国", some ⟨"cn-prc"⟩, none),
    (`paragraph12sentence3_2018, `foreignExchange, "同各国的外交关系和经济、文化交流", some ⟨"cn.preamble.foreignRelationsCulturalEconomicExchange"⟩, none),
    (`paragraph12sentence3_2018, `continueOpposition, "坚持", some ⟨"cn.preamble.maintainOppositionToImperialismHegemonyColonialism"⟩, none),
    (`paragraph12sentence3_2018, `opposedIdeologies, "帝国主义、霸权主义、殖民主义", some ⟨"cn.preamble.imperialismHegemonyColonialism"⟩, none),
    (`paragraph12sentence3_2018, `supportedStruggle, "被压迫民族和发展中国家争取和维护民族独立、发展民族经济的正义斗争", some ⟨"cn.preamble.selfDeterminationEconomicDevelopmentStruggle"⟩, none),
    (`paragraph12sentence3_2018, `peaceProgressGoals, "为维护世界和平和促进人类进步事业", some ⟨"cn.preamble.worldPeaceHumanProgressGoals"⟩, none),
    (`paragraph12sentence3_2018, `striveForGoals, "努力", some ⟨"cn.preamble.striveForWorldPeaceHumanProgress"⟩, none),
    (`constitutionStatus, `law, "法律", some ⟨"cn.preamble.lawForm"⟩, none),
    (`constitutionStatus, `legalForm, "形式", some ⟨"cn.preamble.constitutionalLegalForm"⟩, none),
    (`constitutionStatus, `confirmAchievements, "确认", some ⟨"cn.preamble.confirmPeoplesHistoricalAchievements"⟩, none),
    (`constitutionStatus, `historicalAchievements, "中国各族人民奋斗的成果", some ⟨"cn.preamble.peoplesStruggleAchievements"⟩, none),
    (`constitutionStatus, `prescribeFundamentals, "规定", some ⟨"cn.preamble.prescribeFundamentalInstitutionsTasks"⟩, none),
    (`constitutionStatus, `state, "国家", some ⟨"cn-prc"⟩, none),
    (`constitutionStatus, `fundamentalInstitutions, "根本制度", some ⟨"cn.preamble.nationalFundamentalInstitutions"⟩, none),
    (`constitutionStatus, `fundamentalTasks, "根本任务", some ⟨"cn.preamble.nationalFundamentalTasks"⟩, none),
    (`constitutionStatus, `basicLawState, "国家", some ⟨"cn-prc"⟩, none),
    (`constitutionStatus, `basicLawKind, "根本法", some ⟨"cn.preamble.fundamentalLaw"⟩, none),
    (`constitutionStatus, `possessLegalEffect, "具有", some ⟨"cn.preamble.possessConstitutionalLegalEffect"⟩, none),
    (`constitutionStatus, `legalEffect, "法律效力", some ⟨"cn.preamble.constitutionalLegalEffect"⟩, none),
    (`constitutionalDuty, `forces, "武装力量", some ⟨"cn.constitution.art5.armedForces"⟩, none),
    (`constitutionalDuty, `parties, "政党", some ⟨"cn.constitution.art5.politicalParties"⟩, none),
    (`constitutionalDuty, `associations, "社会团体", some ⟨"cn.constitution.art5.socialAssociations"⟩, none),
    (`constitutionalDuty, `units, "企业事业组织", some ⟨"cn.constitution.art5.enterpriseAndInstitutionOrganizations"⟩, none)]
  let mut count := 0
  for (name,field,spelling,identity,meaning) in rows do
    if let .ok selected := db.atEdition (bodyKey name) e then
      let hit ← (query selected (name ++ field)).toOption
      guard (hit.cursor.spelling == spelling && hit.cursor.modality.isNone &&
        selected.record.site.source.provision.article == ArticleId.body)
      if let some expected := identity then guard (hit.cursor.objectId.toOption == some expected)
      if let some expected := meaning then guard (hit.cursor.binding.bind (·.meaning) == some expected)
      count := count + 1
  return count
#guard supportedEditions.map furtherMarkersAt == [some 143, some 143, some 148, some 148, some 148, some 146]

-- Actual category versus named identity and selected amendment-specific qualifiers.
-- Broad historical guidance/period strings are source scope anchors, not legal
-- commencement, evidence of historical truth, or a concrete member roster.
private def qualifierMarkersAt (e : Edition) : Option Nat := do
  let db ← registry.toOption
  let rows : List (Lean.Name × Lean.Name × String × ObjectRef) := [(`paragraph1sentence1_1982, `stateType, "国家", .organizationType ⟨"state"⟩),
    (`paragraph2sentence1_1982, `feudalQualifier, "封建", .object ⟨"cn.preamble.feudalPoliticalStructure"⟩),
    (`paragraph2sentence1_1982, `transformPoliticalStructure, "变成", .object ⟨"cn.preamble.transformPoliticalStructure"⟩),
    (`paragraph2sentence1_1982, `semiColonial, "半殖民地", .object ⟨"cn.preamble.semiColonialCondition"⟩),
    (`paragraph2sentence1_1982, `semiFeudal, "半封建", .object ⟨"cn.preamble.semiFeudalCondition"⟩),
    (`paragraph2sentence1_1982, `stateType, "国家", .organizationType ⟨"state"⟩),
    (`paragraph2sentence1_2004, `feudalQualifier, "封建", .object ⟨"cn.preamble.feudalPoliticalStructure"⟩),
    (`paragraph2sentence1_2004, `transformPoliticalStructure, "变成", .object ⟨"cn.preamble.transformPoliticalStructure"⟩),
    (`paragraph2sentence1_2004, `semiColonial, "半殖民地", .object ⟨"cn.preamble.semiColonialCondition"⟩),
    (`paragraph2sentence1_2004, `semiFeudal, "半封建", .object ⟨"cn.preamble.semiFeudalCondition"⟩),
    (`paragraph2sentence1_2004, `stateType, "国家", .organizationType ⟨"state"⟩),
    (`paragraph2sentence1_2018, `feudalQualifier, "封建", .object ⟨"cn.preamble.feudalPoliticalStructure"⟩),
    (`paragraph2sentence1_2018, `transformPoliticalStructure, "变成", .object ⟨"cn.preamble.transformPoliticalStructure"⟩),
    (`paragraph2sentence1_2018, `semiColonial, "半殖民地", .object ⟨"cn.preamble.semiColonialCondition"⟩),
    (`paragraph2sentence1_2018, `semiFeudal, "半封建", .object ⟨"cn.preamble.semiFeudalCondition"⟩),
    (`paragraph2sentence1_2018, `stateType, "国家", .organizationType ⟨"state"⟩),
    (`paragraph6sentence1_1982, `prcSociety, "我国社会", .object ⟨"cn.preamble.prcSociety"⟩),
    (`paragraph6sentence3_1982, `takeAsFoundation, "为", .object ⟨"cn.preamble.takeWorkerPeasantAllianceAsFoundation"⟩),
    (`paragraph7sentence1_1982, `historicalGuidance, "在马克思列宁主义、毛泽东思想的指引下", .object ⟨"cn.preamble.marxMaoHistoricalGuidance"⟩),
    (`paragraph7sentence1_1999, `historicalGuidance, "在马克思列宁主义、毛泽东思想的指引下", .object ⟨"cn.preamble.marxMaoHistoricalGuidance"⟩),
    (`paragraph7sentence2_1982, `fundamentalTaskQualifier, "根本", .object ⟨"cn.preamble.fundamentalTaskQualifier"⟩),
    (`paragraph7sentence3_1982, `guidance, "马克思列宁主义、毛泽东思想指引", .object ⟨"cn.preamble.marxMaoPolicyGuidance"⟩),
    (`paragraph7sentence3_1993, `fundamentalTaskQualifier, "根本", .object ⟨"cn.preamble.fundamentalTaskQualifier"⟩),
    (`paragraph7sentence3_1993, `policyBasis, "根据建设有中国特色社会主义的理论", .object ⟨"cn.preamble.theoryOfBuildingSocialismChineseCharacteristics"⟩),
    (`paragraph7sentence3_1999, `fundamentalTaskQualifier, "根本", .object ⟨"cn.preamble.fundamentalTaskQualifier"⟩),
    (`paragraph7sentence3_1999, `policyBasis, "沿着建设有中国特色社会主义的道路", .object ⟨"cn.preamble.roadOfBuildingSocialismChineseCharacteristics"⟩),
    (`paragraph7sentence3_2004, `fundamentalTaskQualifier, "根本", .object ⟨"cn.preamble.fundamentalTaskQualifier"⟩),
    (`paragraph7sentence3_2004, `policyBasis, "沿着中国特色社会主义道路", .object ⟨"cn.preamble.socialismChineseCharacteristicsRoad"⟩),
    (`paragraph7sentence4_1993, `guidance, "马克思列宁主义、毛泽东思想指引", .object ⟨"cn.preamble.marxMaoPolicyGuidance"⟩),
    (`paragraph7sentence4_1999, `guidance, "马克思列宁主义、毛泽东思想、邓小平理论指引", .object ⟨"cn.preamble.marxMaoDengPolicyGuidance"⟩),
    (`paragraph7sentence4_2004, `guidance, "马克思列宁主义、毛泽东思想、邓小平理论和“三个代表”重要思想指引", .object ⟨"cn.preamble.marxMaoDengThreeRepresentsPolicyGuidance"⟩),
    (`paragraph7sentence4_2018, `guidance, "马克思列宁主义、毛泽东思想、邓小平理论、“三个代表”重要思想、科学发展观、习近平新时代中国特色社会主义思想指引", .object ⟨"cn.preamble.marxMaoDengThreeRepresentsScientificDevelopmentXiPolicyGuidance"⟩),
    (`paragraph8sentence1_1982, `socialClassType, "阶级", CnLaw.Objects.RelationClaims.Category.socialClassRef),
    (`constructionDuty, `socialistIdeology, "社会主义", .object ⟨"cn.constitution.socialism"⟩),
    (`paragraph10sentence2_1982, `historicalPeriod, "在长期的革命和建设过程中", .object ⟨"cn.preamble.revolutionConstructionPeriod"⟩),
    (`paragraph10sentence2_2004, `historicalPeriod, "在长期的革命和建设过程中", .object ⟨"cn.preamble.revolutionConstructionPeriod"⟩),
    (`paragraph10sentence2_2018, `historicalPeriod, "在长期的革命、建设、改革过程中", .object ⟨"cn.preamble.revolutionConstructionReformPeriod"⟩),
    (`cppccRole, `activityContext, "在国家政治生活、社会生活和对外友好活动中", .object ⟨"cn.preamble.cppccPublicActivityContext"⟩),
    (`cppccRole, `modernizationContext, "在进行社会主义现代化建设、维护国家的统一和团结的斗争中", .object ⟨"cn.preamble.cppccModernizationNationalUnityContext"⟩),
    (`paragraph11sentence1_1982, `unifiedStateQualifier, "统一", .object ⟨"cn.preamble.unifiedStateQualifier"⟩),
    (`paragraph11sentence1_1982, `multiethnicStateQualifier, "多民族", .object ⟨"cn.preamble.multiethnicStateQualifier"⟩),
    (`paragraph11sentence1_1982, `stateType, "国家", .organizationType ⟨"state"⟩),
    (`paragraph11sentence2_1982, `equality, "平等", .object ⟨"cn.constitution.art4.equalStanding"⟩),
    (`paragraph11sentence2_1982, `unity, "团结", .object ⟨"cn.constitution.art4.ethnicUnity"⟩),
    (`paragraph11sentence2_1982, `assistance, "互助", .object ⟨"cn.constitution.art4.mutualAssistance"⟩),
    (`paragraph11sentence2_2018, `equality, "平等", .object ⟨"cn.constitution.art4.equalStanding"⟩),
    (`paragraph11sentence2_2018, `unity, "团结", .object ⟨"cn.constitution.art4.ethnicUnity"⟩),
    (`paragraph11sentence2_2018, `assistance, "互助", .object ⟨"cn.constitution.art4.mutualAssistance"⟩),
    (`paragraph11sentence2_2018, `harmony, "和谐", .object ⟨"cn.constitution.art4.harmony"⟩),
    (`constitutionalDuty, `fundamentalGuidelineQualifier, "根本", .object ⟨"cn.preamble.fundamentalGuidelineQualifier"⟩)]
  let mut count := 0
  for (name,field,spelling,expected) in rows do
    if let .ok selected := db.atEdition (bodyKey name) e then
      let hit ← (query selected (name ++ field)).toOption
      guard (hit.cursor.spelling == spelling && hit.cursor.objectReference.toOption == some expected &&
        hit.cursor.modality.isNone && selected.record.site.source.provision.article == ArticleId.body)
      count := count + 1
  return count
#guard supportedEditions.map qualifierMarkersAt == [some 23, some 23, some 24, some 24, some 24, some 25]

-- The independently registered source body is an ordinary internal document
-- coordinate, not an invented legal article. Every selected paragraph is
-- covered exactly once; removing a whole shard or duplicating it cannot pass.
#guard supportedEditions.all fun e => Corpus.coversDocument archive shards e (.ordinary 0)
#guard supportedEditions.all fun e => !Corpus.coversDocument archive shards.tail e (.ordinary 0)
#guard supportedEditions.all fun e => !Corpus.coversDocument archive (Paragraph01.preamble :: shards) e (.ordinary 0)

private def eventAspectMarkersAt (e : Edition) : Option Nat := do
  let db ← registry.toOption
  let rows : List (Lean.Name × Lean.Name × String × CnLaw.Syntax.SourceAtomicMeaning × UD.DepRel) := [
    (`paragraph1sentence2_1982, `perfective1, "了", .viewpoint .perfective, .aux),
    (`paragraph2sentence2_1982, `perfective1, "了", .viewpoint .perfective, .aux),
    (`paragraph3sentence1_1982, `perfective1, "了", .viewpoint .perfective, .aux),
    (`paragraph4sentence1_1982, `perfective1, "了", .viewpoint .perfective, .aux),
    (`paragraph4sentence1_1982, `perfective2, "了", .viewpoint .perfective, .aux),
    (`paragraph5sentence1_1982, `perfective1, "了", .viewpoint .perfective, .aux),
    (`paragraph5sentence1_1982, `perfective2, "了", .viewpoint .perfective, .aux),
    (`paragraph5sentence1_1982, `perfective3, "了", .viewpoint .perfective, .aux),
    (`paragraph5sentence2_1982, `perfective1, "了", .viewpoint .perfective, .aux),
    (`paragraph6sentence1_1982, `perfective1, "了", .viewpoint .perfective, .aux),
    (`paragraph6sentence2_1982, `perfect1, "已经", .viewpoint .perfect, .advmod),
    (`paragraph6sentence2_1982, `perfect2, "已经", .viewpoint .perfect, .advmod),
    (`paragraph6sentence2_1982, `perfect3, "已经", .viewpoint .perfect, .advmod),
    (`plaHistory, `perfective1, "了", .viewpoint .perfective, .aux),
    (`plaHistory, `perfective2, "了", .viewpoint .perfective, .aux),
    (`plaHistory, `perfective3, "了", .viewpoint .perfective, .aux),
    (`paragraph6sentence5_1982, `perfective1, "了", .viewpoint .perfective, .aux),
    (`paragraph6sentence5_1982, `perfect1, "已经", .viewpoint .perfect, .advmod),
    (`paragraph6sentence6_1982, `perfective1, "了", .viewpoint .perfective, .aux),
    (`paragraph6sentence6_1982, `perfective2, "了", .viewpoint .perfective, .aux),
    (`paragraph6sentence7_1982, `perfective1, "了", .viewpoint .perfective, .aux),
    (`paragraph7sentence2_1993, `imperfective1, "正", .viewpoint .imperfective, .advmod),
    (`paragraph7sentence2_1999, `prospective1, "将", .viewpoint .prospective, .aux),
    (`paragraph7sentence3_1982, `prospective1, "将", .viewpoint .prospective, .aux),
    (`paragraph7sentence3_1982, `continuation1, "继续", .phase .continuation, .advmod),
    (`paragraph7sentence4_1993, `prospective1, "将", .viewpoint .prospective, .aux),
    (`paragraph7sentence4_1993, `continuation1, "继续", .phase .continuation, .advmod),
    (`paragraph7sentence4_1999, `prospective1, "将", .viewpoint .prospective, .aux),
    (`paragraph7sentence4_1999, `continuation1, "继续", .phase .continuation, .advmod),
    (`paragraph7sentence4_2004, `prospective1, "将", .viewpoint .prospective, .aux),
    (`paragraph7sentence4_2004, `continuation1, "继续", .phase .continuation, .advmod),
    (`paragraph7sentence4_2018, `prospective1, "将", .viewpoint .prospective, .aux),
    (`paragraph7sentence4_2018, `continuation1, "继续", .phase .continuation, .advmod),
    (`paragraph8sentence1_1982, `perfect1, "已经", .viewpoint .perfect, .advmod),
    (`paragraph8sentence1_1982, `prospective1, "将", .viewpoint .prospective, .aux),
    (`paragraph10sentence2_1982, `perfect1, "已经", .viewpoint .perfect, .advmod),
    (`paragraph10sentence2_1982, `prospective1, "将", .viewpoint .prospective, .aux),
    (`paragraph10sentence2_1982, `continuation1, "继续", .phase .continuation, .advmod),
    (`paragraph10sentence2_2004, `perfect1, "已经", .viewpoint .perfect, .advmod),
    (`paragraph10sentence2_2004, `prospective1, "将", .viewpoint .prospective, .aux),
    (`paragraph10sentence2_2004, `continuation1, "继续", .phase .continuation, .advmod),
    (`paragraph10sentence2_2018, `perfect1, "已经", .viewpoint .perfect, .advmod),
    (`paragraph10sentence2_2018, `prospective1, "将", .viewpoint .prospective, .aux),
    (`paragraph10sentence2_2018, `continuation1, "继续", .phase .continuation, .advmod),
    (`cppccRole, `perfective1, "了", .viewpoint .perfective, .aux),
    (`cppccRole, `prospective1, "将", .viewpoint .prospective, .aux),
    (`paragraph10sentence4_1993, `prospective1, "将", .viewpoint .prospective, .aux),
    (`paragraph11sentence2_1982, `perfect1, "已经", .viewpoint .perfect, .advmod),
    (`paragraph11sentence2_1982, `prospective1, "将", .viewpoint .prospective, .aux),
    (`paragraph11sentence2_1982, `continuation1, "继续", .phase .continuation, .advmod),
    (`paragraph11sentence2_2018, `perfect1, "已经", .viewpoint .perfect, .advmod),
    (`paragraph11sentence2_2018, `prospective1, "将", .viewpoint .prospective, .aux),
    (`paragraph11sentence2_2018, `continuation1, "继续", .phase .continuation, .advmod),
    (`constitutionStatus, `perfective1, "了", .viewpoint .perfective, .aux),
    (`constitutionStatus, `perfective2, "了", .viewpoint .perfective, .aux)]
  let mut count := 0
  for (owner,name,word,meaning,role) in rows do
    if let .ok source := db.atEdition (bodyKey owner) e then
      let hit ← (query source (owner ++ name)).toOption
      guard (hit.cursor.spelling == word && hit.cursor.binding.bind (·.meaning) == some meaning &&
        hit.cursor.node.row.grammar.dependency == some role && hit.cursor.modality.isNone &&
        source.record.site.source.provision.article == .ordinary 0)
      count := count + 1
  return count
#guard supportedEditions.map eventAspectMarkersAt == [some 35, some 35, some 37, some 37, some 37, some 37]

-- Local event markers and shared predicate host are read by the same
-- generic predicate-content path. A grammatical subject is not itself a
-- verified legal actor, and the aspect gives no event/edition date.
private def eventGeometryAt (e : Edition) : Option Bool := do
  let db ← registry.toOption
  let ethnic := if e == .amended2018 then `paragraph11sentence2_2018 else `paragraph11sentence2_1982
  let selected ← (db.atEdition (bodyKey ethnic) e).toOption
  let establish ← (query selected (ethnic ++ `establishEthnicRelations)).toOption
  let strengthen ← (query selected (ethnic ++ `strengthenEthnicRelations)).toOption
  let a ← (establish.cursor.predicateContentFor none).toOption
  let b ← (strengthen.cursor.predicateContentFor none).toOption
  let aa ← a.aspects.toOption
  let bb ← b.aspects.toOption
  guard (aa.length == 1 && aa.any (fun v => v.meaning == .viewpoint .perfect) &&
    bb.length == 2 && bb.any (fun v => v.meaning == .viewpoint .prospective) &&
    bb.any (fun v => v.meaning == .phase .continuation) && a.modal.isNone && b.modal.isNone)
  let name := if e == .amended2018 then `paragraph10sentence2_2018
    else if e == .amended2004 then `paragraph10sentence2_2004 else `paragraph10sentence2_1982
  let shared ← (db.atEdition (bodyKey name) e).toOption
  let left ← (query shared (name ++ `consolidateFront)).toOption
  let right ← (query shared (name ++ `developFront)).toOption
  let a ← (left.cursor.predicateContentFor none).toOption
  let b ← (right.cursor.predicateContentFor none).toOption
  let aa ← a.aspects.toOption
  let bb ← b.aspects.toOption
  guard (aa.length == 2 && bb.length == 2 &&
    aa.map (fun v => (v.marker.id,v.host.id,v.meaning)) == bb.map (fun v => (v.marker.id,v.host.id,v.meaning)) &&
    aa.any (fun v => v.meaning == .viewpoint .prospective) && aa.any (fun v => v.meaning == .phase .continuation))
  return true
#guard supportedEditions.all fun e => eventGeometryAt e == some true

-- First-source identity and independent later statutory reference. The
-- atom is actually anchored in the body at this selected edition.
private def firstTermSourcesAt (e : Edition) : Option Bool := do
  let db ← registry.toOption
  for (owner,term,word,expected) in [
    (`paragraph1sentence1_1982, `stateTerm, "国家", ObjectRef.organizationType ⟨"state"⟩),
    (`paragraph5sentence1_1982, `prcTerm, "中华人民共和国", .object ⟨"cn-prc"⟩),
    (`paragraph6sentence1_1982, `socialismTerm, "社会主义", .object ⟨"cn.constitution.socialism"⟩),
    (`constitutionStatus, `constitutionTerm, "宪法", .object ⟨"cn.constitution.art5.constitution"⟩)] do
    let selected ← (db.atEdition (bodyKey owner) e).toOption
    let actual ← (selected.term (owner ++ term)).toOption
    guard (actual.spelling == word && actual.origin.objectReference.toOption == some expected &&
      selected.record.site.source.provision.article == .ordinary 0)
  for (article,owner,localField,firstOwner,firstTerm,expected) in [
      (article1,`stateNature,`subject,`paragraph5sentence1_1982,`prcTerm,ObjectRef.object ⟨"cn-prc"⟩),
      (article1,`stateNature,`ideology,`paragraph6sentence1_1982,`socialismTerm,.object ⟨"cn.constitution.socialism"⟩),
      (article1,`stateNature,`category,`paragraph1sentence1_1982,`stateTerm,.organizationType ⟨"state"⟩),
      (RuleOfLaw.article5,`constitutionalSupremacy,`constitution,`constitutionStatus,`constitutionTerm,.object ⟨"cn.constitution.art5.constitution"⟩)] do
    let selected ← (db.atEdition (article.key owner) e).toOption
    let actual ← (query selected (owner ++ localField)).toOption
    let citation ← (actual.cursor.resolve (firstOwner ++ firstTerm)).toOption
    guard (citation.targetKey == bodyKey firstOwner && citation.target.ref == selected.ref &&
      citation.target.record.site.source.provision.article == .ordinary 0 &&
      citation.origin.objectReference.toOption == some expected && actual.cursor.objectReference.toOption == some expected &&
      selected.record.site.source.provision.article != .ordinary 0)
  return true
#guard supportedEditions.all fun e => firstTermSourcesAt e == some true
#guard (show Option Bool from do
  let db ← (registryFor [article1]).toOption
  let selected ← (db.atEdition (article1.key `stateNature) .enacted1982).toOption
  let actual ← (query selected `stateNature.subject).toOption
  let .error .missingEvidence := actual.cursor.resolve `paragraph5sentence1_1982.prcTerm | return false
  let .error .missingEvidence := actual.cursor.objectReference | return false
  return true) == some true

-- The party leadership occurrence was added in 2018; its identity is
-- inherited from the actual Preamble first source, not a local payload.
#guard (show Option Bool from do
  let db ← registry.toOption
  let key := article1.key `partyLeadership
  guard ((db.atEdition key .amended2004).toOption.isNone)
  let selected ← (db.atEdition key .amended2018).toOption
  let actual ← (query selected `partyLeadership.party).toOption
  let citation ← (actual.cursor.resolve `paragraph5sentence1_1982.cpcTerm).toOption
  guard (actual.cursor.node.row.value.isNone && actual.cursor.spelling == "中国共产党" &&
    citation.targetKey == bodyKey `paragraph5sentence1_1982 && citation.target.ref == selected.ref &&
    citation.target.record.site.source.provision.article == ArticleId.body &&
    citation.target.record.site.address == .sentence "5" 1 [] &&
    citation.origin.objectId.toOption == some ⟨"cn-cpc"⟩ &&
    actual.cursor.objectId.toOption == some ⟨"cn-cpc"⟩)
  let origin := Paragraph05.preamble
  let reference := articlePreparedWindows.referenceFor?
  let read := origin.directExportIdentityAt reference .amended2018
    `paragraph5sentence1_1982 .body (.sentence "5" 1 [])
  guard (read `cpcTerm == actual.cursor.objectId.toOption)
  let missing ← (registryFor [article1]).toOption
  let without ← (missing.atEdition key .amended2018).toOption
  let unresolved ← (query without `partyLeadership.party).toOption
  let .error .missingEvidence := unresolved.cursor.resolve `paragraph5sentence1_1982.cpcTerm | return false
  let .error .missingEvidence := unresolved.cursor.objectReference | return false
  return true) == some true

-- Direct structural identity is not a citation or an official judgement.
-- Use the actual source declaration plus its registered edition/printed address.
#guard (show Option Bool from do
  let origin := Paragraph05.preamble
  let ref := articlePreparedWindows.referenceFor?
  let owner := `paragraph5sentence1_1982
  let exportKey := owner ++ `cpcTerm
  let direct := fun (a : Article Edition Label Bindings) => a.directExportIdentityAt ref .amended2018 owner
    .body (.sentence "5" 1 []) `cpcTerm
  guard (direct origin == some ⟨"cn-cpc"⟩ &&
    (direct {origin with instrument := "wrong"}).isNone &&
    (origin.directExportIdentityAt ref .amended2018 owner .body (.sentence "5" 2 []) `cpcTerm).isNone &&
    (origin.directExportIdentityAt ref .amended2018 `wrong .body (.sentence "5" 1 []) `cpcTerm).isNone &&
    (origin.directExportIdentityAt ref .enacted1975 owner .body (.sentence "5" 1 []) `cpcTerm).isNone)
  let [sentence] := origin.sentences.filter (·.owner == owner) | none
  guard ((direct {origin with sentences := sentence :: origin.sentences}).isNone)
  let changed := fun (alter : Row Label Bindings → Row Label Bindings) =>
    let sentences := origin.sentences.map fun s =>
      if s.owner == owner then
        let rows := s.rows.map fun entry =>
          let isTarget := entry.row.exports.contains exportKey
          if isTarget then {entry with row := alter entry.row} else entry
        {s with rows}
      else s
    {origin with sentences}
  guard ((direct (changed fun row => {row with exports := exportKey :: row.exports})).isNone &&
    (direct (changed fun row => {row with value := row.value.map (fun values => values ++ values)})).isNone &&
    (direct (changed fun row => {row with grammar := {row.grammar with
      references := .exported `paragraph5sentence1_1982.prcTerm :: row.grammar.references}})).isNone)
  return true).getD false

-- A stable identity may outlive the sentence where it was first introduced.
-- Its old source must not be presented as current evidence.
private def durableTermSourcesAt (e : Edition) : Option Bool := do
  let db ← registry.toOption
  let marketKey := EconomicOrder.article15.key `establishSystem
  let market ← (db.atEdition marketKey e).toOption
  match e with
  | .enacted1982 | .amended1988 =>
    guard ((market.term `establishSystem.marketIdentityTerm).toOption.isNone)
  | _ =>
    let first ← (market.term `establishSystem.marketIdentityTerm).toOption
    guard (first.origin.objectId.toOption == some ⟨"cn.constitution.art11.socialistMarketEconomy"⟩)
  if e == .amended2018 then
    let old ← (db.atEdition (bodyKey `paragraph11sentence2_1982) .enacted1982).toOption
    guard ((db.atEdition (bodyKey `paragraph11sentence2_1982) e).toOption.isNone)
    let current ← (db.atEdition (bodyKey `paragraph11sentence2_2018) e).toOption
    for (term, field, expected) in [(`equalStandingTerm, `equality, "cn.constitution.art4.equalStanding"),
        (`ethnicUnityTerm, `unity, "cn.constitution.art4.ethnicUnity"), (`mutualAssistanceTerm, `assistance, "cn.constitution.art4.mutualAssistance")] do
      let prior ← (old.term (`paragraph11sentence2_1982 ++ term)).toOption
      let hit ← (query current (`paragraph11sentence2_2018 ++ field)).toOption
      guard (prior.origin.objectId.toOption == some ⟨expected⟩ && hit.cursor.objectId.toOption == some ⟨expected⟩)
      guard (current.record.site.address == .sentence "11" 2 [] && current.ref != old.ref)
  return true
#guard supportedEditions.all fun e => durableTermSourcesAt e == some true

-- The linguistic relation orders actual reference situations; the
-- historical quotation's date is not the legal edition's effective date.
private def relativeTimeSourcesAt (e : Edition) : Option Bool := do
  let db ← registry.toOption
  let name := if e == .amended2018 then `paragraph2sentence1_2018
    else if e == .amended2004 then `paragraph2sentence1_2004 else `paragraph2sentence1_1982
  let selected ← (db.atEdition (bodyKey name) e).toOption
  let actual ← (query selected (name ++ `transformPoliticalStructure)).toOption
  let frame ← (actual.cursor.predicateContentFor none).toOption
  let [relative] ← frame.relativeEventTimes.toOption | none
  guard (relative.marker.spelling == "以后" && relative.relation == .after &&
    relative.referencePredicates.isEmpty && relative.reference.spelling.contains '年')
  let history ← (db.atEdition (bodyKey `paragraph6sentence1_1982) e).toOption
  let actual ← (query history `paragraph6sentence1_1982.realizeTransition).toOption
  let frame ← (actual.cursor.predicateContentFor none).toOption
  let [relative] ← frame.relativeEventTimes.toOption | none
  let [prior] := relative.referencePredicates | none
  guard (relative.relation == .after && relative.marker.spelling == "以后" &&
    prior.predicate.spelling == "成立" && prior.subject.any (fun c => c.spelling == "中华人民共和国") &&
    prior.predicate.modality.isNone && frame.modal.isNone)
  return true
#guard supportedEditions.all fun e => relativeTimeSourcesAt e == some true

end CheckPreamble
