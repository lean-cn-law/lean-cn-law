-- @audit-tag preamble-sources
import CnLaw.Kernel.Syntax.Tree.Comparison
import CnLaw.Kernel.Syntax.Tree.Quantity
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

-- Expected version-specific test rows specify the original independent
-- historical windows separately from the one logical source path.
private structure ExpectedVariant where
  owner : Lean.Name
  first : Edition
  last : Edition

private def ExpectedVariant.active (v : ExpectedVariant) (e : Edition) : Bool :=
  let domain := Paragraph01.preamble.domain
  match domain.ordinal? v.first, domain.ordinal? v.last, domain.ordinal? e with
  | some first, some last, some i => first ≤ i && i ≤ last
  | _,_,_ => false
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
#guard (shards.flatMap (·.owners)).length == 37
#guard (shards.flatMap (·.owners)).eraseDups.length == 37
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
  let names : List ExpectedVariant := [⟨`paragraph5.sentence1, .enacted1982, .amended2018⟩,
    ⟨`paragraph7.sentence1, .enacted1982, .amended1993⟩,
    ⟨`paragraph7.sentence1, .amended1999, .amended2018⟩,
    ⟨`paragraph7.sentence3, .enacted1982, .amended1988⟩,
    ⟨`paragraph7.sentence4, .amended1993, .amended1993⟩,
    ⟨`paragraph7.sentence4, .amended1999, .amended1999⟩,
    ⟨`paragraph7.sentence4, .amended2004, .amended2004⟩,
    ⟨`paragraph7.sentence4, .amended2018, .amended2018⟩,
    ⟨`paragraph10.sentence2, .enacted1982, .amended1999⟩,
    ⟨`paragraph10.sentence2, .amended2004, .amended2004⟩,
    ⟨`paragraph10.sentence2, .amended2018, .amended2018⟩,
    ⟨`paragraph10.sentence4, .amended1993, .amended2018⟩]
  let mut count := 0
  for variant in names do
    if variant.active e then
      let name := variant.owner
      let selected ← (db.atEdition (bodyKey name) e).toOption
      let choice ← (query selected (name ++ `party)).toOption
      guard (choice.cursor.spelling == "中国共产党" &&
        choice.cursor.objectId.toOption == some ⟨"cn-cpc"⟩ &&
        choice.cursor.modality.isNone && selected.record.site.source.provision.article == ArticleId.body)
      count := count + 1
  guard (count == (if e == .enacted1982 || e == .amended1988 then 4 else 5))
  let numberSources : List (ExpectedVariant × Nat) := [(⟨`paragraph2.sentence1, .enacted1982, .amended1999⟩, 1840),
    (⟨`paragraph2.sentence1, .amended2004, .amended2004⟩, 1840),
    (⟨`paragraph2.sentence1, .amended2018, .amended2018⟩, 1840),
    (⟨`paragraph3.sentence1, .enacted1982, .amended2018⟩, 20)]
  let mut numbers := 0
  for (variant, amount) in numberSources do
    if variant.active e then
      let name := variant.owner
      let selected ← (db.atEdition (bodyKey name) e).toOption
      let hit ← (query selected (name ++ `historicalNumber)).toOption
      let phrase ← hit.cursor.parent?
      let calendar ← phrase.calendarOrdinal.toOption
      let isCentury := name == `paragraph3.sentence1
      let unit ← (query selected (name ++ (if isCentury then `centuryUnit else `yearUnit))).toOption
      guard (hit.cursor.binding.bind (·.meaning) == some (.ordinalIndex amount) &&
        calendar.number.id == hit.id && calendar.unit.id == unit.id && calendar.index == amount &&
        calendar.scale == (if isCentury then .calendarCentury else .calendarYear) &&
        (if isCentury then calendar.suffix.isNone else
          calendar.suffix.any (fun (marker,relation) => marker.spelling == "以后" && relation == .after)) &&
        phrase.measure.toOption.isNone && hit.cursor.modality.isNone &&
        selected.record.site.source.provision.article == ArticleId.body)
      numbers := numbers + 1
  guard (numbers == 2)
  let quantified : List (ExpectedVariant × Lean.Name) := [(⟨`paragraph7.sentence1, .enacted1982, .amended1993⟩, `both),
    (⟨`constructionDuty, .enacted1982, .amended2018⟩, `allEligible),
    (⟨`constitutionalDuty, .enacted1982, .amended2018⟩, `allInstitutions),
    (⟨`constitutionalDuty, .enacted1982, .amended2018⟩, `allParties),
    (⟨`constitutionalDuty, .enacted1982, .amended2018⟩, `allAssociations),
    (⟨`constitutionalDuty, .enacted1982, .amended2018⟩, `allUnits)]
  let mut quantifierCount := 0
  for (variant, field) in quantified do
    if variant.active e then
      let name := variant.owner
      let selected ← (db.atEdition (bodyKey name) e).toOption
      let hit ← (query selected (name ++ field)).toOption
      guard (hit.cursor.binding.bind (·.meaning) == some (.quantifier .universal) &&
        hit.cursor.modality.isNone && selected.record.site.source.provision.article == ArticleId.body)
      quantifierCount := quantifierCount + 1
  guard (quantifierCount == (if e == .enacted1982 || e == .amended1988 || e == .amended1993 then 6 else 5))
  return true
#guard supportedEditions.all fun e => sourceMarkersAt e == some true

-- The same actual words with a forged ordinary quantity, zero index or
-- a noncalendar unit do not become a calendar position.
private def wrongCalendarOrdinal (e : Edition) : Option Bool := do
  let db ← registry.toOption
  let key := bodyKey `paragraph3.sentence1
  let s ← (db.atEdition key e).toOption
  let number ← (query s `paragraph3.sentence1.historicalNumber).toOption
  let unit ← (query s `paragraph3.sentence1.centuryUnit).toOption
  for (id,meaning) in [(number.id,CnLaw.Syntax.SourceAtomicMeaning.quantityMagnitude 20),
      (number.id,.ordinalIndex 0),(unit.id,.quantityUnit .count)] do
    let rows := s.record.tree.rows.zipIdx.map fun (r,i) =>
      if i == id then {r with value := r.value.map (List.map fun binding =>
        {binding with meaning := some meaning})} else r
    let tree ← certify rows
    guard (tree.index.text == s.record.tree.index.text)
    let override (id : ProvisionId) (epoch : Edition) : Except Failure (CnLaw.Syntax.Static.Record Label Bindings) :=
      if id == key && epoch == e then .ok ⟨s.record.site,tree⟩ else db.record id epoch
    let changed : Registry Edition := {db with record := override}
    let bad ← (changed.atEdition key e).toOption
    let hit ← (query bad `paragraph3.sentence1.historicalNumber).toOption
    let scope ← hit.cursor.parent?
    guard scope.calendarOrdinal.toOption.isNone
  return true
#guard supportedEditions.all fun e => wrongCalendarOrdinal e == some true

-- The source-local typed identities are concepts / act types, not facts that
-- those acts occurred, or new authority / obligations. Check every exact selected
-- occurrence in all six historical versions, including distinct policy revisions.
private def conceptMarkersAt (e : Edition) : Option Nat := do
  let db ← registry.toOption
  let rows : List (ExpectedVariant × Lean.Name × String × String) := [(⟨`paragraph6.sentence3, .enacted1982, .amended2018⟩, `regime, "cn.constitution.peoplesDemocraticDictatorship", "人民民主专政"),
    (⟨`paragraph7.sentence2, .enacted1982, .amended1988⟩, `conductModernization, "cn.preamble.conductModernization", "进行"),
    (⟨`paragraph7.sentence2, .enacted1982, .amended1988⟩, `modernization, "cn.preamble.socialistModernization", "社会主义现代化建设"),
    (⟨`paragraph7.sentence2, .amended1993, .amended1993⟩, `initialStage, "cn.preamble.socialismInitialStage", "社会主义初级阶段"),
    (⟨`paragraph7.sentence2, .amended1999, .amended2018⟩, `initialStage, "cn.preamble.socialismInitialStage", "社会主义初级阶段"),
    (⟨`paragraph7.sentence3, .enacted1982, .amended1988⟩, `maintainRegime, "cn.preamble.maintainRegime", "坚持"),
    (⟨`paragraph7.sentence3, .enacted1982, .amended1988⟩, `regime, "cn.constitution.peoplesDemocraticDictatorship", "人民民主专政"),
    (⟨`paragraph7.sentence3, .enacted1982, .amended1988⟩, `maintainSocialistRoad, "cn.preamble.maintainSocialistRoad", "坚持"),
    (⟨`paragraph7.sentence3, .enacted1982, .amended1988⟩, `socialistRoad, "cn.preamble.socialistRoad", "社会主义道路"),
    (⟨`paragraph7.sentence3, .enacted1982, .amended1988⟩, `improveSocialistInstitutions, "cn.preamble.improveSocialistInstitutions", "完善"),
    (⟨`paragraph7.sentence3, .enacted1982, .amended1988⟩, `socialistInstitutions, "cn.preamble.socialistInstitutions", "社会主义的各项制度"),
    (⟨`paragraph7.sentence3, .enacted1982, .amended1988⟩, `developSocialistDemocracy, "cn.preamble.developSocialistDemocracy", "发展"),
    (⟨`paragraph7.sentence3, .enacted1982, .amended1988⟩, `socialistDemocracy, "cn.preamble.socialistDemocracy", "社会主义民主"),
    (⟨`paragraph7.sentence3, .enacted1982, .amended1988⟩, `strengthenSocialistLegalSystem, "cn.preamble.strengthenSocialistLegalSystem", "健全"),
    (⟨`paragraph7.sentence3, .enacted1982, .amended1988⟩, `socialistLegalSystem, "cn.preamble.socialistLegalSystem", "社会主义法制"),
    (⟨`paragraph7.sentence3, .enacted1982, .amended1988⟩, `realizeSectorModernization, "cn.preamble.realizeSectorModernization", "实现"),
    (⟨`paragraph7.sentence3, .enacted1982, .amended1988⟩, `sectorModernization, "cn.preamble.fourSectorModernization", "工业、农业、国防和科学技术的现代化"),
    (⟨`paragraph7.sentence3, .enacted1982, .amended1988⟩, `developmentGoal, "cn.preamble.highCivilizationDemocracyGoal", "高度文明、高度民主的社会主义国家"),
    (⟨`paragraph7.sentence3, .amended1993, .amended1993⟩, `conductModernization, "cn.preamble.conductModernization", "进行"),
    (⟨`paragraph7.sentence3, .amended1993, .amended1993⟩, `modernization, "cn.preamble.socialistModernization", "社会主义现代化建设"),
    (⟨`paragraph7.sentence3, .amended1999, .amended1999⟩, `conductModernization, "cn.preamble.conductModernization", "进行"),
    (⟨`paragraph7.sentence3, .amended1999, .amended1999⟩, `modernization, "cn.preamble.socialistModernization", "社会主义现代化建设"),
    (⟨`paragraph7.sentence3, .amended2004, .amended2018⟩, `conductModernization, "cn.preamble.conductModernization", "进行"),
    (⟨`paragraph7.sentence3, .amended2004, .amended2018⟩, `modernization, "cn.preamble.socialistModernization", "社会主义现代化建设"),
    (⟨`paragraph7.sentence4, .amended1993, .amended1993⟩, `maintainRegime, "cn.preamble.maintainRegime", "坚持"),
    (⟨`paragraph7.sentence4, .amended1993, .amended1993⟩, `regime, "cn.constitution.peoplesDemocraticDictatorship", "人民民主专政"),
    (⟨`paragraph7.sentence4, .amended1993, .amended1993⟩, `maintainSocialistRoad, "cn.preamble.maintainSocialistRoad", "坚持"),
    (⟨`paragraph7.sentence4, .amended1993, .amended1993⟩, `socialistRoad, "cn.preamble.socialistRoad", "社会主义道路"),
    (⟨`paragraph7.sentence4, .amended1993, .amended1993⟩, `maintainReformOpening, "cn.preamble.maintainReformOpening", "坚持"),
    (⟨`paragraph7.sentence4, .amended1993, .amended1993⟩, `reformOpening, "cn.preamble.reformOpening", "改革开放"),
    (⟨`paragraph7.sentence4, .amended1993, .amended1993⟩, `improveSocialistInstitutions, "cn.preamble.improveSocialistInstitutions", "完善"),
    (⟨`paragraph7.sentence4, .amended1993, .amended1993⟩, `socialistInstitutions, "cn.preamble.socialistInstitutions", "社会主义的各项制度"),
    (⟨`paragraph7.sentence4, .amended1993, .amended1993⟩, `developSocialistDemocracy, "cn.preamble.developSocialistDemocracy", "发展"),
    (⟨`paragraph7.sentence4, .amended1993, .amended1993⟩, `socialistDemocracy, "cn.preamble.socialistDemocracy", "社会主义民主"),
    (⟨`paragraph7.sentence4, .amended1993, .amended1993⟩, `strengthenSocialistLegalSystem, "cn.preamble.strengthenSocialistLegalSystem", "健全"),
    (⟨`paragraph7.sentence4, .amended1993, .amended1993⟩, `socialistLegalSystem, "cn.preamble.socialistLegalSystem", "社会主义法制"),
    (⟨`paragraph7.sentence4, .amended1993, .amended1993⟩, `realizeSectorModernization, "cn.preamble.realizeSectorModernization", "实现"),
    (⟨`paragraph7.sentence4, .amended1993, .amended1993⟩, `sectorModernization, "cn.preamble.fourSectorModernization", "工业、农业、国防和科学技术的现代化"),
    (⟨`paragraph7.sentence4, .amended1993, .amended1993⟩, `developmentGoal, "cn.preamble.prosperousDemocraticCivilizedGoal", "富强、民主、文明的社会主义国家"),
    (⟨`paragraph7.sentence4, .amended1999, .amended1999⟩, `maintainRegime, "cn.preamble.maintainRegime", "坚持"),
    (⟨`paragraph7.sentence4, .amended1999, .amended1999⟩, `regime, "cn.constitution.peoplesDemocraticDictatorship", "人民民主专政"),
    (⟨`paragraph7.sentence4, .amended1999, .amended1999⟩, `maintainSocialistRoad, "cn.preamble.maintainSocialistRoad", "坚持"),
    (⟨`paragraph7.sentence4, .amended1999, .amended1999⟩, `socialistRoad, "cn.preamble.socialistRoad", "社会主义道路"),
    (⟨`paragraph7.sentence4, .amended1999, .amended1999⟩, `maintainReformOpening, "cn.preamble.maintainReformOpening", "坚持"),
    (⟨`paragraph7.sentence4, .amended1999, .amended1999⟩, `reformOpening, "cn.preamble.reformOpening", "改革开放"),
    (⟨`paragraph7.sentence4, .amended1999, .amended1999⟩, `improveSocialistInstitutions, "cn.preamble.improveSocialistInstitutions", "完善"),
    (⟨`paragraph7.sentence4, .amended1999, .amended1999⟩, `socialistInstitutions, "cn.preamble.socialistInstitutions", "社会主义的各项制度"),
    (⟨`paragraph7.sentence4, .amended1999, .amended1999⟩, `developSocialistMarketEconomy, "cn.preamble.developSocialistMarketEconomy", "发展"),
    (⟨`paragraph7.sentence4, .amended1999, .amended1999⟩, `marketEconomy, "cn.constitution.art11.socialistMarketEconomy", "社会主义市场经济"),
    (⟨`paragraph7.sentence4, .amended1999, .amended1999⟩, `developSocialistDemocracy, "cn.preamble.developSocialistDemocracy", "发展"),
    (⟨`paragraph7.sentence4, .amended1999, .amended1999⟩, `socialistDemocracy, "cn.preamble.socialistDemocracy", "社会主义民主"),
    (⟨`paragraph7.sentence4, .amended1999, .amended1999⟩, `strengthenSocialistLegalSystem, "cn.preamble.strengthenSocialistLegalSystem", "健全"),
    (⟨`paragraph7.sentence4, .amended1999, .amended1999⟩, `socialistLegalSystem, "cn.preamble.socialistLegalSystem", "社会主义法制"),
    (⟨`paragraph7.sentence4, .amended1999, .amended1999⟩, `realizeSectorModernization, "cn.preamble.realizeSectorModernization", "实现"),
    (⟨`paragraph7.sentence4, .amended1999, .amended1999⟩, `sectorModernization, "cn.preamble.fourSectorModernization", "工业、农业、国防和科学技术的现代化"),
    (⟨`paragraph7.sentence4, .amended1999, .amended1999⟩, `developmentGoal, "cn.preamble.prosperousDemocraticCivilizedGoal", "富强、民主、文明的社会主义国家"),
    (⟨`paragraph7.sentence4, .amended2004, .amended2004⟩, `maintainRegime, "cn.preamble.maintainRegime", "坚持"),
    (⟨`paragraph7.sentence4, .amended2004, .amended2004⟩, `regime, "cn.constitution.peoplesDemocraticDictatorship", "人民民主专政"),
    (⟨`paragraph7.sentence4, .amended2004, .amended2004⟩, `maintainSocialistRoad, "cn.preamble.maintainSocialistRoad", "坚持"),
    (⟨`paragraph7.sentence4, .amended2004, .amended2004⟩, `socialistRoad, "cn.preamble.socialistRoad", "社会主义道路"),
    (⟨`paragraph7.sentence4, .amended2004, .amended2004⟩, `maintainReformOpening, "cn.preamble.maintainReformOpening", "坚持"),
    (⟨`paragraph7.sentence4, .amended2004, .amended2004⟩, `reformOpening, "cn.preamble.reformOpening", "改革开放"),
    (⟨`paragraph7.sentence4, .amended2004, .amended2004⟩, `improveSocialistInstitutions, "cn.preamble.improveSocialistInstitutions", "完善"),
    (⟨`paragraph7.sentence4, .amended2004, .amended2004⟩, `socialistInstitutions, "cn.preamble.socialistInstitutions", "社会主义的各项制度"),
    (⟨`paragraph7.sentence4, .amended2004, .amended2004⟩, `developSocialistMarketEconomy, "cn.preamble.developSocialistMarketEconomy", "发展"),
    (⟨`paragraph7.sentence4, .amended2004, .amended2004⟩, `marketEconomy, "cn.constitution.art11.socialistMarketEconomy", "社会主义市场经济"),
    (⟨`paragraph7.sentence4, .amended2004, .amended2004⟩, `developSocialistDemocracy, "cn.preamble.developSocialistDemocracy", "发展"),
    (⟨`paragraph7.sentence4, .amended2004, .amended2004⟩, `socialistDemocracy, "cn.preamble.socialistDemocracy", "社会主义民主"),
    (⟨`paragraph7.sentence4, .amended2004, .amended2004⟩, `strengthenSocialistLegalSystem, "cn.preamble.strengthenSocialistLegalSystem", "健全"),
    (⟨`paragraph7.sentence4, .amended2004, .amended2004⟩, `socialistLegalSystem, "cn.preamble.socialistLegalSystem", "社会主义法制"),
    (⟨`paragraph7.sentence4, .amended2004, .amended2004⟩, `realizeSectorModernization, "cn.preamble.realizeSectorModernization", "实现"),
    (⟨`paragraph7.sentence4, .amended2004, .amended2004⟩, `sectorModernization, "cn.preamble.fourSectorModernization", "工业、农业、国防和科学技术的现代化"),
    (⟨`paragraph7.sentence4, .amended2004, .amended2004⟩, `promoteThreeCivilizations, "cn.preamble.promoteThreeCivilizations", "推动"),
    (⟨`paragraph7.sentence4, .amended2004, .amended2004⟩, `civilizationsCoordination, "cn.preamble.threeCivilizationsCoordination", "物质文明、政治文明和精神文明协调发展"),
    (⟨`paragraph7.sentence4, .amended2004, .amended2004⟩, `developmentGoal, "cn.preamble.prosperousDemocraticCivilizedGoal", "富强、民主、文明的社会主义国家"),
    (⟨`paragraph7.sentence4, .amended2018, .amended2018⟩, `maintainRegime, "cn.preamble.maintainRegime", "坚持"),
    (⟨`paragraph7.sentence4, .amended2018, .amended2018⟩, `regime, "cn.constitution.peoplesDemocraticDictatorship", "人民民主专政"),
    (⟨`paragraph7.sentence4, .amended2018, .amended2018⟩, `maintainSocialistRoad, "cn.preamble.maintainSocialistRoad", "坚持"),
    (⟨`paragraph7.sentence4, .amended2018, .amended2018⟩, `socialistRoad, "cn.preamble.socialistRoad", "社会主义道路"),
    (⟨`paragraph7.sentence4, .amended2018, .amended2018⟩, `maintainReformOpening, "cn.preamble.maintainReformOpening", "坚持"),
    (⟨`paragraph7.sentence4, .amended2018, .amended2018⟩, `reformOpening, "cn.preamble.reformOpening", "改革开放"),
    (⟨`paragraph7.sentence4, .amended2018, .amended2018⟩, `improveSocialistInstitutions, "cn.preamble.improveSocialistInstitutions", "完善"),
    (⟨`paragraph7.sentence4, .amended2018, .amended2018⟩, `socialistInstitutions, "cn.preamble.socialistInstitutions", "社会主义的各项制度"),
    (⟨`paragraph7.sentence4, .amended2018, .amended2018⟩, `developSocialistMarketEconomy, "cn.preamble.developSocialistMarketEconomy", "发展"),
    (⟨`paragraph7.sentence4, .amended2018, .amended2018⟩, `marketEconomy, "cn.constitution.art11.socialistMarketEconomy", "社会主义市场经济"),
    (⟨`paragraph7.sentence4, .amended2018, .amended2018⟩, `developSocialistDemocracy, "cn.preamble.developSocialistDemocracy", "发展"),
    (⟨`paragraph7.sentence4, .amended2018, .amended2018⟩, `socialistDemocracy, "cn.preamble.socialistDemocracy", "社会主义民主"),
    (⟨`paragraph7.sentence4, .amended2018, .amended2018⟩, `strengthenSocialistRuleOfLaw, "cn.preamble.strengthenSocialistRuleOfLaw", "健全"),
    (⟨`paragraph7.sentence4, .amended2018, .amended2018⟩, `socialistRuleOfLaw, "cn.preamble.socialistRuleOfLaw", "社会主义法治"),
    (⟨`paragraph7.sentence4, .amended2018, .amended2018⟩, `implementNewDevelopmentConcept, "cn.preamble.implementNewDevelopmentConcept", "贯彻"),
    (⟨`paragraph7.sentence4, .amended2018, .amended2018⟩, `newDevelopmentConcept, "cn.preamble.newDevelopmentConcept", "新发展理念"),
    (⟨`paragraph7.sentence4, .amended2018, .amended2018⟩, `realizeSectorModernization, "cn.preamble.realizeSectorModernization", "实现"),
    (⟨`paragraph7.sentence4, .amended2018, .amended2018⟩, `sectorModernization, "cn.preamble.fourSectorModernization", "工业、农业、国防和科学技术的现代化"),
    (⟨`paragraph7.sentence4, .amended2018, .amended2018⟩, `promoteFiveCivilizations, "cn.preamble.promoteFiveCivilizations", "推动"),
    (⟨`paragraph7.sentence4, .amended2018, .amended2018⟩, `civilizationsCoordination, "cn.preamble.fiveCivilizationsCoordination", "物质文明、政治文明、精神文明、社会文明、生态文明协调发展"),
    (⟨`paragraph7.sentence4, .amended2018, .amended2018⟩, `developmentGoal, "cn.preamble.modernPowerGoal", "富强民主文明和谐美丽的社会主义现代化强国"),
    (⟨`paragraph7.sentence4, .amended2018, .amended2018⟩, `realizeNationalRejuvenation, "cn.preamble.realizeNationalRejuvenation", "实现"),
    (⟨`paragraph7.sentence4, .amended2018, .amended2018⟩, `nationalRejuvenation, "cn.preamble.nationalRejuvenation", "中华民族伟大复兴"),
    (⟨`paragraph10.sentence2, .enacted1982, .amended1999⟩, `democraticParties, "cn.preamble.democraticParties", "各民主党派"),
    (⟨`paragraph10.sentence2, .enacted1982, .amended1999⟩, `peoplesGroups, "cn.preamble.peoplesGroups", "各人民团体"),
    (⟨`paragraph10.sentence2, .enacted1982, .amended1999⟩, `unitedFront, "cn.preamble.patrioticUnitedFront", "爱国统一战线"),
    (⟨`paragraph10.sentence2, .amended2004, .amended2004⟩, `democraticParties, "cn.preamble.democraticParties", "各民主党派"),
    (⟨`paragraph10.sentence2, .amended2004, .amended2004⟩, `peoplesGroups, "cn.preamble.peoplesGroups", "各人民团体"),
    (⟨`paragraph10.sentence2, .amended2004, .amended2004⟩, `unitedFront, "cn.preamble.patrioticUnitedFront", "爱国统一战线"),
    (⟨`paragraph10.sentence2, .amended2018, .amended2018⟩, `democraticParties, "cn.preamble.democraticParties", "各民主党派"),
    (⟨`paragraph10.sentence2, .amended2018, .amended2018⟩, `peoplesGroups, "cn.preamble.peoplesGroups", "各人民团体"),
    (⟨`paragraph10.sentence2, .amended2018, .amended2018⟩, `unitedFront, "cn.preamble.patrioticUnitedFront", "爱国统一战线"),
    (⟨`cppccRole, .enacted1982, .amended2018⟩, `broadRepresentation, "cn.preamble.broadRepresentation", "广泛代表性"),
    (⟨`paragraph10.sentence4, .amended1993, .amended2018⟩, `multipartyCooperation, "cn.preamble.multipartyCooperation", "多党合作"),
    (⟨`paragraph10.sentence4, .amended1993, .amended2018⟩, `politicalConsultationSystem, "cn.preamble.politicalConsultationSystem", "政治协商制度"),
    (⟨`paragraph11.sentence2, .enacted1982, .amended2004⟩, `ethnicRelations, "cn.preamble.socialistEthnicRelations", "社会主义民族关系"),
    (⟨`paragraph11.sentence2, .amended2018, .amended2018⟩, `ethnicRelations, "cn.preamble.socialistEthnicRelations", "社会主义民族关系"),
    (⟨`paragraph11.sentence3, .enacted1982, .amended2018⟩, `maintainEthnicUnity, "cn.preamble.maintainEthnicUnity", "维护"),
    (⟨`paragraph11.sentence3, .enacted1982, .amended2018⟩, `ethnicUnity, "cn.preamble.ethnicUnity", "民族团结"),
    (⟨`paragraph11.sentence3, .enacted1982, .amended2018⟩, `opposeMajorEthnicChauvinism, "cn.preamble.opposeMajorEthnicChauvinism", "反对"),
    (⟨`paragraph11.sentence3, .enacted1982, .amended2018⟩, `majorEthnicChauvinism, "cn.preamble.majorEthnicChauvinism", "大民族主义"),
    (⟨`paragraph11.sentence3, .enacted1982, .amended2018⟩, `hanChauvinism, "cn.preamble.hanChauvinism", "大汉族主义"),
    (⟨`paragraph11.sentence3, .enacted1982, .amended2018⟩, `opposeLocalEthnicChauvinism, "cn.preamble.opposeLocalEthnicChauvinism", "反对"),
    (⟨`paragraph11.sentence3, .enacted1982, .amended2018⟩, `localEthnicChauvinism, "cn.preamble.localEthnicChauvinism", "地方民族主义"),
    (⟨`paragraph11.sentence4, .enacted1982, .amended2018⟩, `promoteEthnicCommonProsperity, "cn.preamble.promoteEthnicCommonProsperity", "促进"),
    (⟨`paragraph11.sentence4, .enacted1982, .amended2018⟩, `commonProsperity, "cn.preamble.ethnicCommonProsperity", "全国各民族的共同繁荣"),
    (⟨`paragraph12.sentence3, .enacted1982, .amended2004⟩, `maintainIndependentForeignPolicy, "cn.preamble.maintainIndependentForeignPolicy", "坚持"),
    (⟨`paragraph12.sentence3, .enacted1982, .amended2004⟩, `independentForeignPolicy, "cn.preamble.independentForeignPolicy", "独立自主的对外政策"),
    (⟨`paragraph12.sentence3, .enacted1982, .amended2004⟩, `maintainFivePrinciples, "cn.preamble.maintainFivePrinciples", "坚持"),
    (⟨`paragraph12.sentence3, .enacted1982, .amended2004⟩, `peacefulCoexistence, "cn.preamble.fivePrinciplesPeacefulCoexistence", "互相尊重主权和领土完整、互不侵犯、互不干涉内政、平等互利、和平共处的五项原则"),
    (⟨`paragraph12.sentence3, .enacted1982, .amended2004⟩, `developForeignRelationsExchange, "cn.preamble.developForeignRelationsExchange", "发展"),
    (⟨`paragraph12.sentence3, .enacted1982, .amended2004⟩, `opposeImperialismHegemonyColonialism, "cn.preamble.opposeImperialismHegemonyColonialism", "反对"),
    (⟨`paragraph12.sentence3, .enacted1982, .amended2004⟩, `strengthenInternationalSolidarity, "cn.preamble.strengthenInternationalSolidarity", "加强"),
    (⟨`paragraph12.sentence3, .enacted1982, .amended2004⟩, `internationalSolidarity, "cn.preamble.internationalSolidarity", "同世界各国人民的团结"),
    (⟨`paragraph12.sentence3, .enacted1982, .amended2004⟩, `supportSelfDeterminationStruggle, "cn.preamble.supportSelfDeterminationStruggle", "支持"),
    (⟨`paragraph12.sentence3, .amended2018, .amended2018⟩, `maintainIndependentForeignPolicy, "cn.preamble.maintainIndependentForeignPolicy", "坚持"),
    (⟨`paragraph12.sentence3, .amended2018, .amended2018⟩, `independentForeignPolicy, "cn.preamble.independentForeignPolicy", "独立自主的对外政策"),
    (⟨`paragraph12.sentence3, .amended2018, .amended2018⟩, `maintainFivePrinciples, "cn.preamble.maintainFivePrinciples", "坚持"),
    (⟨`paragraph12.sentence3, .amended2018, .amended2018⟩, `peacefulCoexistence, "cn.preamble.fivePrinciplesPeacefulCoexistence", "互相尊重主权和领土完整、互不侵犯、互不干涉内政、平等互利、和平共处的五项原则"),
    (⟨`paragraph12.sentence3, .amended2018, .amended2018⟩, `maintainPeacefulDevelopmentRoad, "cn.preamble.maintainPeacefulDevelopmentRoad", "坚持"),
    (⟨`paragraph12.sentence3, .amended2018, .amended2018⟩, `peacefulDevelopmentRoad, "cn.preamble.peacefulDevelopmentRoad", "和平发展道路"),
    (⟨`paragraph12.sentence3, .amended2018, .amended2018⟩, `maintainMutualBenefitOpening, "cn.preamble.maintainMutualBenefitOpening", "坚持"),
    (⟨`paragraph12.sentence3, .amended2018, .amended2018⟩, `mutualBenefitOpening, "cn.preamble.mutualBenefitOpening", "互利共赢开放战略"),
    (⟨`paragraph12.sentence3, .amended2018, .amended2018⟩, `developForeignRelationsExchange, "cn.preamble.developForeignRelationsExchange", "发展"),
    (⟨`paragraph12.sentence3, .amended2018, .amended2018⟩, `promoteSharedFutureCommunity, "cn.preamble.promoteSharedFutureCommunity", "推动"),
    (⟨`paragraph12.sentence3, .amended2018, .amended2018⟩, `humanCommunity, "cn.preamble.buildingSharedFutureCommunity", "构建人类命运共同体"),
    (⟨`paragraph12.sentence3, .amended2018, .amended2018⟩, `opposeImperialismHegemonyColonialism, "cn.preamble.opposeImperialismHegemonyColonialism", "反对"),
    (⟨`paragraph12.sentence3, .amended2018, .amended2018⟩, `strengthenInternationalSolidarity, "cn.preamble.strengthenInternationalSolidarity", "加强"),
    (⟨`paragraph12.sentence3, .amended2018, .amended2018⟩, `internationalSolidarity, "cn.preamble.internationalSolidarity", "同世界各国人民的团结"),
    (⟨`paragraph12.sentence3, .amended2018, .amended2018⟩, `supportSelfDeterminationStruggle, "cn.preamble.supportSelfDeterminationStruggle", "支持"),
    (⟨`paragraph4.sentence1, .enacted1982, .amended2018⟩, `sunYatSen, "cn.preamble.sunYatSen", "孙中山先生"),
    (⟨`paragraph4.sentence1, .enacted1982, .amended2018⟩, `leadRevolution, "cn.preamble.leadXinhaiRevolution", "领导"),
    (⟨`paragraph4.sentence1, .enacted1982, .amended2018⟩, `xinhaiRevolution, "cn.preamble.xinhaiRevolution", "辛亥革命"),
    (⟨`paragraph4.sentence1, .enacted1982, .amended2018⟩, `abolishEmperorSystem, "cn.preamble.abolishFeudalImperialSystem", "废除"),
    (⟨`paragraph4.sentence1, .enacted1982, .amended2018⟩, `imperialSystem, "cn.preamble.feudalImperialSystem", "封建帝制"),
    (⟨`paragraph4.sentence1, .enacted1982, .amended2018⟩, `establishRepublic, "cn.preamble.establishRepublicOfChina", "创立"),
    (⟨`paragraph4.sentence1, .enacted1982, .amended2018⟩, `republic, "cn.preamble.republicOfChina", "中华民国"),
    (⟨`paragraph5.sentence1, .enacted1982, .amended2018⟩, `maoZedong, "cn.preamble.maoZedong", "毛泽东主席"),
    (⟨`paragraph5.sentence1, .enacted1982, .amended2018⟩, `leadershipRole, "cn.preamble.leadershipRole", "为"),
    (⟨`paragraph5.sentence1, .enacted1982, .amended2018⟩, `leader, "cn.preamble.leaderRole", "领袖"),
    (⟨`paragraph5.sentence1, .enacted1982, .amended2018⟩, `leadPeoples, "cn.preamble.leadChineseEthnicPeoples", "领导"),
    (⟨`paragraph5.sentence1, .enacted1982, .amended2018⟩, `overthrowRule, "cn.preamble.overthrowImperialistFeudalBureaucraticRule", "推翻"),
    (⟨`paragraph5.sentence1, .enacted1982, .amended2018⟩, `overthrownRule, "cn.preamble.imperialistFeudalBureaucraticRule", "帝国主义、封建主义和官僚资本主义的统治"),
    (⟨`paragraph5.sentence1, .enacted1982, .amended2018⟩, `obtainVictory, "cn.preamble.obtainNewDemocraticVictory", "取得"),
    (⟨`paragraph5.sentence1, .enacted1982, .amended2018⟩, `victory, "cn.preamble.newDemocraticVictory", "新民主主义革命的伟大胜利"),
    (⟨`paragraph5.sentence1, .enacted1982, .amended2018⟩, `establishPRC, "cn.preamble.establishPRC", "建立"),
    (⟨`paragraph6.sentence1, .enacted1982, .amended2018⟩, `realizeTransition, "cn.preamble.realizeNewDemocraticSocialistTransition", "实现"),
    (⟨`paragraph6.sentence1, .enacted1982, .amended2018⟩, `transition, "cn.preamble.newDemocraticSocialistTransition", "由新民主主义到社会主义的过渡"),
    (⟨`paragraph6.sentence2, .enacted1982, .amended2018⟩, `socialistTransformation, "cn.preamble.socialistTransformationPrivateProductionMeans", "生产资料私有制的社会主义改造"),
    (⟨`paragraph6.sentence2, .enacted1982, .amended2018⟩, `completeTransformation, "cn.preamble.completeSocialistTransformation", "完成"),
    (⟨`paragraph6.sentence2, .enacted1982, .amended2018⟩, `exploitationSystem, "cn.preamble.personExploitingPersonSystem", "人剥削人的制度"),
    (⟨`paragraph6.sentence2, .enacted1982, .amended2018⟩, `abolishExploitation, "cn.preamble.abolishPersonExploitationSystem", "消灭"),
    (⟨`paragraph6.sentence2, .enacted1982, .amended2018⟩, `socialistSystem, "cn.constitution.socialistSystem", "社会主义制度"),
    (⟨`paragraph6.sentence2, .enacted1982, .amended2018⟩, `establishSystem, "cn.preamble.establishSocialistSystem", "确立"),
    (⟨`paragraph6.sentence3, .enacted1982, .amended2018⟩, `proletarianDictatorship, "cn.preamble.proletarianDictatorship", "无产阶级专政"),
    (⟨`plaHistory, .enacted1982, .amended2018⟩, `defeatAggression, "cn.preamble.defeatImperialistHegemonistAggression", "战胜"),
    (⟨`plaHistory, .enacted1982, .amended2018⟩, `maintainIndependenceSecurity, "cn.preamble.maintainNationalIndependenceSecurity", "维护"),
    (⟨`plaHistory, .enacted1982, .amended2018⟩, `independenceSecurity, "cn.preamble.nationalIndependenceSecurity", "国家的独立和安全"),
    (⟨`plaHistory, .enacted1982, .amended2018⟩, `strengthenDefense, "cn.preamble.strengthenDefense", "增强"),
    (⟨`plaHistory, .enacted1982, .amended2018⟩, `defense, "cn.preamble.nationalDefense", "国防"),
    (⟨`paragraph6.sentence5, .enacted1982, .amended2018⟩, `industrialSystem, "cn.preamble.independentSocialistIndustrialSystem", "独立的、比较完整的社会主义工业体系"),
    (⟨`paragraph6.sentence5, .enacted1982, .amended2018⟩, `formIndustrialSystem, "cn.preamble.formIndustrialSystem", "形成"),
    (⟨`paragraph6.sentence5, .enacted1982, .amended2018⟩, `agriculture, "cn.preamble.agriculturalProduction", "农业生产"),
    (⟨`paragraph6.sentence5, .enacted1982, .amended2018⟩, `improveAgriculture, "cn.preamble.improveAgriculturalProduction", "提高"),
    (⟨`paragraph6.sentence6, .enacted1982, .amended2018⟩, `ideologicalEducation, "cn.preamble.socialistIdeologicalEducation", "社会主义思想教育"),
    (⟨`paragraph6.sentence6, .enacted1982, .amended2018⟩, `achieveEducationEffect, "cn.preamble.achieveSocialistIdeologicalEducationEffect", "取得"),
    (⟨`paragraph7.sentence3, .enacted1982, .amended1988⟩, `partyLeadership, "cn.preamble.partyLeadership", "领导"),
    (⟨`paragraph7.sentence4, .amended1993, .amended1993⟩, `partyLeadership, "cn.preamble.partyLeadership", "领导"),
    (⟨`paragraph7.sentence4, .amended1999, .amended1999⟩, `partyLeadership, "cn.preamble.partyLeadership", "领导"),
    (⟨`paragraph7.sentence4, .amended2004, .amended2004⟩, `partyLeadership, "cn.preamble.partyLeadership", "领导"),
    (⟨`paragraph7.sentence4, .amended2018, .amended2018⟩, `partyLeadership, "cn.preamble.partyLeadership", "领导"),
    (⟨`paragraph7.sentence3, .enacted1982, .amended1988⟩, `selfReliance, "cn.preamble.selfReliance", "自力更生"),
    (⟨`paragraph7.sentence3, .enacted1982, .amended1988⟩, `hardWork, "cn.preamble.hardWork", "艰苦奋斗"),
    (⟨`paragraph7.sentence4, .amended1993, .amended1993⟩, `selfReliance, "cn.preamble.selfReliance", "自力更生"),
    (⟨`paragraph7.sentence4, .amended1993, .amended1993⟩, `hardWork, "cn.preamble.hardWork", "艰苦奋斗"),
    (⟨`paragraph7.sentence4, .amended1999, .amended1999⟩, `selfReliance, "cn.preamble.selfReliance", "自力更生"),
    (⟨`paragraph7.sentence4, .amended1999, .amended1999⟩, `hardWork, "cn.preamble.hardWork", "艰苦奋斗"),
    (⟨`paragraph7.sentence4, .amended2004, .amended2004⟩, `selfReliance, "cn.preamble.selfReliance", "自力更生"),
    (⟨`paragraph7.sentence4, .amended2004, .amended2004⟩, `hardWork, "cn.preamble.hardWork", "艰苦奋斗"),
    (⟨`paragraph7.sentence4, .amended2018, .amended2018⟩, `selfReliance, "cn.preamble.selfReliance", "自力更生"),
    (⟨`paragraph7.sentence4, .amended2018, .amended2018⟩, `hardWork, "cn.preamble.hardWork", "艰苦奋斗"),
    (⟨`paragraph10.sentence2, .enacted1982, .amended1999⟩, `formFront, "cn.preamble.formPatrioticUnitedFront", "结成"),
    (⟨`paragraph10.sentence2, .amended2004, .amended2004⟩, `formFront, "cn.preamble.formPatrioticUnitedFront", "结成"),
    (⟨`paragraph10.sentence2, .amended2018, .amended2018⟩, `formFront, "cn.preamble.formPatrioticUnitedFront", "结成"),
    (⟨`paragraph10.sentence2, .enacted1982, .amended1999⟩, `participateFront, "cn.preamble.participatePatrioticUnitedFront", "参加"),
    (⟨`paragraph10.sentence2, .amended2004, .amended2004⟩, `participateFront, "cn.preamble.participatePatrioticUnitedFront", "参加"),
    (⟨`paragraph10.sentence2, .amended2018, .amended2018⟩, `participateFront, "cn.preamble.participatePatrioticUnitedFront", "参加"),
    (⟨`paragraph10.sentence2, .enacted1982, .amended1999⟩, `consolidateFront, "cn.preamble.consolidatePatrioticUnitedFront", "巩固"),
    (⟨`paragraph10.sentence2, .amended2004, .amended2004⟩, `consolidateFront, "cn.preamble.consolidatePatrioticUnitedFront", "巩固"),
    (⟨`paragraph10.sentence2, .amended2018, .amended2018⟩, `consolidateFront, "cn.preamble.consolidatePatrioticUnitedFront", "巩固"),
    (⟨`paragraph10.sentence2, .enacted1982, .amended1999⟩, `developFront, "cn.preamble.developPatrioticUnitedFront", "发展"),
    (⟨`paragraph10.sentence2, .amended2004, .amended2004⟩, `developFront, "cn.preamble.developPatrioticUnitedFront", "发展"),
    (⟨`paragraph10.sentence2, .amended2018, .amended2018⟩, `developFront, "cn.preamble.developPatrioticUnitedFront", "发展"),
    (⟨`paragraph11.sentence2, .amended2018, .amended2018⟩, `establishEthnicRelations, "cn.preamble.establishSocialistEthnicRelations", "确立"),
    (⟨`paragraph11.sentence2, .amended2018, .amended2018⟩, `strengthenEthnicRelations, "cn.preamble.strengthenSocialistEthnicRelations", "加强"),
    (⟨`paragraph10.sentence2, .enacted1982, .amended1999⟩, `referredFront, "cn.preamble.patrioticUnitedFront", "这个统一战线"),
    (⟨`paragraph10.sentence2, .amended2004, .amended2004⟩, `referredFront, "cn.preamble.patrioticUnitedFront", "这个统一战线"),
    (⟨`paragraph10.sentence2, .amended2018, .amended2018⟩, `referredFront, "cn.preamble.patrioticUnitedFront", "这个统一战线")]
  let mut count := 0
  for (variant, field, identity, spelling) in rows do
    if variant.active e then
      let name := variant.owner
      let selected ← (db.atEdition (bodyKey name) e).toOption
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
  let rows : List (ExpectedVariant × Lean.Name × String × Option ObjectId × Option CnLaw.Syntax.SourceAtomicMeaning) := [(⟨`paragraph1.sentence2, .enacted1982, .amended2018⟩, `ethnicPeoples, "中国各族人民", some ⟨"cn.preamble.chineseEthnicPeoples"⟩, none),
    (⟨`paragraph1.sentence2, .enacted1982, .amended2018⟩, `createCulture, "创造", some ⟨"cn.preamble.createChineseCulture"⟩, none),
    (⟨`paragraph1.sentence2, .enacted1982, .amended2018⟩, `culture, "光辉灿烂的文化", some ⟨"cn.preamble.chineseCulture"⟩, none),
    (⟨`paragraph1.sentence2, .enacted1982, .amended2018⟩, `possessTradition, "具有", some ⟨"cn.preamble.possessRevolutionaryTradition"⟩, none),
    (⟨`paragraph1.sentence2, .enacted1982, .amended2018⟩, `tradition, "光荣的革命传统", some ⟨"cn.preamble.revolutionaryTradition"⟩, none),
    (⟨`paragraph2.sentence1, .enacted1982, .amended1999⟩, `yearUnit, "年", none, some (.quantityUnit .calendarYear)),
    (⟨`paragraph2.sentence1, .amended2004, .amended2004⟩, `yearUnit, "年", none, some (.quantityUnit .calendarYear)),
    (⟨`paragraph2.sentence1, .amended2018, .amended2018⟩, `yearUnit, "年", none, some (.quantityUnit .calendarYear)),
    (⟨`paragraph2.sentence2, .enacted1982, .amended2018⟩, `chinesePeople, "中国人民", some ⟨"cn.preamble.chinesePeople"⟩, none),
    (⟨`paragraph2.sentence2, .enacted1982, .amended2018⟩, `struggleGoals, "为国家独立、民族解放和民主自由", some ⟨"cn.preamble.independenceLiberationFreedomGoals"⟩, none),
    (⟨`paragraph2.sentence2, .enacted1982, .amended2018⟩, `conductStruggle, "进行", some ⟨"cn.preamble.conductHistoricLiberationStruggle"⟩, none),
    (⟨`paragraph2.sentence2, .enacted1982, .amended2018⟩, `historicStruggle, "前仆后继的英勇奋斗", some ⟨"cn.preamble.historicLiberationStruggle"⟩, none),
    (⟨`paragraph3.sentence1, .enacted1982, .amended2018⟩, `undergoChange, "发生", some ⟨"cn.preamble.undergoTwentiethCenturyChange"⟩, none),
    (⟨`paragraph3.sentence1, .enacted1982, .amended2018⟩, `historicalChange, "历史变革", some ⟨"cn.preamble.twentiethCenturyHistoricalChange"⟩, none),
    (⟨`paragraph4.sentence1, .enacted1982, .amended2018⟩, `yearNumber, "一九一一年", none, some (.quantityMagnitude 1911)),
    (⟨`paragraph4.sentence2, .enacted1982, .amended2018⟩, `chinesePeople, "中国人民", some ⟨"cn.preamble.chinesePeople"⟩, none),
    (⟨`paragraph4.sentence2, .enacted1982, .amended2018⟩, `opposeOldRule, "反对", some ⟨"cn.preamble.opposeImperialismFeudalism"⟩, none),
    (⟨`paragraph4.sentence2, .enacted1982, .amended2018⟩, `imperialism, "帝国主义", some ⟨"cn.preamble.imperialism"⟩, none),
    (⟨`paragraph4.sentence2, .enacted1982, .amended2018⟩, `feudalism, "封建主义", some ⟨"cn.preamble.feudalism"⟩, none),
    (⟨`paragraph4.sentence2, .enacted1982, .amended2018⟩, `historicTask, "历史任务", some ⟨"cn.preamble.antiImperialistFeudalHistoricTask"⟩, none),
    (⟨`paragraph4.sentence2, .enacted1982, .amended2018⟩, `completeTask, "完成", some ⟨"cn.preamble.completeHistoricTask"⟩, none),
    (⟨`paragraph5.sentence1, .enacted1982, .amended2018⟩, `yearNumber, "一九四九年", none, some (.quantityMagnitude 1949)),
    (⟨`paragraph5.sentence1, .enacted1982, .amended2018⟩, `ethnicPeoples, "中国各族人民", some ⟨"cn.preamble.chineseEthnicPeoples"⟩, none),
    (⟨`paragraph5.sentence1, .enacted1982, .amended2018⟩, `state, "中华人民共和国", some ⟨"cn-prc"⟩, none),
    (⟨`paragraph5.sentence2, .enacted1982, .amended2018⟩, `chinesePeople, "中国人民", some ⟨"cn.preamble.chinesePeople"⟩, none),
    (⟨`paragraph5.sentence2, .enacted1982, .amended2018⟩, `acquirePower, "掌握", some ⟨"cn.preamble.acquireStatePower"⟩, none),
    (⟨`paragraph5.sentence2, .enacted1982, .amended2018⟩, `statePower, "国家的权力", some ⟨"cn.preamble.statePower"⟩, none),
    (⟨`paragraph5.sentence2, .enacted1982, .amended2018⟩, `becomeMaster, "成为", some ⟨"cn.preamble.becomeMasterOfState"⟩, none),
    (⟨`paragraph5.sentence2, .enacted1982, .amended2018⟩, `stateMaster, "国家的主人", some ⟨"cn.preamble.masterOfState"⟩, none),
    (⟨`paragraph6.sentence3, .enacted1982, .amended2018⟩, `workers, "工人阶级", some ⟨"cn.constitution.workerClass"⟩, none),
    (⟨`paragraph6.sentence3, .enacted1982, .amended2018⟩, `workerLeadership, "领导", some ⟨"cn.relation.workingClassLeadership"⟩, none),
    (⟨`paragraph6.sentence3, .enacted1982, .amended2018⟩, `alliance, "工农联盟", some ⟨"cn.constitution.workerPeasantAlliance"⟩, none),
    (⟨`paragraph6.sentence3, .enacted1982, .amended2018⟩, `foundation, "基础", some ⟨"cn.relation.stateNatureFoundation"⟩, none),
    (⟨`paragraph6.sentence3, .enacted1982, .amended2018⟩, `obtainDevelopment, "得到", some ⟨"cn.preamble.obtainRegimeConsolidationDevelopment"⟩, none),
    (⟨`paragraph6.sentence3, .enacted1982, .amended2018⟩, `consolidation, "巩固", some ⟨"cn.preamble.regimeConsolidation"⟩, none),
    (⟨`paragraph6.sentence3, .enacted1982, .amended2018⟩, `development, "发展", some ⟨"cn.preamble.regimeDevelopment"⟩, none),
    (⟨`plaHistory, .enacted1982, .amended2018⟩, `chinesePeople, "中国人民", some ⟨"cn.preamble.chinesePeople"⟩, none),
    (⟨`plaHistory, .enacted1982, .amended2018⟩, `aggression, "帝国主义、霸权主义的侵略", some ⟨"cn.preamble.imperialistHegemonistAggression"⟩, none),
    (⟨`plaHistory, .enacted1982, .amended2018⟩, `disruption, "破坏", some ⟨"cn.preamble.imperialistHegemonistDisruption"⟩, none),
    (⟨`plaHistory, .enacted1982, .amended2018⟩, `armedProvocation, "武装挑衅", some ⟨"cn.preamble.armedProvocation"⟩, none),
    (⟨`paragraph6.sentence5, .enacted1982, .amended2018⟩, `economicConstruction, "经济建设", some ⟨"cn.preamble.economicConstruction"⟩, none),
    (⟨`paragraph6.sentence5, .enacted1982, .amended2018⟩, `achieveResult, "取得", some ⟨"cn.preamble.achieveEconomicConstructionResults"⟩, none),
    (⟨`paragraph6.sentence5, .enacted1982, .amended2018⟩, `results, "重大的成就", some ⟨"cn.preamble.economicConstructionResults"⟩, none),
    (⟨`paragraph6.sentence6, .enacted1982, .amended2018⟩, `educationScienceCulture, "教育、科学、文化等事业", some ⟨"cn.preamble.educationScienceCultureUndertakings"⟩, none),
    (⟨`paragraph6.sentence6, .enacted1982, .amended2018⟩, `experienceDevelopment, "有", some ⟨"cn.preamble.experienceEducationScienceCultureDevelopment"⟩, none),
    (⟨`paragraph6.sentence6, .enacted1982, .amended2018⟩, `development, "很大的发展", some ⟨"cn.preamble.educationScienceCultureDevelopment"⟩, none),
    (⟨`paragraph6.sentence6, .enacted1982, .amended2018⟩, `outcome, "明显的成效", some ⟨"cn.preamble.socialistIdeologicalEducationOutcome"⟩, none),
    (⟨`paragraph6.sentence7, .enacted1982, .amended2018⟩, `peopleLivingConditions, "广大人民的生活", some ⟨"cn.preamble.peoplesLivingConditions"⟩, none),
    (⟨`paragraph6.sentence7, .enacted1982, .amended2018⟩, `experienceImprovement, "有", some ⟨"cn.preamble.experienceLivingConditionsImprovement"⟩, none),
    (⟨`paragraph6.sentence7, .enacted1982, .amended2018⟩, `improvement, "较大的改善", some ⟨"cn.preamble.livingConditionsImprovement"⟩, none),
    (⟨`paragraph7.sentence1, .enacted1982, .amended1993⟩, `victory, "中国新民主主义革命的胜利", some ⟨"cn.preamble.newDemocraticVictory"⟩, none),
    (⟨`paragraph7.sentence1, .enacted1982, .amended1993⟩, `socialistAchievements, "社会主义事业的成就", some ⟨"cn.preamble.socialistUndertakingsAchievements"⟩, none),
    (⟨`paragraph7.sentence1, .enacted1982, .amended1993⟩, `leadPeoples, "领导", some ⟨"cn.preamble.leadChineseEthnicPeoples"⟩, none),
    (⟨`paragraph7.sentence1, .enacted1982, .amended1993⟩, `ethnicPeoples, "中国各族人民", some ⟨"cn.preamble.chineseEthnicPeoples"⟩, none),
    (⟨`paragraph7.sentence1, .enacted1982, .amended1993⟩, `persistTruth, "坚持", some ⟨"cn.preamble.persistTruth"⟩, none),
    (⟨`paragraph7.sentence1, .enacted1982, .amended1993⟩, `truth, "真理", some ⟨"cn.preamble.truthInHistoricalNarrative"⟩, none),
    (⟨`paragraph7.sentence1, .enacted1982, .amended1993⟩, `correctErrors, "修正", some ⟨"cn.preamble.correctErrors"⟩, none),
    (⟨`paragraph7.sentence1, .enacted1982, .amended1993⟩, `errors, "错误", some ⟨"cn.preamble.errorsInHistoricalNarrative"⟩, none),
    (⟨`paragraph7.sentence1, .enacted1982, .amended1993⟩, `overcomeDifficulties, "战胜", some ⟨"cn.preamble.overcomeDifficulties"⟩, none),
    (⟨`paragraph7.sentence1, .enacted1982, .amended1993⟩, `difficulties, "许多艰难险阻", some ⟨"cn.preamble.historicDifficulties"⟩, none),
    (⟨`paragraph7.sentence1, .enacted1982, .amended1993⟩, `achieve, "取得", some ⟨"cn.preamble.achieveHistoricVictoryAndResults"⟩, none),
    (⟨`paragraph7.sentence1, .amended1999, .amended2018⟩, `victory, "中国新民主主义革命的胜利", some ⟨"cn.preamble.newDemocraticVictory"⟩, none),
    (⟨`paragraph7.sentence1, .amended1999, .amended2018⟩, `socialistAchievements, "社会主义事业的成就", some ⟨"cn.preamble.socialistUndertakingsAchievements"⟩, none),
    (⟨`paragraph7.sentence1, .amended1999, .amended2018⟩, `leadPeoples, "领导", some ⟨"cn.preamble.leadChineseEthnicPeoples"⟩, none),
    (⟨`paragraph7.sentence1, .amended1999, .amended2018⟩, `ethnicPeoples, "中国各族人民", some ⟨"cn.preamble.chineseEthnicPeoples"⟩, none),
    (⟨`paragraph7.sentence1, .amended1999, .amended2018⟩, `persistTruth, "坚持", some ⟨"cn.preamble.persistTruth"⟩, none),
    (⟨`paragraph7.sentence1, .amended1999, .amended2018⟩, `truth, "真理", some ⟨"cn.preamble.truthInHistoricalNarrative"⟩, none),
    (⟨`paragraph7.sentence1, .amended1999, .amended2018⟩, `correctErrors, "修正", some ⟨"cn.preamble.correctErrors"⟩, none),
    (⟨`paragraph7.sentence1, .amended1999, .amended2018⟩, `errors, "错误", some ⟨"cn.preamble.errorsInHistoricalNarrative"⟩, none),
    (⟨`paragraph7.sentence1, .amended1999, .amended2018⟩, `overcomeDifficulties, "战胜", some ⟨"cn.preamble.overcomeDifficulties"⟩, none),
    (⟨`paragraph7.sentence1, .amended1999, .amended2018⟩, `difficulties, "许多艰难险阻", some ⟨"cn.preamble.historicDifficulties"⟩, none),
    (⟨`paragraph7.sentence1, .amended1999, .amended2018⟩, `achieve, "取得", some ⟨"cn.preamble.achieveHistoricVictoryAndResults"⟩, none),
    (⟨`paragraph7.sentence2, .enacted1982, .amended1988⟩, `state, "国家", some ⟨"cn-prc"⟩, none),
    (⟨`paragraph7.sentence2, .enacted1982, .amended1988⟩, `fundamentalTask, "任务", some ⟨"cn.preamble.nationalFundamentalTask"⟩, none),
    (⟨`paragraph7.sentence2, .enacted1982, .amended1988⟩, `concentrateEffort, "集中", some ⟨"cn.preamble.concentrateModernizationEfforts"⟩, none),
    (⟨`paragraph7.sentence2, .enacted1982, .amended1988⟩, `effort, "力量", some ⟨"cn.preamble.modernizationEffort"⟩, none),
    (⟨`paragraph7.sentence2, .amended1993, .amended1993⟩, `state, "我国", some ⟨"cn-prc"⟩, none),
    (⟨`paragraph7.sentence2, .amended1993, .amended1993⟩, `beInInitialStage, "处于", some ⟨"cn.preamble.beInInitialStage"⟩, none),
    (⟨`paragraph7.sentence2, .amended1999, .amended2018⟩, `state, "我国", some ⟨"cn-prc"⟩, none),
    (⟨`paragraph7.sentence2, .amended1999, .amended2018⟩, `beInInitialStage, "处于", some ⟨"cn.preamble.beInInitialStage"⟩, none),
    (⟨`paragraph7.sentence3, .enacted1982, .amended1988⟩, `ethnicPeoples, "中国各族人民", some ⟨"cn.preamble.chineseEthnicPeoples"⟩, none),
    (⟨`paragraph7.sentence3, .enacted1982, .amended1988⟩, `state, "我国", some ⟨"cn-prc"⟩, none),
    (⟨`paragraph7.sentence3, .enacted1982, .amended1988⟩, `constructGoal, "建设", some ⟨"cn.preamble.constructSocialistDevelopmentGoal"⟩, none),
    (⟨`paragraph7.sentence3, .enacted1982, .amended1988⟩, `becomeGoal, "成为", some ⟨"cn.preamble.becomeSocialistDevelopmentGoal"⟩, none),
    (⟨`paragraph7.sentence3, .amended1993, .amended1993⟩, `state, "国家", some ⟨"cn-prc"⟩, none),
    (⟨`paragraph7.sentence3, .amended1993, .amended1993⟩, `fundamentalTask, "任务", some ⟨"cn.preamble.nationalFundamentalTask"⟩, none),
    (⟨`paragraph7.sentence3, .amended1993, .amended1993⟩, `concentrateEffort, "集中", some ⟨"cn.preamble.concentrateModernizationEfforts"⟩, none),
    (⟨`paragraph7.sentence3, .amended1993, .amended1993⟩, `effort, "力量", some ⟨"cn.preamble.modernizationEffort"⟩, none),
    (⟨`paragraph7.sentence3, .amended1999, .amended1999⟩, `state, "国家", some ⟨"cn-prc"⟩, none),
    (⟨`paragraph7.sentence3, .amended1999, .amended1999⟩, `fundamentalTask, "任务", some ⟨"cn.preamble.nationalFundamentalTask"⟩, none),
    (⟨`paragraph7.sentence3, .amended1999, .amended1999⟩, `concentrateEffort, "集中", some ⟨"cn.preamble.concentrateModernizationEfforts"⟩, none),
    (⟨`paragraph7.sentence3, .amended1999, .amended1999⟩, `effort, "力量", some ⟨"cn.preamble.modernizationEffort"⟩, none),
    (⟨`paragraph7.sentence3, .amended2004, .amended2018⟩, `state, "国家", some ⟨"cn-prc"⟩, none),
    (⟨`paragraph7.sentence3, .amended2004, .amended2018⟩, `fundamentalTask, "任务", some ⟨"cn.preamble.nationalFundamentalTask"⟩, none),
    (⟨`paragraph7.sentence3, .amended2004, .amended2018⟩, `concentrateEffort, "集中", some ⟨"cn.preamble.concentrateModernizationEfforts"⟩, none),
    (⟨`paragraph7.sentence3, .amended2004, .amended2018⟩, `effort, "力量", some ⟨"cn.preamble.modernizationEffort"⟩, none),
    (⟨`paragraph7.sentence4, .amended1993, .amended1993⟩, `ethnicPeoples, "中国各族人民", some ⟨"cn.preamble.chineseEthnicPeoples"⟩, none),
    (⟨`paragraph7.sentence4, .amended1993, .amended1993⟩, `state, "我国", some ⟨"cn-prc"⟩, none),
    (⟨`paragraph7.sentence4, .amended1993, .amended1993⟩, `constructGoal, "建设", some ⟨"cn.preamble.constructSocialistDevelopmentGoal"⟩, none),
    (⟨`paragraph7.sentence4, .amended1993, .amended1993⟩, `becomeGoal, "成为", some ⟨"cn.preamble.becomeSocialistDevelopmentGoal"⟩, none),
    (⟨`paragraph7.sentence4, .amended1999, .amended1999⟩, `ethnicPeoples, "中国各族人民", some ⟨"cn.preamble.chineseEthnicPeoples"⟩, none),
    (⟨`paragraph7.sentence4, .amended1999, .amended1999⟩, `state, "我国", some ⟨"cn-prc"⟩, none),
    (⟨`paragraph7.sentence4, .amended1999, .amended1999⟩, `constructGoal, "建设", some ⟨"cn.preamble.constructSocialistDevelopmentGoal"⟩, none),
    (⟨`paragraph7.sentence4, .amended1999, .amended1999⟩, `becomeGoal, "成为", some ⟨"cn.preamble.becomeSocialistDevelopmentGoal"⟩, none),
    (⟨`paragraph7.sentence4, .amended2004, .amended2004⟩, `ethnicPeoples, "中国各族人民", some ⟨"cn.preamble.chineseEthnicPeoples"⟩, none),
    (⟨`paragraph7.sentence4, .amended2004, .amended2004⟩, `state, "我国", some ⟨"cn-prc"⟩, none),
    (⟨`paragraph7.sentence4, .amended2004, .amended2004⟩, `constructGoal, "建设", some ⟨"cn.preamble.constructSocialistDevelopmentGoal"⟩, none),
    (⟨`paragraph7.sentence4, .amended2004, .amended2004⟩, `becomeGoal, "成为", some ⟨"cn.preamble.becomeSocialistDevelopmentGoal"⟩, none),
    (⟨`paragraph7.sentence4, .amended2018, .amended2018⟩, `ethnicPeoples, "中国各族人民", some ⟨"cn.preamble.chineseEthnicPeoples"⟩, none),
    (⟨`paragraph7.sentence4, .amended2018, .amended2018⟩, `state, "我国", some ⟨"cn-prc"⟩, none),
    (⟨`paragraph7.sentence4, .amended2018, .amended2018⟩, `constructGoal, "建设", some ⟨"cn.preamble.constructSocialistDevelopmentGoal"⟩, none),
    (⟨`paragraph7.sentence4, .amended2018, .amended2018⟩, `becomeGoal, "成为", some ⟨"cn.preamble.becomeSocialistDevelopmentGoal"⟩, none),
    (⟨`paragraph8.sentence1, .enacted1982, .amended2018⟩, `state, "我国", some ⟨"cn-prc"⟩, none),
    (⟨`paragraph8.sentence1, .enacted1982, .amended2018⟩, `exploitingClass, "剥削阶级", some ⟨"cn.preamble.exploitingClass"⟩, none),
    (⟨`paragraph8.sentence1, .enacted1982, .amended2018⟩, `eliminateClass, "消灭", some ⟨"cn.preamble.eliminateExploitingClassAsClass"⟩, none),
    (⟨`paragraph8.sentence1, .enacted1982, .amended2018⟩, `classStruggle, "阶级斗争", some ⟨"cn.preamble.classStruggle"⟩, none),
    (⟨`paragraph8.sentence1, .enacted1982, .amended2018⟩, `persistClassStruggle, "存在", some ⟨"cn.preamble.persistClassStruggle"⟩, none),
    (⟨`literalStruggleDuty, .enacted1982, .amended2018⟩, `chinesePeople, "中国人民", some ⟨"cn.preamble.chinesePeople"⟩, none),
    (⟨`literalStruggleDuty, .enacted1982, .amended2018⟩, `hostility, "敌视", some ⟨"cn.preamble.hostilityTowardSocialistSystem"⟩, none),
    (⟨`literalStruggleDuty, .enacted1982, .amended2018⟩, `disrupt, "破坏", some ⟨"cn.preamble.disruptSocialistSystem"⟩, none),
    (⟨`literalStruggleDuty, .enacted1982, .amended2018⟩, `socialistSystem, "我国社会主义制度", some ⟨"cn.constitution.socialistSystem"⟩, none),
    (⟨`literalStruggleDuty, .enacted1982, .amended2018⟩, `hostileForces, "国内外的敌对势力", some ⟨"cn.preamble.hostileForces"⟩, none),
    (⟨`literalStruggleDuty, .enacted1982, .amended2018⟩, `hostileElements, "敌对分子", some ⟨"cn.preamble.hostileElements"⟩, none),
    (⟨`literalStruggleDuty, .enacted1982, .amended2018⟩, `conductStruggle, "进行", some ⟨"cn.preamble.conductStruggleAgainstHostileForces"⟩, none),
    (⟨`literalStruggleDuty, .enacted1982, .amended2018⟩, `struggle, "斗争", some ⟨"cn.preamble.struggleAgainstHostileForces"⟩, none),
    (⟨`paragraph9.sentence1, .enacted1982, .amended2018⟩, `taiwan, "台湾", some ⟨"cn.preamble.taiwanTerritorialReferent"⟩, none),
    (⟨`paragraph9.sentence1, .enacted1982, .amended2018⟩, `territory, "领土", some ⟨"cn.preamble.prcTerritory"⟩, none),
    (⟨`paragraph9.sentence1, .enacted1982, .amended2018⟩, `part, "部分", some ⟨"cn.preamble.territorialPart"⟩, none),
    (⟨`unityDuty, .enacted1982, .amended2018⟩, `completeReunification, "完成", some ⟨"cn.preamble.completeNationalReunification"⟩, none),
    (⟨`unityDuty, .enacted1982, .amended2018⟩, `reunification, "统一祖国的大业", some ⟨"cn.preamble.nationalReunification"⟩, none),
    (⟨`unityDuty, .enacted1982, .amended2018⟩, `includeCompatriots, "包括", some ⟨"cn.preamble.includeTaiwanCompatriots"⟩, none),
    (⟨`unityDuty, .enacted1982, .amended2018⟩, `taiwanCompatriots, "台湾同胞", some ⟨"cn.preamble.taiwanCompatriots"⟩, none),
    (⟨`unityDuty, .enacted1982, .amended2018⟩, `allChinesePeople, "全中国人民", some ⟨"cn.preamble.allChinesePeople"⟩, none),
    (⟨`constructionDuty, .enacted1982, .amended2018⟩, `construction, "建设事业", some ⟨"cn.preamble.socialistConstruction"⟩, none),
    (⟨`constructionDuty, .enacted1982, .amended2018⟩, `relyOn, "依靠", some ⟨"cn.preamble.relyOnWorkersPeasantsIntellectuals"⟩, none),
    (⟨`constructionDuty, .enacted1982, .amended2018⟩, `workers, "工人", some ⟨"cn.preamble.workerPersons"⟩, none),
    (⟨`constructionDuty, .enacted1982, .amended2018⟩, `peasants, "农民", some ⟨"cn.preamble.peasantPersons"⟩, none),
    (⟨`constructionDuty, .enacted1982, .amended2018⟩, `intellectuals, "知识分子", some ⟨"cn.preamble.intellectualPersons"⟩, none),
    (⟨`constructionDuty, .enacted1982, .amended2018⟩, `uniteEligibleForces, "团结", some ⟨"cn.preamble.uniteEligibleForces"⟩, none),
    (⟨`constructionDuty, .enacted1982, .amended2018⟩, `unite, "团结", some ⟨"cn.preamble.uniteEligibleForcesCapability"⟩, none),
    (⟨`constructionDuty, .enacted1982, .amended2018⟩, `eligibleForces, "力量", some ⟨"cn.preamble.unitableForces"⟩, none),
    (⟨`paragraph10.sentence2, .enacted1982, .amended1999⟩, `leadFront, "领导", some ⟨"cn.preamble.leadPatrioticUnitedFront"⟩, none),
    (⟨`paragraph10.sentence2, .enacted1982, .amended1999⟩, `includeParticipants, "包括", some ⟨"cn.preamble.includePatrioticUnitedFrontParticipants"⟩, none),
    (⟨`paragraph10.sentence2, .enacted1982, .amended1999⟩, `memberScope, "全体社会主义劳动者、拥护社会主义的爱国者和拥护祖国统一的爱国者", some ⟨"cn.preamble.frontMembershipScope1982"⟩, none),
    (⟨`paragraph10.sentence2, .amended2004, .amended2004⟩, `leadFront, "领导", some ⟨"cn.preamble.leadPatrioticUnitedFront"⟩, none),
    (⟨`paragraph10.sentence2, .amended2004, .amended2004⟩, `includeParticipants, "包括", some ⟨"cn.preamble.includePatrioticUnitedFrontParticipants"⟩, none),
    (⟨`paragraph10.sentence2, .amended2004, .amended2004⟩, `memberScope, "全体社会主义劳动者、社会主义事业的建设者、拥护社会主义的爱国者和拥护祖国统一的爱国者", some ⟨"cn.preamble.frontMembershipScope2004"⟩, none),
    (⟨`paragraph10.sentence2, .amended2018, .amended2018⟩, `leadFront, "领导", some ⟨"cn.preamble.leadPatrioticUnitedFront"⟩, none),
    (⟨`paragraph10.sentence2, .amended2018, .amended2018⟩, `includeParticipants, "包括", some ⟨"cn.preamble.includePatrioticUnitedFrontParticipants"⟩, none),
    (⟨`paragraph10.sentence2, .amended2018, .amended2018⟩, `memberScope, "全体社会主义劳动者、社会主义事业的建设者、拥护社会主义的爱国者、拥护祖国统一和致力于中华民族伟大复兴的爱国者", some ⟨"cn.preamble.frontMembershipScope2018"⟩, none),
    (⟨`cppccRole, .enacted1982, .amended2018⟩, `possessRepresentation, "有", some ⟨"cn.preamble.possessBroadRepresentation"⟩, none),
    (⟨`cppccRole, .enacted1982, .amended2018⟩, `frontOrganization, "统一战线组织", some ⟨"cn.preamble.unitedFrontOrganization"⟩, none),
    (⟨`cppccRole, .enacted1982, .amended2018⟩, `performHistoricalRole, "发挥", some ⟨"cn.preamble.performCppccHistoricalRole"⟩, none),
    (⟨`cppccRole, .enacted1982, .amended2018⟩, `historicRole, "重要的历史作用", some ⟨"cn.preamble.cppccHistoricRole"⟩, none),
    (⟨`cppccRole, .enacted1982, .amended2018⟩, `performFutureRole, "发挥", some ⟨"cn.preamble.performCppccFutureRole"⟩, none),
    (⟨`cppccRole, .enacted1982, .amended2018⟩, `futureRole, "它的重要作用", some ⟨"cn.preamble.cppccFutureRole"⟩, none),
    (⟨`paragraph10.sentence4, .amended1993, .amended2018⟩, `leadCooperation, "领导", some ⟨"cn.preamble.leadMultipartyCooperationConsultation"⟩, none),
    (⟨`paragraph10.sentence4, .amended1993, .amended2018⟩, `continueExistence, "存在", some ⟨"cn.preamble.continueMultipartyCooperationExistence"⟩, none),
    (⟨`paragraph10.sentence4, .amended1993, .amended2018⟩, `continueDevelopment, "发展", some ⟨"cn.preamble.continueMultipartyCooperationDevelopment"⟩, none),
    (⟨`paragraph11.sentence1, .enacted1982, .amended2018⟩, `allEthnicPeoples, "全国各族人民", some ⟨"cn.preamble.allEthnicPeoples"⟩, none),
    (⟨`paragraph11.sentence1, .enacted1982, .amended2018⟩, `createPRC, "缔造", some ⟨"cn.preamble.createPRC"⟩, none),
    (⟨`paragraph11.sentence2, .enacted1982, .amended2004⟩, `establishEthnicRelations, "确立", some ⟨"cn.preamble.establishSocialistEthnicRelations"⟩, none),
    (⟨`paragraph11.sentence2, .enacted1982, .amended2004⟩, `strengthenEthnicRelations, "加强", some ⟨"cn.preamble.strengthenSocialistEthnicRelations"⟩, none),
    (⟨`paragraph11.sentence3, .enacted1982, .amended2018⟩, `unityStruggle, "斗争", some ⟨"cn.preamble.ethnicUnityStruggle"⟩, none),
    (⟨`paragraph11.sentence4, .enacted1982, .amended2018⟩, `state, "国家", some ⟨"cn-prc"⟩, none),
    (⟨`paragraph11.sentence4, .enacted1982, .amended2018⟩, `makeEfforts, "尽", some ⟨"cn.preamble.makeEffortsForEthnicProsperity"⟩, none),
    (⟨`paragraph11.sentence4, .enacted1982, .amended2018⟩, `efforts, "一切努力", some ⟨"cn.preamble.effortsForEthnicProsperity"⟩, none),
    (⟨`paragraph12.sentence1, .enacted1982, .amended2004⟩, `nationalAchievements, "中国革命和建设的成就", some ⟨"cn.preamble.revolutionConstructionAchievements"⟩, none),
    (⟨`paragraph12.sentence1, .enacted1982, .amended2004⟩, `worldPeople, "世界人民", some ⟨"cn.preamble.worldPeople"⟩, none),
    (⟨`paragraph12.sentence1, .enacted1982, .amended2004⟩, `worldSupport, "支持", some ⟨"cn.preamble.supportFromWorldPeople"⟩, none),
    (⟨`paragraph12.sentence1, .enacted1982, .amended2004⟩, `inseparable, "分不开", some ⟨"cn.preamble.inseparableFromWorldSupport"⟩, none),
    (⟨`paragraph12.sentence1, .amended2018, .amended2018⟩, `nationalAchievements, "中国革命、建设、改革的成就", some ⟨"cn.preamble.revolutionConstructionReformAchievements"⟩, none),
    (⟨`paragraph12.sentence1, .amended2018, .amended2018⟩, `worldPeople, "世界人民", some ⟨"cn.preamble.worldPeople"⟩, none),
    (⟨`paragraph12.sentence1, .amended2018, .amended2018⟩, `worldSupport, "支持", some ⟨"cn.preamble.supportFromWorldPeople"⟩, none),
    (⟨`paragraph12.sentence1, .amended2018, .amended2018⟩, `inseparable, "分不开", some ⟨"cn.preamble.inseparableFromWorldSupport"⟩, none),
    (⟨`paragraph12.sentence2, .enacted1982, .amended2018⟩, `chinaFuture, "前途", some ⟨"cn.preamble.chinaFuture"⟩, none),
    (⟨`paragraph12.sentence2, .enacted1982, .amended2018⟩, `worldFuture, "前途", some ⟨"cn.preamble.worldFuture"⟩, none),
    (⟨`paragraph12.sentence2, .enacted1982, .amended2018⟩, `connectFutures, "联系", some ⟨"cn.preamble.connectChinaWorldFutures"⟩, none),
    (⟨`paragraph12.sentence3, .enacted1982, .amended2004⟩, `state, "中国", some ⟨"cn-prc"⟩, none),
    (⟨`paragraph12.sentence3, .enacted1982, .amended2004⟩, `foreignExchange, "同各国的外交关系和经济、文化的交流", some ⟨"cn.preamble.foreignRelationsCulturalEconomicExchange"⟩, none),
    (⟨`paragraph12.sentence3, .enacted1982, .amended2004⟩, `continueOpposition, "坚持", some ⟨"cn.preamble.maintainOppositionToImperialismHegemonyColonialism"⟩, none),
    (⟨`paragraph12.sentence3, .enacted1982, .amended2004⟩, `opposedIdeologies, "帝国主义、霸权主义、殖民主义", some ⟨"cn.preamble.imperialismHegemonyColonialism"⟩, none),
    (⟨`paragraph12.sentence3, .enacted1982, .amended2004⟩, `supportedStruggle, "被压迫民族和发展中国家争取和维护民族独立、发展民族经济的正义斗争", some ⟨"cn.preamble.selfDeterminationEconomicDevelopmentStruggle"⟩, none),
    (⟨`paragraph12.sentence3, .enacted1982, .amended2004⟩, `peaceProgressGoals, "为维护世界和平和促进人类进步事业", some ⟨"cn.preamble.worldPeaceHumanProgressGoals"⟩, none),
    (⟨`paragraph12.sentence3, .enacted1982, .amended2004⟩, `striveForGoals, "努力", some ⟨"cn.preamble.striveForWorldPeaceHumanProgress"⟩, none),
    (⟨`paragraph12.sentence3, .amended2018, .amended2018⟩, `state, "中国", some ⟨"cn-prc"⟩, none),
    (⟨`paragraph12.sentence3, .amended2018, .amended2018⟩, `foreignExchange, "同各国的外交关系和经济、文化交流", some ⟨"cn.preamble.foreignRelationsCulturalEconomicExchange"⟩, none),
    (⟨`paragraph12.sentence3, .amended2018, .amended2018⟩, `continueOpposition, "坚持", some ⟨"cn.preamble.maintainOppositionToImperialismHegemonyColonialism"⟩, none),
    (⟨`paragraph12.sentence3, .amended2018, .amended2018⟩, `opposedIdeologies, "帝国主义、霸权主义、殖民主义", some ⟨"cn.preamble.imperialismHegemonyColonialism"⟩, none),
    (⟨`paragraph12.sentence3, .amended2018, .amended2018⟩, `supportedStruggle, "被压迫民族和发展中国家争取和维护民族独立、发展民族经济的正义斗争", some ⟨"cn.preamble.selfDeterminationEconomicDevelopmentStruggle"⟩, none),
    (⟨`paragraph12.sentence3, .amended2018, .amended2018⟩, `peaceProgressGoals, "为维护世界和平和促进人类进步事业", some ⟨"cn.preamble.worldPeaceHumanProgressGoals"⟩, none),
    (⟨`paragraph12.sentence3, .amended2018, .amended2018⟩, `striveForGoals, "努力", some ⟨"cn.preamble.striveForWorldPeaceHumanProgress"⟩, none),
    (⟨`constitutionStatus, .enacted1982, .amended2018⟩, `law, "法律", some ⟨"cn.preamble.lawForm"⟩, none),
    (⟨`constitutionStatus, .enacted1982, .amended2018⟩, `legalForm, "形式", some ⟨"cn.preamble.constitutionalLegalForm"⟩, none),
    (⟨`constitutionStatus, .enacted1982, .amended2018⟩, `confirmAchievements, "确认", some ⟨"cn.preamble.confirmPeoplesHistoricalAchievements"⟩, none),
    (⟨`constitutionStatus, .enacted1982, .amended2018⟩, `historicalAchievements, "中国各族人民奋斗的成果", some ⟨"cn.preamble.peoplesStruggleAchievements"⟩, none),
    (⟨`constitutionStatus, .enacted1982, .amended2018⟩, `prescribeFundamentals, "规定", some ⟨"cn.preamble.prescribeFundamentalInstitutionsTasks"⟩, none),
    (⟨`constitutionStatus, .enacted1982, .amended2018⟩, `state, "国家", some ⟨"cn-prc"⟩, none),
    (⟨`constitutionStatus, .enacted1982, .amended2018⟩, `fundamentalInstitutions, "根本制度", some ⟨"cn.preamble.nationalFundamentalInstitutions"⟩, none),
    (⟨`constitutionStatus, .enacted1982, .amended2018⟩, `fundamentalTasks, "根本任务", some ⟨"cn.preamble.nationalFundamentalTasks"⟩, none),
    (⟨`constitutionStatus, .enacted1982, .amended2018⟩, `basicLawState, "国家", some ⟨"cn-prc"⟩, none),
    (⟨`constitutionStatus, .enacted1982, .amended2018⟩, `basicLawKind, "根本法", some ⟨"cn.preamble.fundamentalLaw"⟩, none),
    (⟨`constitutionStatus, .enacted1982, .amended2018⟩, `possessLegalEffect, "具有", some ⟨"cn.preamble.possessConstitutionalLegalEffect"⟩, none),
    (⟨`constitutionStatus, .enacted1982, .amended2018⟩, `legalEffect, "法律效力", some ⟨"cn.preamble.constitutionalLegalEffect"⟩, none),
    (⟨`constitutionalDuty, .enacted1982, .amended2018⟩, `forces, "武装力量", some ⟨"cn.category.armedForces"⟩, none),
    (⟨`constitutionalDuty, .enacted1982, .amended2018⟩, `parties, "政党", some ⟨"cn.category.politicalParties"⟩, none),
    (⟨`constitutionalDuty, .enacted1982, .amended2018⟩, `associations, "社会团体", some ⟨"cn.category.socialAssociations"⟩, none),
    (⟨`constitutionalDuty, .enacted1982, .amended2018⟩, `units, "企业事业组织", some ⟨"cn.category.enterpriseAndInstitutionOrganizations"⟩, none)]
  let mut count := 0
  for (variant,field,spelling,identity,meaning) in rows do
    if variant.active e then
      let name := variant.owner
      let selected ← (db.atEdition (bodyKey name) e).toOption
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
  let rows : List (ExpectedVariant × Lean.Name × String × ObjectRef) := [(⟨`paragraph1.sentence1, .enacted1982, .amended2018⟩, `stateType, "国家", .organizationType ⟨"state"⟩),
    (⟨`paragraph2.sentence1, .enacted1982, .amended1999⟩, `feudalQualifier, "封建", .object ⟨"cn.preamble.feudalPoliticalStructure"⟩),
    (⟨`paragraph2.sentence1, .enacted1982, .amended1999⟩, `transformPoliticalStructure, "变成", .object ⟨"cn.preamble.transformPoliticalStructure"⟩),
    (⟨`paragraph2.sentence1, .enacted1982, .amended1999⟩, `semiColonial, "半殖民地", .object ⟨"cn.preamble.semiColonialCondition"⟩),
    (⟨`paragraph2.sentence1, .enacted1982, .amended1999⟩, `semiFeudal, "半封建", .object ⟨"cn.preamble.semiFeudalCondition"⟩),
    (⟨`paragraph2.sentence1, .enacted1982, .amended1999⟩, `stateType, "国家", .organizationType ⟨"state"⟩),
    (⟨`paragraph2.sentence1, .amended2004, .amended2004⟩, `feudalQualifier, "封建", .object ⟨"cn.preamble.feudalPoliticalStructure"⟩),
    (⟨`paragraph2.sentence1, .amended2004, .amended2004⟩, `transformPoliticalStructure, "变成", .object ⟨"cn.preamble.transformPoliticalStructure"⟩),
    (⟨`paragraph2.sentence1, .amended2004, .amended2004⟩, `semiColonial, "半殖民地", .object ⟨"cn.preamble.semiColonialCondition"⟩),
    (⟨`paragraph2.sentence1, .amended2004, .amended2004⟩, `semiFeudal, "半封建", .object ⟨"cn.preamble.semiFeudalCondition"⟩),
    (⟨`paragraph2.sentence1, .amended2004, .amended2004⟩, `stateType, "国家", .organizationType ⟨"state"⟩),
    (⟨`paragraph2.sentence1, .amended2018, .amended2018⟩, `feudalQualifier, "封建", .object ⟨"cn.preamble.feudalPoliticalStructure"⟩),
    (⟨`paragraph2.sentence1, .amended2018, .amended2018⟩, `transformPoliticalStructure, "变成", .object ⟨"cn.preamble.transformPoliticalStructure"⟩),
    (⟨`paragraph2.sentence1, .amended2018, .amended2018⟩, `semiColonial, "半殖民地", .object ⟨"cn.preamble.semiColonialCondition"⟩),
    (⟨`paragraph2.sentence1, .amended2018, .amended2018⟩, `semiFeudal, "半封建", .object ⟨"cn.preamble.semiFeudalCondition"⟩),
    (⟨`paragraph2.sentence1, .amended2018, .amended2018⟩, `stateType, "国家", .organizationType ⟨"state"⟩),
    (⟨`paragraph6.sentence1, .enacted1982, .amended2018⟩, `prcSociety, "我国社会", .object ⟨"cn.preamble.prcSociety"⟩),
    (⟨`paragraph6.sentence3, .enacted1982, .amended2018⟩, `takeAsFoundation, "为", .object ⟨"cn.preamble.takeWorkerPeasantAllianceAsFoundation"⟩),
    (⟨`paragraph7.sentence1, .enacted1982, .amended1993⟩, `historicalGuidance, "在马克思列宁主义、毛泽东思想的指引下", .object ⟨"cn.preamble.marxMaoHistoricalGuidance"⟩),
    (⟨`paragraph7.sentence1, .amended1999, .amended2018⟩, `historicalGuidance, "在马克思列宁主义、毛泽东思想的指引下", .object ⟨"cn.preamble.marxMaoHistoricalGuidance"⟩),
    (⟨`paragraph7.sentence2, .enacted1982, .amended1988⟩, `fundamentalTaskQualifier, "根本", .object ⟨"cn.preamble.fundamentalTaskQualifier"⟩),
    (⟨`paragraph7.sentence3, .enacted1982, .amended1988⟩, `guidance, "马克思列宁主义、毛泽东思想指引", .object ⟨"cn.preamble.marxMaoPolicyGuidance"⟩),
    (⟨`paragraph7.sentence3, .amended1993, .amended1993⟩, `fundamentalTaskQualifier, "根本", .object ⟨"cn.preamble.fundamentalTaskQualifier"⟩),
    (⟨`paragraph7.sentence3, .amended1993, .amended1993⟩, `policyBasis, "根据建设有中国特色社会主义的理论", .object ⟨"cn.preamble.theoryOfBuildingSocialismChineseCharacteristics"⟩),
    (⟨`paragraph7.sentence3, .amended1999, .amended1999⟩, `fundamentalTaskQualifier, "根本", .object ⟨"cn.preamble.fundamentalTaskQualifier"⟩),
    (⟨`paragraph7.sentence3, .amended1999, .amended1999⟩, `policyBasis, "沿着建设有中国特色社会主义的道路", .object ⟨"cn.preamble.roadOfBuildingSocialismChineseCharacteristics"⟩),
    (⟨`paragraph7.sentence3, .amended2004, .amended2018⟩, `fundamentalTaskQualifier, "根本", .object ⟨"cn.preamble.fundamentalTaskQualifier"⟩),
    (⟨`paragraph7.sentence3, .amended2004, .amended2018⟩, `policyBasis, "沿着中国特色社会主义道路", .object ⟨"cn.preamble.socialismChineseCharacteristicsRoad"⟩),
    (⟨`paragraph7.sentence4, .amended1993, .amended1993⟩, `guidance, "马克思列宁主义、毛泽东思想指引", .object ⟨"cn.preamble.marxMaoPolicyGuidance"⟩),
    (⟨`paragraph7.sentence4, .amended1999, .amended1999⟩, `guidance, "马克思列宁主义、毛泽东思想、邓小平理论指引", .object ⟨"cn.preamble.marxMaoDengPolicyGuidance"⟩),
    (⟨`paragraph7.sentence4, .amended2004, .amended2004⟩, `guidance, "马克思列宁主义、毛泽东思想、邓小平理论和“三个代表”重要思想指引", .object ⟨"cn.preamble.marxMaoDengThreeRepresentsPolicyGuidance"⟩),
    (⟨`paragraph7.sentence4, .amended2018, .amended2018⟩, `guidance, "马克思列宁主义、毛泽东思想、邓小平理论、“三个代表”重要思想、科学发展观、习近平新时代中国特色社会主义思想指引", .object ⟨"cn.preamble.marxMaoDengThreeRepresentsScientificDevelopmentXiPolicyGuidance"⟩),
    (⟨`paragraph8.sentence1, .enacted1982, .amended2018⟩, `socialClassType, "阶级", CnLaw.Objects.RelationClaims.Category.socialClassRef),
    (⟨`constructionDuty, .enacted1982, .amended2018⟩, `socialistIdeology, "社会主义", .object ⟨"cn.constitution.socialism"⟩),
    (⟨`paragraph10.sentence2, .enacted1982, .amended1999⟩, `historicalPeriod, "在长期的革命和建设过程中", .object ⟨"cn.preamble.revolutionConstructionPeriod"⟩),
    (⟨`paragraph10.sentence2, .amended2004, .amended2004⟩, `historicalPeriod, "在长期的革命和建设过程中", .object ⟨"cn.preamble.revolutionConstructionPeriod"⟩),
    (⟨`paragraph10.sentence2, .amended2018, .amended2018⟩, `historicalPeriod, "在长期的革命、建设、改革过程中", .object ⟨"cn.preamble.revolutionConstructionReformPeriod"⟩),
    (⟨`cppccRole, .enacted1982, .amended2018⟩, `activityContext, "在国家政治生活、社会生活和对外友好活动中", .object ⟨"cn.preamble.cppccPublicActivityContext"⟩),
    (⟨`cppccRole, .enacted1982, .amended2018⟩, `modernizationContext, "在进行社会主义现代化建设、维护国家的统一和团结的斗争中", .object ⟨"cn.preamble.cppccModernizationNationalUnityContext"⟩),
    (⟨`paragraph11.sentence1, .enacted1982, .amended2018⟩, `unifiedStateQualifier, "统一", .object ⟨"cn.preamble.unifiedStateQualifier"⟩),
    (⟨`paragraph11.sentence1, .enacted1982, .amended2018⟩, `multiethnicStateQualifier, "多民族", .object ⟨"cn.preamble.multiethnicStateQualifier"⟩),
    (⟨`paragraph11.sentence1, .enacted1982, .amended2018⟩, `stateType, "国家", .organizationType ⟨"state"⟩),
    (⟨`paragraph11.sentence2, .enacted1982, .amended2004⟩, `equality, "平等", .object ⟨"cn.relation.ethnicEquality"⟩),
    (⟨`paragraph11.sentence2, .enacted1982, .amended2004⟩, `unity, "团结", .object ⟨"cn.relation.ethnicUnity"⟩),
    (⟨`paragraph11.sentence2, .enacted1982, .amended2004⟩, `assistance, "互助", .object ⟨"cn.relation.ethnicMutualAssistance"⟩),
    (⟨`paragraph11.sentence2, .amended2018, .amended2018⟩, `equality, "平等", .object ⟨"cn.relation.ethnicEquality"⟩),
    (⟨`paragraph11.sentence2, .amended2018, .amended2018⟩, `unity, "团结", .object ⟨"cn.relation.ethnicUnity"⟩),
    (⟨`paragraph11.sentence2, .amended2018, .amended2018⟩, `assistance, "互助", .object ⟨"cn.relation.ethnicMutualAssistance"⟩),
    (⟨`paragraph11.sentence2, .amended2018, .amended2018⟩, `harmony, "和谐", .object ⟨"cn.relation.ethnicHarmony"⟩),
    (⟨`constitutionalDuty, .enacted1982, .amended2018⟩, `fundamentalGuidelineQualifier, "根本", .object ⟨"cn.preamble.fundamentalGuidelineQualifier"⟩)]
  let mut count := 0
  for (variant,field,spelling,expected) in rows do
    if variant.active e then
      let name := variant.owner
      let selected ← (db.atEdition (bodyKey name) e).toOption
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
  let rows : List (ExpectedVariant × Lean.Name × String × CnLaw.Syntax.SourceAtomicMeaning × UD.DepRel) := [
    (⟨`paragraph1.sentence2, .enacted1982, .amended2018⟩, `perfective1, "了", .viewpoint .perfective, .aux),
    (⟨`paragraph2.sentence2, .enacted1982, .amended2018⟩, `perfective1, "了", .viewpoint .perfective, .aux),
    (⟨`paragraph3.sentence1, .enacted1982, .amended2018⟩, `perfective1, "了", .viewpoint .perfective, .aux),
    (⟨`paragraph4.sentence1, .enacted1982, .amended2018⟩, `perfective1, "了", .viewpoint .perfective, .aux),
    (⟨`paragraph4.sentence1, .enacted1982, .amended2018⟩, `perfective2, "了", .viewpoint .perfective, .aux),
    (⟨`paragraph5.sentence1, .enacted1982, .amended2018⟩, `perfective1, "了", .viewpoint .perfective, .aux),
    (⟨`paragraph5.sentence1, .enacted1982, .amended2018⟩, `perfective2, "了", .viewpoint .perfective, .aux),
    (⟨`paragraph5.sentence1, .enacted1982, .amended2018⟩, `perfective3, "了", .viewpoint .perfective, .aux),
    (⟨`paragraph5.sentence2, .enacted1982, .amended2018⟩, `perfective1, "了", .viewpoint .perfective, .aux),
    (⟨`paragraph6.sentence1, .enacted1982, .amended2018⟩, `perfective1, "了", .viewpoint .perfective, .aux),
    (⟨`paragraph6.sentence2, .enacted1982, .amended2018⟩, `perfect1, "已经", .viewpoint .perfect, .advmod),
    (⟨`paragraph6.sentence2, .enacted1982, .amended2018⟩, `perfect2, "已经", .viewpoint .perfect, .advmod),
    (⟨`paragraph6.sentence2, .enacted1982, .amended2018⟩, `perfect3, "已经", .viewpoint .perfect, .advmod),
    (⟨`plaHistory, .enacted1982, .amended2018⟩, `perfective1, "了", .viewpoint .perfective, .aux),
    (⟨`plaHistory, .enacted1982, .amended2018⟩, `perfective2, "了", .viewpoint .perfective, .aux),
    (⟨`plaHistory, .enacted1982, .amended2018⟩, `perfective3, "了", .viewpoint .perfective, .aux),
    (⟨`paragraph6.sentence5, .enacted1982, .amended2018⟩, `perfective1, "了", .viewpoint .perfective, .aux),
    (⟨`paragraph6.sentence5, .enacted1982, .amended2018⟩, `perfect1, "已经", .viewpoint .perfect, .advmod),
    (⟨`paragraph6.sentence6, .enacted1982, .amended2018⟩, `perfective1, "了", .viewpoint .perfective, .aux),
    (⟨`paragraph6.sentence6, .enacted1982, .amended2018⟩, `perfective2, "了", .viewpoint .perfective, .aux),
    (⟨`paragraph6.sentence7, .enacted1982, .amended2018⟩, `perfective1, "了", .viewpoint .perfective, .aux),
    (⟨`paragraph7.sentence2, .amended1993, .amended1993⟩, `imperfective1, "正", .viewpoint .imperfective, .advmod),
    (⟨`paragraph7.sentence2, .amended1999, .amended2018⟩, `prospective1, "将", .viewpoint .prospective, .aux),
    (⟨`paragraph7.sentence3, .enacted1982, .amended1988⟩, `prospective1, "将", .viewpoint .prospective, .aux),
    (⟨`paragraph7.sentence3, .enacted1982, .amended1988⟩, `continuation1, "继续", .phase .continuation, .advmod),
    (⟨`paragraph7.sentence4, .amended1993, .amended1993⟩, `prospective1, "将", .viewpoint .prospective, .aux),
    (⟨`paragraph7.sentence4, .amended1993, .amended1993⟩, `continuation1, "继续", .phase .continuation, .advmod),
    (⟨`paragraph7.sentence4, .amended1999, .amended1999⟩, `prospective1, "将", .viewpoint .prospective, .aux),
    (⟨`paragraph7.sentence4, .amended1999, .amended1999⟩, `continuation1, "继续", .phase .continuation, .advmod),
    (⟨`paragraph7.sentence4, .amended2004, .amended2004⟩, `prospective1, "将", .viewpoint .prospective, .aux),
    (⟨`paragraph7.sentence4, .amended2004, .amended2004⟩, `continuation1, "继续", .phase .continuation, .advmod),
    (⟨`paragraph7.sentence4, .amended2018, .amended2018⟩, `prospective1, "将", .viewpoint .prospective, .aux),
    (⟨`paragraph7.sentence4, .amended2018, .amended2018⟩, `continuation1, "继续", .phase .continuation, .advmod),
    (⟨`paragraph8.sentence1, .enacted1982, .amended2018⟩, `perfect1, "已经", .viewpoint .perfect, .advmod),
    (⟨`paragraph8.sentence1, .enacted1982, .amended2018⟩, `prospective1, "将", .viewpoint .prospective, .aux),
    (⟨`paragraph10.sentence2, .enacted1982, .amended1999⟩, `perfect1, "已经", .viewpoint .perfect, .advmod),
    (⟨`paragraph10.sentence2, .enacted1982, .amended1999⟩, `prospective1, "将", .viewpoint .prospective, .aux),
    (⟨`paragraph10.sentence2, .enacted1982, .amended1999⟩, `continuation1, "继续", .phase .continuation, .advmod),
    (⟨`paragraph10.sentence2, .amended2004, .amended2004⟩, `perfect1, "已经", .viewpoint .perfect, .advmod),
    (⟨`paragraph10.sentence2, .amended2004, .amended2004⟩, `prospective1, "将", .viewpoint .prospective, .aux),
    (⟨`paragraph10.sentence2, .amended2004, .amended2004⟩, `continuation1, "继续", .phase .continuation, .advmod),
    (⟨`paragraph10.sentence2, .amended2018, .amended2018⟩, `perfect1, "已经", .viewpoint .perfect, .advmod),
    (⟨`paragraph10.sentence2, .amended2018, .amended2018⟩, `prospective1, "将", .viewpoint .prospective, .aux),
    (⟨`paragraph10.sentence2, .amended2018, .amended2018⟩, `continuation1, "继续", .phase .continuation, .advmod),
    (⟨`cppccRole, .enacted1982, .amended2018⟩, `perfective1, "了", .viewpoint .perfective, .aux),
    (⟨`cppccRole, .enacted1982, .amended2018⟩, `prospective1, "将", .viewpoint .prospective, .aux),
    (⟨`paragraph10.sentence4, .amended1993, .amended2018⟩, `prospective1, "将", .viewpoint .prospective, .aux),
    (⟨`paragraph11.sentence2, .enacted1982, .amended2004⟩, `perfect1, "已经", .viewpoint .perfect, .advmod),
    (⟨`paragraph11.sentence2, .enacted1982, .amended2004⟩, `prospective1, "将", .viewpoint .prospective, .aux),
    (⟨`paragraph11.sentence2, .enacted1982, .amended2004⟩, `continuation1, "继续", .phase .continuation, .advmod),
    (⟨`paragraph11.sentence2, .amended2018, .amended2018⟩, `perfect1, "已经", .viewpoint .perfect, .advmod),
    (⟨`paragraph11.sentence2, .amended2018, .amended2018⟩, `prospective1, "将", .viewpoint .prospective, .aux),
    (⟨`paragraph11.sentence2, .amended2018, .amended2018⟩, `continuation1, "继续", .phase .continuation, .advmod),
    (⟨`constitutionStatus, .enacted1982, .amended2018⟩, `perfective1, "了", .viewpoint .perfective, .aux),
    (⟨`constitutionStatus, .enacted1982, .amended2018⟩, `perfective2, "了", .viewpoint .perfective, .aux)]
  let mut count := 0
  for (variant,name,word,meaning,role) in rows do
    if variant.active e then
      let owner := variant.owner
      let source ← (db.atEdition (bodyKey owner) e).toOption
      let hit ← (query source (owner ++ name)).toOption
      guard (hit.cursor.spelling == word && hit.cursor.binding.bind (·.meaning) == some meaning &&
        hit.cursor.node.row.grammar.dependency == some role && hit.cursor.modality.isNone &&
        source.record.site.source.provision.article == .ordinary 0)
      count := count + 1
  return count
#guard supportedEditions.map eventAspectMarkersAt == [some 35, some 35, some 37, some 37, some 37, some 37]

-- Lexical descriptions are source-bound, not inferred factual outcomes.
-- Discourse particles belong to the actual copular assertion or its
-- complete clausal/verbal complement, not an independent event or norm.
private def caseGeometryAt (e : Edition) : Option Bool := do
  let db ← registry.toOption
  let history ← (db.atEdition (bodyKey `paragraph6.sentence1) e).toOption
  let transition ← (query history `paragraph6.sentence1.transition).toOption
  let [origin,target,particle,head] ← transition.cursor.children | none
  guard ([origin,target].all (fun c => c.node.row.grammar.category == .lex .ADP &&
    c.node.row.grammar.dependency == some .nmod && (c.adposition .obl).isSome) &&
    particle.spelling == "的" && particle.node.row.grammar.dependency == some .case &&
    head.spelling == "过渡" &&
    transition.cursor.nominalHead.toOption.map Cursor.id == some head.id &&
    transition.cursor.nominalValueReference.toOption == some (.object ⟨"cn.preamble.newDemocraticSocialistTransition"⟩) &&
    head.objectReference.toOption.isNone)
  let unity ← (db.atEdition (bodyKey `unityDuty) e).toOption
  let included ← (query unity `unityDuty.includeCompatriots).toOption
  let acl ← included.cursor.parent?
  let [verb,object,within,relative] ← acl.children | none
  guard (verb.id == included.id && object.spelling == "台湾同胞" &&
    object.node.row.grammar.dependency == some .obj &&
    within.spelling == "在内" && within.node.row.grammar.dependency == some .case &&
    relative.spelling == "的" && relative.node.row.grammar.dependency == some .mark &&
    acl.node.row.grammar.dependency == some .acl)
  return true
#guard supportedEditions.all fun e => caseGeometryAt e == some true

private def copularDiscourseAt (e : Edition) : Option Bool := do
  let db ← registry.toOption
  for (name,nested) in [(`paragraph12.sentence1,false),(`paragraph12.sentence2,true)] ++
      [(`paragraph7.sentence1,true)] do
    let selected ← (db.atEdition (bodyKey name) e).toOption
    let root ← (query selected name).toOption
    let [copular] ← root.cursor.copularContents.toOption | none
    let particles := if nested then copular.layout.complement.children.getD [] else copular.layout.modifiers
    let [marker] := particles.filter (fun c => c.node.row.grammar.dependency == some .discourse) | none
    let host ← marker.parent?
    guard (marker.spelling == "的" && marker.node.row.grammar.category == .lex .PART &&
      marker.node.children.isEmpty && marker.modality.isNone &&
      host.id == (if nested then copular.layout.complement.id else copular.clause.id))
  return true
#guard supportedEditions.all fun e => copularDiscourseAt e == some true

private def lexicalMarkersAt (e : Edition) : Option Nat := do
  let db ← registry.toOption
  let rows : List (ExpectedVariant × Lean.Name × String × CnLaw.Syntax.SourceAtomicMeaning) := [
    (⟨`paragraph2.sentence1, .enacted1982, .amended1999⟩, `gradualChange, "逐渐", .lexicalModifier .gradualChange),
    (⟨`paragraph2.sentence1, .amended2004, .amended2004⟩, `gradualChange, "逐渐", .lexicalModifier .gradualChange),
    (⟨`paragraph2.sentence1, .amended2018, .amended2018⟩, `gradualChange, "逐渐", .lexicalModifier .gradualChange),
    (⟨`paragraph5.sentence1, .enacted1982, .amended2018⟩, `eventualCulmination, "终于", .lexicalModifier .eventualCulmination),
    (⟨`paragraph6.sentence1, .enacted1982, .amended2018⟩, `stagedChange, "逐步", .lexicalModifier .stagedChange),
    (⟨`paragraph6.sentence5, .enacted1982, .amended2018⟩, `approximateExtent, "基本", .lexicalModifier .approximateExtent),
    (⟨`paragraph6.sentence5, .enacted1982, .amended2018⟩, `markedDegree, "显著", .lexicalModifier .markedDegree),
    (⟨`paragraph7.sentence2, .amended1999, .amended2018⟩, `extendedDuration, "长期", .lexicalModifier .extendedDuration),
    (⟨`paragraph7.sentence3, .enacted1982, .amended1988⟩, `persistentProgression, "不断", .lexicalModifier .persistentProgression),
    (⟨`paragraph7.sentence3, .enacted1982, .amended1988⟩, `stagedChange, "逐步", .lexicalModifier .stagedChange),
    (⟨`paragraph7.sentence4, .amended1993, .amended1993⟩, `persistentProgression, "不断", .lexicalModifier .persistentProgression),
    (⟨`paragraph7.sentence4, .amended1993, .amended1993⟩, `stagedChange, "逐步", .lexicalModifier .stagedChange),
    (⟨`paragraph7.sentence4, .amended1999, .amended1999⟩, `persistentProgression, "不断", .lexicalModifier .persistentProgression),
    (⟨`paragraph7.sentence4, .amended1999, .amended1999⟩, `stagedChange, "逐步", .lexicalModifier .stagedChange),
    (⟨`paragraph7.sentence4, .amended2004, .amended2004⟩, `persistentProgression, "不断", .lexicalModifier .persistentProgression),
    (⟨`paragraph7.sentence4, .amended2004, .amended2004⟩, `stagedChange, "逐步", .lexicalModifier .stagedChange),
    (⟨`paragraph7.sentence4, .amended2018, .amended2018⟩, `persistentProgression, "不断", .lexicalModifier .persistentProgression),
    (⟨`paragraph7.sentence4, .amended2018, .amended2018⟩, `stagedChange, "逐步", .lexicalModifier .stagedChange),
    (⟨`paragraph8.sentence1, .enacted1982, .amended2018⟩, `extendedDuration, "长期", .lexicalModifier .extendedDuration),
    (⟨`cppccRole, .enacted1982, .amended2018⟩, `furtherProgression, "进一步", .lexicalModifier .furtherProgression),
    (⟨`paragraph10.sentence4, .amended1993, .amended2018⟩, `extendedDuration, "长期", .lexicalModifier .extendedDuration),
    (⟨`paragraph11.sentence3, .enacted1982, .amended2018⟩, `principalFocus, "主要", .lexicalModifier .principalFocus),
    (⟨`paragraph12.sentence2, .enacted1982, .amended2018⟩, `closeAssociation, "紧密地", .lexicalModifier .closeAssociation)]
  let mut count := 0
  for (variant,name,word,meaning) in rows do
    if variant.active e then
      let owner := variant.owner
      let source ← (db.atEdition (bodyKey owner) e).toOption
      let hit ← (query source (owner ++ name)).toOption
      guard (hit.cursor.spelling == word && hit.cursor.binding.bind (·.meaning) == some meaning &&
        hit.cursor.node.row.grammar.dependency == some .advmod && hit.cursor.modality.isNone &&
        source.record.site.source.provision.article == .ordinary 0)
      count := count + 1
  return count
#guard supportedEditions.map lexicalMarkersAt == [some 11, some 11, some 12, some 13, some 13, some 13]

-- Local event markers and shared predicate host are read by the same
-- generic predicate-content path. A grammatical subject is not itself a
-- verified legal actor, and the aspect gives no event/edition date.
private def lexicalScopesAt (e : Edition) : Option Bool := do
  let db ← registry.toOption
  let historic ← (db.atEdition (bodyKey `paragraph1.sentence2) e).toOption
  let create ← (query historic `paragraph1.sentence2.createCulture).toOption
  let content ← (create.cursor.predicateContentFor none).toOption
  let some subject := content.subject | none
  let [marker] := content.roleNodes.filter (fun c =>
    c.node.row.grammar.distribution == .collective && c.node.row.grammar.dependency == some .advmod) | none
  let parent ← create.cursor.parent?
  guard (subject.spelling == "中国各族人民" && marker.spelling == "共同" &&
    marker.parent?.map Cursor.id == some parent.id && marker.modality.isNone)
  let union ← (db.atEdition (bodyKey `paragraph11.sentence1) e).toOption
  let create ← (query union `paragraph11.sentence1.createPRC).toOption
  let clause ← create.cursor.parent?
  let [frame] ← clause.relativePredications.toOption | none
  let some subject := frame.subject | none
  let [marker] := (clause.children.getD []).filter (fun c => c.node.row.grammar.distribution == .collective &&
    c.node.row.grammar.dependency == some .advmod) | none
  guard (frame.predicate.id == create.id && subject.spelling == "全国各族人民" &&
    marker.spelling == "共同" && marker.modality.isNone)
  let focus ← (db.atEdition (bodyKey `paragraph11.sentence3) e).toOption
  let expected ← (query focus `paragraph11.sentence3.principalFocus).toOption
  let clause ← expected.cursor.parent?
  let [copular] ← clause.copularContents.toOption | none
  let [marker] ← copular.lexicalModifiers.toOption | none
  guard (copular.layout.kind == .nominal && copular.layout.complement.spelling == "大汉族主义" &&
    marker.marker.id == expected.id && marker.host.id == clause.id &&
    marker.meaning == .lexicalModifier .principalFocus && copular.predicateContent.toOption.isNone)
  let relation ← (db.atEdition (bodyKey `paragraph12.sentence2) e).toOption
  let expected ← (query relation `paragraph12.sentence2.closeAssociation).toOption
  let root ← (query relation `paragraph12.sentence2).toOption
  let [copular] ← root.cursor.copularContents.toOption | none
  let content ← copular.predicateContent.toOption
  let [marker] ← content.lexicalModifiers.toOption | none
  guard (marker.marker.id == expected.id && marker.host.id == copular.layout.complement.id &&
    marker.meaning == .lexicalModifier .closeAssociation &&
    copular.lexicalModifiers.toOption.any List.isEmpty)
  return true
#guard supportedEditions.all fun e => lexicalScopesAt e == some true

private def lexicalLinksAt (e : Edition) : Option Bool := do
  let db ← registry.toOption
  let cases : List (Lean.Name × Lean.Name × String × Clause.Linking × String × String) := [
    (`paragraph7.sentence1,`resultLink,"而",.result,"中国共产党","取得"),
    (`paragraph8.sentence1,`contrastLink,"但是",.contrast,"在我国","阶级斗争还将在一定范围内长期存在"),
    (`paragraph12.sentence3,`purposeLink,"而",.purpose,"为维护世界和平和促进人类进步事业","努力")]
  for (owner,name,word,kind,first,last) in cases do
    let selected ← (db.atEdition (bodyKey owner) e).toOption
    let marker ← (query selected (owner ++ name)).toOption
    let link ← marker.cursor.clauseLinkSource.toOption
    let parent ← marker.cursor.parent?
    guard (link.marker.id == marker.id && marker.cursor.spelling == word && link.scope.id == parent.id &&
      link.linking == kind && link.left.head?.map Cursor.spelling == some first &&
      link.right.head?.map Cursor.spelling == some last &&
      link.left.all (fun c => c.node.stop ≤ marker.cursor.node.first) &&
      link.right.all (fun c => marker.cursor.node.stop ≤ c.node.first) &&
      marker.cursor.modality.isNone)
  return true
#guard supportedEditions.all fun e => lexicalLinksAt e == some true

private def eventGeometryAt (e : Edition) : Option Bool := do
  let db ← registry.toOption
  let ethnic := `paragraph11.sentence2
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
  let name := `paragraph10.sentence2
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
    (`paragraph1.sentence1, `stateTerm, "国家", ObjectRef.organizationType ⟨"state"⟩),
    (`paragraph5.sentence1, `prcTerm, "中华人民共和国", .object ⟨"cn-prc"⟩),
    (`paragraph6.sentence1, `socialismTerm, "社会主义", .object ⟨"cn.constitution.socialism"⟩),
    (`constitutionStatus, `constitutionTerm, "宪法", .object ⟨"cn.constitution"⟩)] do
    let selected ← (db.atEdition (bodyKey owner) e).toOption
    let actual ← (selected.term (owner ++ term)).toOption
    guard (actual.spelling == word && actual.origin.objectReference.toOption == some expected &&
      selected.record.site.source.provision.article == .ordinary 0)
  for (article,owner,localField,firstOwner,firstTerm,written,expected) in [
      (article1,`stateNature,`subject,`paragraph5.sentence1,`prcTerm,`preamble.paragraph5.sentence1.prcTerm,ObjectRef.object ⟨"cn-prc"⟩),
      (article1,`stateNature,`ideology,`paragraph6.sentence1,`socialismTerm,`preamble.paragraph6.sentence1.socialismTerm,.object ⟨"cn.constitution.socialism"⟩),
      (article1,`stateNature,`category,`paragraph1.sentence1,`stateTerm,`preamble.paragraph1.sentence1.stateTerm,.organizationType ⟨"state"⟩),
      (RuleOfLaw.article5,`constitutionalSupremacy,`constitution,`constitutionStatus,`constitutionTerm,`constitutionStatus.constitutionTerm,.object ⟨"cn.constitution"⟩)] do
    let selected ← (db.atEdition (article.key owner) e).toOption
    let actual ← (query selected (owner ++ localField)).toOption
    let citation ← (actual.cursor.resolve written).toOption
    guard (citation.targetKey == bodyKey firstOwner && citation.term == firstOwner ++ firstTerm && citation.target.ref == selected.ref &&
      citation.target.record.site.source.provision.article == .ordinary 0 &&
      citation.origin.objectReference.toOption == some expected && actual.cursor.objectReference.toOption == some expected &&
      selected.record.site.source.provision.article != .ordinary 0)
  return true
#guard supportedEditions.all fun e => firstTermSourcesAt e == some true
#guard (show Option Bool from do
  let db ← (registryFor [article1]).toOption
  let selected ← (db.atEdition (article1.key `stateNature) .enacted1982).toOption
  let actual ← (query selected `stateNature.subject).toOption
  let .error .missingEvidence := actual.cursor.resolve `preamble.paragraph5.sentence1.prcTerm | return false
  let .error .missingEvidence := actual.cursor.objectReference | return false
  return true) == some true

-- China in the historical narrative is a continuing historical polity,
-- not the distinct PRC legal person established later in paragraph five.
private def historicalCountryAt (e : Edition) : Option Bool := do
  let db ← registry.toOption
  let prior ← (db.atEdition (bodyKey `paragraph1.sentence1) e).toOption
  let term ← (prior.term `paragraph1.sentence1.historicalChinaTerm).toOption
  let prc ← (db.atEdition (bodyKey `paragraph5.sentence1) e).toOption
  let legal ← (prc.term `paragraph5.sentence1.prcTerm).toOption
  guard (term.spelling == "中国" &&
    term.origin.objectId.toOption == some ⟨"cn.geography.chinaHistoricalPolity"⟩ &&
    legal.origin.objectId.toOption == some ⟨"cn-prc"⟩ &&
    term.origin.objectId.toOption != legal.origin.objectId.toOption &&
    term.origin.modality.isNone)
  for owner in [`paragraph2.sentence1, `paragraph3.sentence1] do
    let selected ← (db.atEdition (bodyKey owner) e).toOption
    let actual ← (query selected (owner ++ `historicalChina)).toOption
    let origin ← (actual.cursor.resolve `preamble.paragraph1.sentence1.historicalChinaTerm).toOption
    guard (actual.cursor.spelling == "中国" && origin.targetKey == bodyKey `paragraph1.sentence1 &&
      origin.term == `paragraph1.sentence1.historicalChinaTerm && origin.target.ref == selected.ref &&
      origin.origin.id == term.origin.id && actual.cursor.objectReference.toOption == term.origin.objectReference.toOption &&
      selected.record.site.source.provision.article == .ordinary 0 &&
      actual.cursor.modality.isNone)
  return true
#guard supportedEditions.all fun e => historicalCountryAt e == some true
#guard (show Option Bool from do
  let db ← (registryFor [Paragraph03.preamble]).toOption
  let selected ← (db.atEdition (bodyKey `paragraph3.sentence1) .enacted1982).toOption
  let actual ← (query selected `paragraph3.sentence1.historicalChina).toOption
  let .error .missingEvidence := actual.cursor.resolve `preamble.paragraph1.sentence1.historicalChinaTerm | return false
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
  let citation ← (actual.cursor.resolve `preamble.paragraph5.sentence1.cpcTerm).toOption
  guard (actual.cursor.node.row.value.isNone && actual.cursor.spelling == "中国共产党" &&
    citation.targetKey == bodyKey `paragraph5.sentence1 && citation.target.ref == selected.ref &&
    citation.target.record.site.source.provision.article == ArticleId.body &&
    citation.target.record.site.address == .sentence "5" 1 [] &&
    citation.origin.objectId.toOption == some ⟨"cn-cpc"⟩ &&
    actual.cursor.objectId.toOption == some ⟨"cn-cpc"⟩)
  let origin := Paragraph05.preamble
  let reference := articlePreparedWindows.referenceFor?
  let read := origin.directExportIdentityAt reference .amended2018
    `paragraph5.sentence1 .body (.sentence "5" 1 [])
  guard (read `cpcTerm == actual.cursor.objectId.toOption)
  let missing ← (registryFor [article1]).toOption
  let without ← (missing.atEdition key .amended2018).toOption
  let unresolved ← (query without `partyLeadership.party).toOption
  let .error .missingEvidence := unresolved.cursor.resolve `preamble.paragraph5.sentence1.cpcTerm | return false
  let .error .missingEvidence := unresolved.cursor.objectReference | return false
  return true) == some true

-- Direct structural identity is not a citation or an official judgement.
-- Use the actual source declaration plus its registered edition/printed address.
#guard (show Option Bool from do
  let origin := Paragraph05.preamble
  let ref := articlePreparedWindows.referenceFor?
  let owner := `paragraph5.sentence1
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
      references := .exported `paragraph5.sentence1.prcTerm :: row.grammar.references}})).isNone)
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
    let old ← (db.atEdition (bodyKey `paragraph11.sentence2) .enacted1982).toOption
    let current ← (db.atEdition (bodyKey `paragraph11.sentence2) e).toOption
    guard (old.record.site.identity == current.record.site.identity && old.ref != current.ref &&
      old.record.site.source.provision.edition == "1982-12-04" &&
      current.record.site.source.provision.edition == "2018-03-11" &&
      old.record.site.source.quotation != current.record.site.source.quotation &&
      !validate current old.record.site old.record.tree.rows)
    for (term, field, expected) in [(`equalStandingTerm, `equality, "cn.relation.ethnicEquality"),
        (`ethnicUnityTerm, `unity, "cn.relation.ethnicUnity"), (`mutualAssistanceTerm, `assistance, "cn.relation.ethnicMutualAssistance")] do
      let prior ← (old.term (`paragraph11.sentence2 ++ term)).toOption
      let hit ← (query current (`paragraph11.sentence2 ++ field)).toOption
      guard (prior.origin.objectId.toOption == some ⟨expected⟩ && hit.cursor.objectId.toOption == some ⟨expected⟩)
      guard (current.record.site.address == .sentence "11" 2 [] && current.ref != old.ref)
  return true
#guard supportedEditions.all fun e => durableTermSourcesAt e == some true

-- The linguistic relation orders actual reference situations; the
-- historical quotation's date is not the legal edition's effective date.
private def relativeTimeSourcesAt (e : Edition) : Option Bool := do
  let db ← registry.toOption
  let name := `paragraph2.sentence1
  let selected ← (db.atEdition (bodyKey name) e).toOption
  let actual ← (query selected (name ++ `transformPoliticalStructure)).toOption
  let frame ← (actual.cursor.predicateContentFor none).toOption
  let [relative] ← frame.relativeEventTimes.toOption | none
  guard (relative.marker.spelling == "以后" && relative.relation == .after &&
    relative.referencePredicates.isEmpty && relative.reference.spelling.contains '年')
  let history ← (db.atEdition (bodyKey `paragraph6.sentence1) e).toOption
  let actual ← (query history `paragraph6.sentence1.realizeTransition).toOption
  let frame ← (actual.cursor.predicateContentFor none).toOption
  let [relative] ← frame.relativeEventTimes.toOption | none
  let [prior] := relative.referencePredicates | none
  guard (relative.relation == .after && relative.marker.spelling == "以后" &&
    prior.predicate.spelling == "成立" && prior.subject.any (fun c => c.spelling == "中华人民共和国") &&
    prior.predicate.modality.isNone && frame.modal.isNone)
  return true
#guard supportedEditions.all fun e => relativeTimeSourcesAt e == some true

-- Qualitative meanings stay on their actual nominal heads. Neither
-- breadth nor solemn characterization decides a member roster or norm.
private def nominalQualitiesAt (e : Edition) : Option Bool := do
  let db ← registry.toOption
  for (owner,field,headName,spelling,meaning) in [
      (`paragraph3.sentence1,`transformativeCharacter,`historicalChange,"翻天覆地",
        CnLaw.Syntax.SourceAtomicMeaning.lexicalModifier .transformativeCharacter),
      (`paragraph3.sentence1,`evaluativeGreatness,`historicalChange,"伟大",.lexicalModifier .evaluativeGreatness),
      (`paragraph9.sentence1,`sacredCharacter,`territory,"神圣",.lexicalModifier .sacredCharacter),
      (`unityDuty,`sacredCharacter,`duty,"神圣",.lexicalModifier .sacredCharacter),
      (`paragraph10.sentence2,`broadScope,`unitedFront,"广泛",.lexicalModifier .broadScope)] do
    let selected ← (db.atEdition (bodyKey owner) e).toOption
    let expected ← (query selected (owner ++ field)).toOption
    let head ← (query selected (owner ++ headName)).toOption
    let host ← expected.cursor.parent?
    let [member] ← host.nominalSelections.toOption | none
    let markers ← member.lexicalModifiers.toOption
    guard (member.head.id == head.id && expected.cursor.spelling == spelling &&
      markers.any (fun marker => marker.marker.id == expected.id && marker.host.id == host.id &&
        marker.meaning == meaning) && expected.cursor.modality.isNone &&
      expected.cursor.objectReference.toOption.isNone)
    let [plain] ← head.cursor.nominalSelections.toOption | none
    guard (plain.lexicalModifiers.toOption.any List.isEmpty)
  return true
#guard supportedEditions.all fun e => nominalQualitiesAt e == some true

-- Lexical focus scopes over a selected proposition, including its actual
-- negation. Reading "still" is not establishing a continued positive event.
private def propositionFocusAt (e : Edition) : Option Bool := do
  let db ← registry.toOption
  for (owner,action,field,word,meaning) in [
    (`paragraph4.sentence2,`completeTask,`continuingRelevance,"还",
      CnLaw.Syntax.SourceAtomicMeaning.lexicalModifier .continuingRelevance),
    (`paragraph8.sentence1,`persistClassStruggle,`continuingRelevance,"还",.lexicalModifier .continuingRelevance),
    (`paragraph11.sentence3,`opposeLocalEthnicChauvinism,`additiveFocus,"也",.lexicalModifier .additiveFocus)] do
    let selected ← (db.atEdition (bodyKey owner) e).toOption
    let expected ← (query selected (owner ++ field)).toOption
    let act ← (query selected (owner ++ action)).toOption
    let host ← expected.cursor.parent?
    let frame ← (act.cursor.predicateContentFor none).toOption
    let markers ← frame.lexicalModifiers.toOption
    guard (markers.any (fun marker => marker.marker.id == expected.id && marker.host.id == host.id &&
      marker.meaning == meaning) && expected.cursor.spelling == word &&
      expected.cursor.modality.isNone && expected.cursor.objectReference.toOption.isNone)
    let negation ← (frame.roleMeanings .advmod (· == .operation .negation)).toOption
    if owner == `paragraph4.sentence2 then
      let expectedNegation ← (query selected (owner ++ `incompleteNegation)).toOption
      let [(actual,_)] := negation | none
      guard (actual.id == expectedNegation.id && actual.spelling == "没有" &&
        actual.parent?.any (·.id == host.id))
    else guard negation.isEmpty
  let selected ← (db.atEdition (bodyKey `paragraph11.sentence3) e).toOption
  let prior ← (query selected `paragraph11.sentence3.opposeMajorEthnicChauvinism).toOption
  let frame ← (prior.cursor.predicateContentFor none).toOption
  guard (frame.lexicalModifiers.toOption.any (fun rows =>
    !rows.any (·.meaning == .lexicalModifier .additiveFocus)))
  let state ← (db.atEdition (bodyKey `paragraph6.sentence3) e).toOption
  let expected ← (query state `paragraph6.sentence3.substantiveFocus).toOption
  let host ← expected.cursor.parent?
  let [copular] ← host.copularContents.toOption | none
  let [marker] ← copular.lexicalModifiers.toOption | none
  guard (marker.marker.id == expected.id && marker.host.id == host.id &&
    marker.meaning == .lexicalModifier .substantiveFocus &&
    copular.layout.copula.spelling == "即" && copular.layout.complement.spelling == "无产阶级专政" &&
    copular.layout.copula.modality.isNone && copular.predicateContent.toOption.isNone)
  return true
#guard supportedEditions.all fun e => propositionFocusAt e == some true

-- The paired prefix marks the reference clause, not a factual date or
-- its otherwise unresolved matrix actor. The two coordinated predicates
-- of the later relative share only their actual syntactic object.
private def scopedMarkersAt (e : Edition) : Option Bool := do
  let db ← registry.toOption
  let history ← (db.atEdition (bodyKey `paragraph5.sentence1) e).toOption
  let timing ← (query history `paragraph5.sentence1.afterExperience).toOption
  let scope ← timing.cursor.parent?
  let children ← scope.children
  let opening ← children.head?
  let [prior] ← scope.adverbialPredications.toOption | none
  guard (opening.spelling == "在" && opening.node.row.grammar.dependency == some .mark &&
    timing.cursor.spelling == "以后" && timing.cursor.binding.bind (·.meaning) == some (.eventTimeRelation .after) &&
    prior.predicate.spelling == "经历" && prior.subject.isNone &&
    prior.object.any (·.spelling == "长期的艰难曲折的武装斗争和其他形式的斗争"))
  let selected ← (db.atEdition (bodyKey `literalStruggleDuty) e).toOption
  let hostility ← (query selected `literalStruggleDuty.hostility).toOption
  let disruption ← (query selected `literalStruggleDuty.disrupt).toOption
  let target ← (query selected `literalStruggleDuty.socialistSystem).toOption
  let group ← hostility.cursor.parent?
  let clause ← group.parent?
  let [first,second] ← clause.relativePredications.toOption | none
  guard (first.predicate.id == hostility.id && second.predicate.id == disruption.id &&
    first.object.map Cursor.id == some target.id && second.object.map Cursor.id == some target.id &&
    first.subject.isNone && second.subject.isNone &&
    (group.children.getD []).any (fun c => c.spelling == "和"))
  return true
#guard supportedEditions.all fun e => scopedMarkersAt e == some true

-- Same historical founding event is cited, not a new factual date. The
-- experience clause has its own action and argument; no embedded actor is inferred.
private def historicalActionSourcesAt (e : Edition) : Option Bool := do
  let db ← registry.toOption
  let history ← (db.atEdition (bodyKey `paragraph5.sentence1) e).toOption
  let experience ← (query history `paragraph5.sentence1.experienceStruggle).toOption
  let object ← (query history `paragraph5.sentence1.experiencedStruggle).toOption
  let scope ← experience.cursor.parent?
  let [frame] ← scope.adverbialPredications.toOption | none
  guard (frame.predicate.id == experience.id && frame.object.map Cursor.id == some object.id &&
    frame.subject.isNone && experience.cursor.modality.isNone &&
    experience.cursor.actionIdentity.toOption == some ⟨"cn.preamble.experienceRevolutionaryStruggle"⟩ &&
    object.cursor.objectId.toOption == some ⟨"cn.preamble.revolutionaryStruggleAcrossForms"⟩ &&
    object.cursor.spelling == "长期的艰难曲折的武装斗争和其他形式的斗争")
  let later ← (db.atEdition (bodyKey `paragraph6.sentence1) e).toOption
  let founded ← (query later `paragraph6.sentence1.foundingReference).toOption
  let origin ← (history.term `paragraph5.sentence1.foundingEventTerm).toOption
  let actual ← (founded.cursor.resolve `preamble.paragraph5.sentence1.foundingEventTerm).toOption
  guard (founded.cursor.spelling == "成立" && origin.origin.spelling == "建立" &&
    actual.targetKey == bodyKey `paragraph5.sentence1 && actual.origin.id == origin.origin.id &&
    actual.target.edition == e && founded.cursor.actionIdentity.toOption == some ⟨"cn.preamble.establishPRC"⟩ &&
    founded.cursor.modality.isNone)
  let old ← (query later `paragraph6.sentence1.newDemocracy).toOption
  let modernConcept ← (query later `paragraph6.sentence1.ideology).toOption
  let a ← old.cursor.parent?
  let b ← modernConcept.cursor.parent?
  let (fromMarker,_) ← a.adposition .obl
  let (toMarker,_) ← b.adposition .obl
  guard (old.cursor.objectId.toOption == some ⟨"cn.constitution.newDemocracy"⟩ &&
    old.cursor.objectId.toOption != modernConcept.cursor.objectId.toOption &&
    fromMarker.binding.bind (·.meaning) == some (.participantRole .source) &&
    toMarker.binding.bind (·.meaning) == some (.participantRole .goal))
  let missing ← (registryFor [Paragraph06.preamble]).toOption
  let absent ← (missing.atEdition (bodyKey `paragraph6.sentence1) e).toOption
  let noOrigin ← (query absent `paragraph6.sentence1.foundingReference).toOption
  return noOrigin.cursor.actionIdentity.toOption.isNone
#guard supportedEditions.all fun e => historicalActionSourcesAt e == some true

-- A source-bound extremal assertion has no implicit numerical ranking.
-- The age-of-history cohort is not a claim of a unique oldest state,
-- nor a proof of a concrete state's membership. The legal effect clause
-- has an actual scale but no explicit comparison roster.
private def extremalSourcesAt (e : Edition) : Option Bool := do
  let db ← registry.toOption
  let history ← (db.atEdition (bodyKey `paragraph1.sentence1) e).toOption
  let high ← (query history `paragraph1.sentence1.extremalDegree).toOption
  let scale ← (query history `paragraph1.sentence1.comparisonScale).toOption
  let domain ← (query history `paragraph1.sentence1.comparisonDomain).toOption
  let quality ← (query history `paragraph1.sentence1.durationQuality).toOption
  let choice ← (query history `paragraph1.sentence1.cohortMembership).toOption
  let classHead ← (query history `paragraph1.sentence1.stateType).toOption
  let read ← high.cursor.extremalSource.toOption
  let some cohort := read.cohort | none
  guard (read.marker.id == high.id && read.direction == .upperExtremum &&
    read.head.id == classHead.id && read.scale.id == scale.id &&
    read.degreePredicate.id == quality.id && read.comparisonDomain.map Cursor.id == some domain.id &&
    cohort.marker.id == choice.id && cohort.kind == .cohortMember && cohort.whole.isNone &&
    cohort.head.id == classHead.id && cohort.scope.id == read.nominal.id &&
    scale.cursor.spelling == "历史" && domain.cursor.spelling == "世界上" &&
    high.cursor.spelling == "最" && quality.cursor.spelling == "悠久" && choice.cursor.spelling == "之一" &&
    classHead.cursor.objectReference.toOption == some (.organizationType ⟨"state"⟩))
  guard (scale.cursor.extremalSource.toOption.isNone && choice.cursor.extremalSource.toOption.isNone &&
    high.cursor.partitiveSource.toOption.isNone)
  let state ← (db.atEdition (bodyKey `constitutionStatus) e).toOption
  let highest ← (query state `constitutionStatus.legalExtremum).toOption
  let effect ← (query state `constitutionStatus.legalEffect).toOption
  let legal ← highest.cursor.extremalSource.toOption
  guard (legal.marker.id == highest.id && legal.head.id == effect.id && legal.scale.id == effect.id &&
    legal.degreePredicate.id == highest.id && highest.cursor.spelling == "最高" &&
    legal.comparisonDomain.isNone && legal.cohort.isNone && legal.direction == .upperExtremum &&
    highest.cursor.modality.isNone && effect.cursor.extremalSource.toOption.isNone)
  let territory ← (db.atEdition (bodyKey `paragraph9.sentence1) e).toOption
  let portion ← (query territory `paragraph9.sentence1.portionSelection).toOption
  let part ← (query territory `paragraph9.sentence1.part).toOption
  let whole ← (query territory `paragraph9.sentence1.territory).toOption
  let relation ← portion.cursor.partitiveSource.toOption
  return relation.marker.id == portion.id && relation.kind == .partitivePortion &&
    relation.head.id == part.id && relation.whole.map Cursor.id == some whole.id &&
    portion.cursor.extremalSource.toOption.isNone && whole.cursor.partitiveSource.toOption.isNone
#guard supportedEditions.all fun e => extremalSourcesAt e == some true

-- Independent mathematical controls, not findings of historical or legal
-- superiority. Tied extremal candidates need not be rejected, incomplete
-- evidence stays open, and an actual strictly better member defeats it.
open CnLaw.Organization in
#guard observeExtremal .established [1,2] true (fun _ => .established)
  (fun _ => .established) == .established
open CnLaw.Organization in
#guard observeExtremal .established [1,2] false (fun _ => .established)
  (fun _ => .established) == .undetermined
open CnLaw.Organization in
#guard observeExtremal .established [1,2] false (fun _ => .established)
  (fun i => if i == 2 then .negated else .established) == .negated
open CnLaw.Organization in
#guard observeExtremal .undetermined ([] : List Nat) false (fun _ => .undetermined)
  (fun _ => .undetermined) == .undetermined

-- Existential participation is a source assertion across actual
-- retained texts, not verified membership of any concrete organization.
private def participationExistenceAt (e : Edition) : Option Bool := do
  let db ← registry.toOption
  let selected ← (db.atEdition (bodyKey `paragraph10.sentence2) e).toOption
  let marker ← (query selected `paragraph10.sentence2.participationExists).toOption
  let participant ← (query selected `paragraph10.sentence2.democraticParties).toOption
  let other ← (query selected `paragraph10.sentence2.peoplesGroups).toOption
  let action ← (query selected `paragraph10.sentence2.participateFront).toOption
  let existence ← marker.cursor.existentialComplement.toOption
  let [content] := existence.content | none
  let actor ← content.subject
  let [first,second] ← actor.nominalSelections.toOption | none
  guard (marker.cursor.spelling == "有" && existence.marker.id == marker.id &&
    marker.cursor.modality.isNone && existence.modality.isNone &&
    first.head.id == participant.id && second.head.id == other.id &&
    first.head.id != second.head.id && content.predicate.id == action.id &&
    content.object.isNone && action.cursor.existentialComplement.toOption.isNone)
  return true
#guard supportedEditions.all fun e => participationExistenceAt e == some true

-- Circumstantial capability and deontic linguistic necessity are
-- actual auxiliary meanings, not a grant of permission or enactment
-- of an independently enforceable duty.
private def linguisticModalSourcesAt (e : Edition) : Option Bool := do
  let db ← registry.toOption
  let united ← (db.atEdition (bodyKey `paragraph10.sentence1) e).toOption
  let force ← (query united `paragraph10.sentence1.capabilityForce).toOption
  let flavor ← (query united `paragraph10.sentence1.capabilityFlavor).toOption
  let action ← (query united `paragraph10.sentence1.unite).toOption
  let scope ← force.cursor.parent?
  let [frame] ← scope.relativePredications.toOption | none
  let [actual] ← frame.linguisticModals.toOption | none
  guard (force.id == flavor.id && actual.marker.id == force.id &&
    actual.host.id == scope.id && frame.predicate.id == action.id &&
    actual.force == .possibility && actual.flavor == .circumstantial &&
    force.cursor.spelling == "可以" && force.cursor.modality.isNone)
  let selected ← (db.atEdition (bodyKey `paragraph11.sentence3) e).toOption
  for (predicate,forceName,flavorName) in [
    (`opposeMajorEthnicChauvinism,`majorModalForce,`majorModalFlavor),
    (`opposeLocalEthnicChauvinism,`localModalForce,`localModalFlavor)] do
    let act ← (query selected (`paragraph11.sentence3 ++ predicate)).toOption
    let force ← (query selected (`paragraph11.sentence3 ++ forceName)).toOption
    let flavor ← (query selected (`paragraph11.sentence3 ++ flavorName)).toOption
    let host ← force.cursor.parent?
    let frame ← (act.cursor.predicateContentFor none).toOption
    let [actual] ← frame.linguisticModals.toOption | none
    guard (force.id == flavor.id && actual.marker.id == force.id && actual.host.id == host.id &&
      actual.force == .necessity && actual.flavor == .deontic &&
      force.cursor.spelling == "要" && frame.modal.isNone && force.cursor.modality.isNone)
  return true
#guard supportedEditions.all fun e => linguisticModalSourcesAt e == some true

end CheckPreamble
