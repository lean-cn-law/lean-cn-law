-- @audit-tag norm-projections
import CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionSovereignty
import CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionResources
import CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionCollective
import CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionEconomy
import CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionOrganization
import CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionEthnicRelations
import CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionRuleOfLaw
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Kernel.Syntax.Compiler.StaticRoster
import CnLawNormVerify.Adapter
import CnLaw.Kernel.Metadata.Declarations
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«006-EconomicSystem»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«007-StateOwnershipEconomy»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«008-CollectiveEconomy»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«009-NaturalResources»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«010-Land»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«011-NonPublicEconomy»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«012-PublicProperty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«014-EconomicDevelopment»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«015-EconomicOrder»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«016-StateEnterprise»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«017-CollectiveEnterprise»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«018-ForeignInvestment»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«019-Education»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«020-ScienceAndTechnology»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«021-HealthAndSports»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«022-CultureAndHeritage»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«023-ProfessionalTalent»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«024-CivicEducation»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«025-PopulationPolicy»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«026-Environment»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«027-PublicService»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«028-PublicOrder»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«029-NationalDefense»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«031-SpecialAdministrativeRegions»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«032-ForeignPersons»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«033-CitizenshipAndRights»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«034-ElectoralRights»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«037-PersonalFreedom»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«035-PoliticalFreedoms»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«036-ReligiousFreedom»
import CnLawNational.N.Constitution.S001
import CnLawNational.S.Constitution.S001

open CnLaw.Semantics.Constitution.Tests.Sources

/-! Test the Article 3 projections against the independent national snapshot,
not a second extraction from the author tree. -/
namespace CnLawNormVerify.ConstitutionProjectionTests

open CnLaw.Semantics.Constitution.Tests.Adapters

open CnLaw.LegalModel

private def source : Snapshot :=
  { law := "cn_01_001", edition := "2018-03-11", items := CnLawNational.N.Constitution.S001.items }

open CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.GeneralPrinciple

#guard snapshotMatchesSource source CnLawNational.S.Constitution.S001.statute "2018-03-11"

section
open CnLawNormVerify.ArticleAlignment CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionSovereignty

private def reviewed2 := [holder,organs,matters]

#guard reviewedVerdicts article2 reviewed2 source == [.agrees,.differs,.agrees]
#guard reviewedVerdicts article2 [holder,organs,organs,matters] source == [.agrees,.unavailable,.agrees]
#guard reviewed2.all fun b =>
  (CnLawNormVerify.CheckedSentence.regressions b source).all id &&
  (CnLawNormVerify.CheckedSentence.checkedEvidence b source).map (·.aspect) == [.enumeration]
#guard organs.review.kind == .definition &&
  (CnLawNormVerify.CheckedSentence.checkedEvidence organs source).map (·.record.kind) == [.power]
#guard (CnLawNormVerify.CheckedSentence.checkedEvidence
  { organs with review := { organs.review with scope := .sentence } } source).isEmpty

end

section
open CnLawNormVerify.ArticleAlignment CnLaw.Objects
open CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionOrganization

#guard reviewedVerdicts article3 [centralism,representatives,accountability,division] source ==
  [.agrees,.agrees,.agrees,.agrees]
#guard (CheckedSentence.regressions accountability source).all id

private def checkAccountability (repeatDuty : Bool) : Option Bool := do
  let db ← (HistoricalCorpus.registryFor ConstitutionOrganization.reviewInputs).toOption
  let s ← (db.atEdition (article3.key `stateOrganAccountability) .amended2018).toOption
  let root := (← (query s `stateOrganAccountability).toOption).cursor
  let [subject,predicate,_] ← root.children | none
  let organs ← (← subject.coordination).members.mapM fun c => do (← c.binding).referent
  let verbs ← (← predicate.children).filterMapM fun c => do
    if c.node.row.grammar.category != .lex .VERB then return none
    return some (← (← c.children).getLast?.bind Cursor.identity)
  let .aligned [record] := align source s.record.site.source | none
  let names := [("国家行政机关","prc.state_administrative_organ"),("监察机关","prc.supervision_organ"),
    ("审判机关","prc.people_court"),("检察机关","prc.people_procuratorate")]
  let decode := fun (text : String) => (text.splitOn "、").mapM fun label => do
    return ObjectRef.category ⟨"cn.classification.state-organ"⟩ ⟨← names.lookup label⟩
  let statement := "都由人民代表大会产生，对它负责，受它监督"
  let parts := fun (text : String) => do
    guard (text == statement)
    let ids := if repeatDuty then List.replicate 3 "accountableToCongress"
      else ["formedByCongress","accountableToCongress","supervisedByCongress"]
    return ids.map fun id => ObjectId.ofString ("cn.constitution.art3." ++ id)
  let actors := fun values => compareEnumeratedRecord record .procedure "" [] [] decode values (.subject statement)
  let duties := fun values => compareEnumeratedRecord record .procedure
    "国家行政机关、监察机关、审判机关、检察机关" [] [] parts values
  return actors organs == some true && duties verbs == some true &&
    organs.all (fun org => actors (organs.erase org) == some false) &&
    verbs.all (fun verb => duties (verbs.erase verb) == some false)

#guard checkAccountability false == some true
#guard checkAccountability true == some false
end

-- Article 4: the seven exact independent records have the expected text-level
-- effects. The extracted "who" of the prohibition is its protected target,
-- not evidence identifying the person or authority committing the conduct.
open CnLaw.Semantics.Constitution.EthnicRelations in
private def article4Texts :=
  ((CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSitesAt
    [article4] article4 .amended2018).getD []).map (·.source.quotation)

private def article4National := source.items.filter fun row =>
  row.loc.sec.articleId == .ordinary 4 && row.read && row.loc.valid

private def article4Records := article4National.flatMap (·.rules)

#guard article4National.map (·.loc.path) == ["1", "2", "3", "4"]
#guard article4Records.map (·.quote) == article4Texts
#guard article4Records.map (·.kind) ==
  [.purpose, .duty, .prohibition, .duty, .power, .definition, .right]
#guard (article4Records.find? (·.kind == .prohibition)).any (·.who == "任何民族")
#guard (article4Records.find? (·.kind == .right)).any (·.who == "各民族")

-- Keep unsupported sentences visible, even with absent or ambiguous input.
section
open CnLawNormVerify.ArticleAlignment CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionEthnicRelations
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.EthnicRelations CnLaw.Syntax.Static

private def reviews4 := [equality,protection,assistance,areas,freedoms]
private def verdicts4 (base : Snapshot) := reviewedVerdicts article4 reviews4 base

-- No agent can be inferred from the target of a prohibition or the
-- territory to which the independent record attributes an exercise.
#guard (show Option Bool from do
  let db ← (HistoricalCorpus.registryFor ConstitutionEthnicRelations.inputs).toOption
  let s ← (db.atEdition (article4.key `ethnicConductBans) .amended2018).toOption
  let src := s.record.site.source
  let .aligned [r] := align source src | none
  let target := (← (query s `ethnicConductBans.targetedRule).toOption).cursor
  let group ← target.projectedGroup
  let [scope] := group.modifiers | none
  let protectedGroup := (← (query s `ethnicConductBans.protectedCommunity).toOption).cursor
  let link ← (protectedGroup.resolve `ethnicEquality.communityTerm).toOption
  let universal := (← (query s `ethnicConductBans.targetScope).toOption).cursor
  let targeting := (← (query s `ethnicConductBans.targetedModality).toOption).cursor
  let division := (← (query s `ethnicConductBans.divisionModality).toOption).cursor
  let acts := (← (query s `ethnicConductBans.divisionRule).toOption).cursor
  let first ← targeting.parent?
  let second ← division.parent?
  guard (targeting.modality == some .prohibition && division.modality == some .prohibition &&
    first.id < second.node.start && (← target.parent?).id == first.id &&
    second.node.start ≤ acts.node.start && acts.id < second.id &&
    scope.node.row.grammar.dependency == some .nmod &&
    scope.node.start ≤ universal.id && universal.id < protectedGroup.id && protectedGroup.id < scope.id &&
    (← universal.binding).meaning == some (.quantifier .universal) &&
    link.origin.identity.map (·.key) == some "cn.constitution.art4.ethnicCommunities" &&
    (group.members.mapM Cursor.identity).map (List.map CnLaw.Objects.ObjectId.key) ==
      some ["cn.constitution.art4.discrimination","cn.constitution.art4.oppression"])
  for member in group.members do
    guard (((← group.modifiersFor member).map (·.id)) == [scope.id])
  return r == ({
    kind := .prohibition, who := "任何民族",
    what := (src.quotation.dropEnd 1).toString, quote := src.quotation } : CnLaw.Norm)).getD false

#guard (show Option Bool from do
  let db ← (HistoricalCorpus.registryFor ConstitutionEthnicRelations.inputs).toOption
  let s ← (db.atEdition (article4.key `regionalAutonomy) .amended2018).toOption
  let src := s.record.site.source
  let .aligned [r] := align source src | none
  let atField := fun (name : Lean.Name) => ((query s (`regionalAutonomy ++ name)).toOption.map (·.cursor))
  let [topic,exercise,_] ← (← atField Lean.Name.anonymous).children | none
  let [relative,place] ← topic.children | none
  let [_,concentration,_] ← relative.children | none
  let [_,_,establish,_,use] ← exercise.children | none
  let [_,organPhrase] ← establish.children | none
  let [_,powerPhrase] ← use.children | none
  let organ ← organPhrase.nominalHead.toOption
  let power ← powerPhrase.nominalHead.toOption
  guard (organPhrase.spelling == "自治机关" && powerPhrase.spelling == "自治权" &&
    place.id == (← atField `place).id && concentration.id == (← atField `concentration).id &&
    relative.node.row.grammar.adjunction && (exercise.role .nsubj).isNone &&
    organ.id == (← atField `organRole).id && power.id == (← atField `autonomyPower).id &&
    organ.objectReference.toOption == some (.category ⟨"cn.classification.state-organ"⟩
      ⟨"prc.ethnic_autonomous_area.autonomy_organ"⟩) &&
    power.identity.map (·.key) == some "cn.constitution.art4.autonomyPower")
  return r == ({
    kind := .power, who := "各少数民族聚居的地方",
    what := "实行区域自治，设立自治机关，行使自治权", quote := src.quotation } : CnLaw.Norm)).getD false

private def firstFive : List Result := [.agrees, .agrees, .unavailable, .agrees, .unavailable]
private def expected4 := firstFive ++ [.agrees,.agrees]

#guard verdicts4 source == expected4
#guard (reviewedVerdicts article4 (reviews4.map fun b =>
  { b with review := { b.review with effects := [] } }) source).all (· == .unavailable)
#guard (reviewedVerdicts article4 (reviews4.map fun b =>
  { b with review := { b.review with effects := b.review.effects ++ b.review.effects } }) source).all
    (· == .unavailable)

private def repeatedBranch (name : Lean.Name) (count : Nat) :=
  let altered := { freedoms.review with effects := List.replicate count name }
  reviewedVerdicts article4 [equality,protection,assistance,areas,{ freedoms with review := altered }] source

#guard [`culturalFreedoms.languageModality,`culturalFreedoms.customsModality].all fun name =>
  [1,2,3].all fun n => repeatedBranch name n == firstFive ++ [.agrees,.unavailable]
#guard reviewedVerdicts article4 (reviews4.reverse.map fun b =>
  { b with review := { b.review with effects := b.review.effects.reverse } }) source == expected4
#guard reviewedVerdicts article4 [] source == List.replicate 7 .unavailable
#guard reviewedVerdicts article4 (reviews4 ++ reviews4) source == List.replicate 7 .unavailable
#guard verdicts4 { source with edition := "2004-03-14" } == List.replicate 7 .unavailable
#guard (HistoricalCorpus.supportedEditions.filter (· != .amended2018)).all fun e =>
  (HistoricalCorpus.indexed article4 e).any fun sites => sites.all fun site =>
    align source site.source == .positionUnavailable .unavailableEdition

private def changeRecord4 (quote : String) (alter : CnLaw.Norm → List CnLaw.Norm) : Snapshot :=
  { source with items := source.items.map fun item =>
      if item.loc.sec.articleId == .ordinary 4 then
        { item with rules := item.rules.flatMap fun rule => if rule.quote == quote then alter rule else [rule] }
      else item }

#guard verdicts4 (changeRecord4 areas.source.quotation (fun r => [r, r])) ==
  firstFive ++ [.unavailable, .agrees]
#guard verdicts4 (changeRecord4 freedoms.source.quotation (fun _ => [])) ==
  firstFive ++ [.agrees, .unavailable]
#guard verdicts4 (changeRecord4 freedoms.source.quotation (fun r => [{ r with kind := .duty }])) ==
  firstFive ++ [.agrees, .differs]
#guard verdicts4 (changeRecord4 areas.source.quotation (fun r => [{ r with who := "自治机关" }])) ==
  firstFive ++ [.differs, .agrees]

#guard verdicts4 (changeRecord4 equality.source.quotation (fun r => [{ r with kind := .permission }])) ==
  expected4.set 0 .differs
#guard verdicts4 (changeRecord4 protection.source.quotation (fun r => [{ r with who := "各少数民族" }])) ==
  expected4.set 1 .differs
#guard verdicts4 (changeRecord4 assistance.source.quotation (fun r =>
  [{ r with what := r.what.replace "少数民族地区" "民族自治地方" }])) == expected4.set 3 .differs
#guard verdicts4 (changeRecord4 assistance.source.quotation (fun r =>
  [{ r with cond := ["特点和需要"] }])) == expected4.set 3 .differs
#guard verdicts4 (changeRecord4 protection.source.quotation (fun _ => [])) ==
  expected4.set 1 .unavailable
#guard [(`ethnicEquality.principle, 0), (`protectionAndRelations.responsibility, 1),
    (`minorityDevelopment.responsibility, 3)].all fun (key, i) =>
  let without := reviews4.map fun b =>
    { b with review := { b.review with effects := b.review.effects.filter (· != key) } }
  reviewedVerdicts article4 without source == expected4.set i .unavailable

#guard (show Option Bool from do
  let db ← (HistoricalCorpus.registryFor ConstitutionEthnicRelations.inputs).toOption
  let s ← (db.atEdition (article4.key `protectionAndRelations) .amended2004).toOption
  return s.record.site.source.quotation != protection.source.quotation).getD false

end

-- Article 5: compare the actual archived paragraph locations and source text.
-- Extraction calls the accountability clause a penalty; the reviewed model
-- emits only the duty to pursue responsibility, with no sanction supplied.
open CnLaw.Semantics.Constitution.RuleOfLaw in
private def article5Texts :=
  ((CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSitesAt
    [article5] article5 .amended2018).getD []).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article5National := source.items.filter fun row =>
  row.loc.sec.articleId == .ordinary 5 && row.read && row.loc.valid

private def article5Records := article5National.flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article5National.map (·.loc.path) == ["1", "2", "3", "4", "5"]
#guard article5Records.map (fun (p, rule) => (p, rule.quote)) == article5Texts
#guard article5Records.map (·.2.kind) ==
  [.purpose, .duty, .prohibition, .duty, .penalty, .prohibition]

#guard (show Option Bool from do
  let db ← (HistoricalCorpus.registryFor ConstitutionRuleOfLaw.reviewInputs).toOption
  let s ← (db.atEdition (RuleOfLaw.article5.key `accountability) .amended2018).toOption
  let plan ← (interpret (← (query s `accountability).toOption)).toOption
  let effect := (← (query s `accountability.modality).toOption).cursor
  let some .duty := effect.modality | none
  let rule := plan.toRule CnLaw.NKind.duty
  let .ok .duty := rule.conclusion (fun key =>
    if key == `accountability.laws then .established else .negated) | none
  return true).getD false

section
open CnLawNormVerify.ArticleAlignment CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionRuleOfLaw
open CnLaw.Semantics.Constitution.RuleOfLaw

private def compiled5 := [governance,unity,supremacy,compliance,pursuit,privilege]
private def answers5 (base : Snapshot) (bindings := compiled5) :=
  reviewedVerdicts article5 bindings base
private def expected5 : List Result := [.agrees, .agrees, .agrees, .agrees, .differs, .agrees]
private def change5 (quote : String) (alter : CnLaw.Norm → List CnLaw.Norm) : Snapshot :=
  { source with items := source.items.map fun item =>
      if item.loc.sec.articleId == .ordinary 5 then
        { item with rules := item.rules.flatMap fun rule => if rule.quote == quote then alter rule else [rule] }
      else item }

#guard answers5 source == expected5
#guard (answers5 { source with edition := "2004-03-14" }) == List.replicate 6 .unavailable
#guard answers5 source [] == List.replicate 6 .unavailable
#guard answers5 source (compiled5 ++ compiled5) == List.replicate 6 .unavailable
#guard answers5 (change5 compliance.source.quotation (fun r => [{ r with who := "个人" }])) ==
  expected5.set 3 .differs
#guard answers5 (change5 privilege.source.quotation (fun r => [{ r with kind := .permission }])) ==
  expected5.set 5 .differs
#guard answers5 (change5 supremacy.source.quotation (fun r => [{ r with what := "不得同法律相抵触" }])) ==
  expected5.set 2 .differs
#guard answers5 (change5 governance.source.quotation (fun _ => [])) == expected5.set 0 .unavailable
#guard answers5 (change5 unity.source.quotation (fun r => [r,r])) == expected5.set 1 .unavailable
#guard answers5 source (compiled5.map fun b =>
  { b with review := { b.review with effects := b.review.effects.filter (· != `complianceDuty.modality) } }) ==
  expected5.set 3 .unavailable

-- Preserve both differences, including the quantifier in the actual subject.
#guard (CnLawNormVerify.CheckedSentence.regressions pursuit source).all id
#guard pursuit.review.kind == .duty && (CnLawNormVerify.CheckedSentence.checkedEvidence pursuit source).isEmpty
#guard answers5 (change5 pursuit.source.quotation (fun r => [{ r with kind := .duty }])) == expected5
#guard answers5 (change5 pursuit.source.quotation (fun r => [{ r with who := "一切违反宪法和法律的行为" }])) == expected5
#guard answers5 (change5 pursuit.source.quotation (fun r =>
  [{ r with kind := .duty, who := "一切违反宪法和法律的行为" }])) == expected5.set 4 .agrees

end

open CnLaw.Semantics.Constitution.EconomicSystem in
private def article6Texts :=
  ((CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSitesAt
    [article6] article6 .amended2018).getD []).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article6National := source.items.filter fun row =>
  row.loc.sec.articleId == .ordinary 6 && row.read && row.loc.valid

private def article6Records := article6National.flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article6National.map (·.loc.path) == ["1", "2"]
#guard article6Records.map (fun (p, rule) => (p, rule.quote)) == article6Texts
#guard article6Records.map (·.2.kind) == [.definition, .purpose, .purpose]
#guard article6Records.map (·.2.cond) == [[], [], ["在社会主义初级阶段"]]

open CnLaw.Semantics.Constitution.StateOwnershipEconomy in
private def article7Texts :=
  ((CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSitesAt
    [article7] article7 .amended2018).getD []).map
    (·.source.quotation)

private def article7National := source.items.filter fun row =>
  row.loc.sec.articleId == .ordinary 7 && row.read && row.loc.valid

#guard article7National.map (·.loc.path) == ["1"]
#guard (article7National.flatMap (·.rules)).map (·.quote) == article7Texts
#guard (article7National.flatMap (·.rules)).map (·.kind) == [.definition, .duty]
#guard (article7National.flatMap (·.rules)).map (·.who) == ["国有经济", "国家"]

open CnLaw.Semantics.Constitution.CollectiveEconomy in
private def article8Texts :=
  ((CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSitesAt
    [article8] article8 .amended2018).getD []).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article8National := source.items.filter fun row =>
  row.loc.sec.articleId == .ordinary 8 && row.read && row.loc.valid

private def article8Records := article8National.flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article8Records.map (fun (p, rule) => (p, rule.quote)) == article8Texts
#guard article8Records.map (·.2.kind) == [.definition, .definition, .right, .definition, .duty]
#guard article8Records.map (·.2.cond) == [[], [], ["在法律规定的范围内"], [], []]

open CnLaw.Semantics.Constitution.NaturalResources in
private def article9Texts :=
  ((CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSitesAt
    [article9] article9 .amended2018).getD []).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article9National := source.items.filter fun row =>
  row.loc.sec.articleId == .ordinary 9 && row.read && row.loc.valid

private def article9Records := article9National.flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article9Records.map (fun (p, rule) => (p, rule.quote)) == article9Texts
#guard article9Records.map (·.2.kind) == [.definition, .duty, .prohibition]
#guard article9Records.all (·.2.cond.isEmpty)
#guard (article9Records.find? (·.2.kind == .prohibition)).any
  (·.2.who == "任何组织或者个人")

open CnLaw.Semantics.Constitution.Land in
private def article10Texts :=
  ((CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSitesAt
    [article10] article10 .amended2018).getD []).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article10Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 10 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article10Records.map (fun (p, rule) => (p, rule.quote)) == article10Texts
#guard article10Records.map (·.2.kind) ==
  [.definition, .definition, .power, .prohibition, .permission, .duty]
#guard article10Records.map (·.2.cond) ==
  [[], [], ["为了公共利益的需要", "依照法律规定"], [], ["依照法律的规定"], []]

open CnLaw.Semantics.Constitution.NonPublicEconomy in
private def article11Texts :=
  ((CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSitesAt
    [article11] article11 .amended2018).getD []).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article11Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 11 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article11Records.map (fun (p, rule) => (p, rule.quote)) == article11Texts
#guard article11Records.map (·.2.kind) == [.definition, .duty, .duty]
#guard article11Records.map (·.2.cond) == [["在法律规定范围内"], [], []]

open CnLaw.Semantics.Constitution.PublicProperty in
private def article12Texts :=
  ((CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSitesAt
    [article12] article12 .amended2018).getD []).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article12Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 12 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article12Records.map (fun (p, rule) => (p, rule.quote)) == article12Texts
#guard article12Records.map (·.2.kind) == [.purpose, .duty, .prohibition]
#guard article12Records.all (·.2.cond.isEmpty)
#guard (article12Records.find? (·.2.kind == .prohibition)).any (·.2.who == "任何组织或者个人")

open CnLaw.Semantics.Constitution.PrivateProperty in
private def article13Texts :=
  ((CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSitesAt
    [article13] article13 .amended2018).getD []).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article13Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 13 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article13Records.map (fun (p, rule) => (p, rule.quote)) == article13Texts
#guard article13Records.map (·.2.kind) == [.right, .duty, .power]
-- The raw extraction retains the legal-basis words in the quoted duties/power,
-- but lists only public need as a separate condition. The model checks both.
#guard article13Records.map (·.2.cond) == [[], [], ["为了公共利益的需要"]]

open CnLaw.Semantics.Constitution.EconomicDevelopment in
private def article14Texts :=
  ((CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSitesAt
    [article14] article14 .amended2018).getD []).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article14Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 14 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article14Records.map (fun (p, rule) => (p, rule.quote)) == article14Texts
#guard article14Records.map (·.2.kind) == [.purpose, .purpose, .purpose, .duty]
#guard article14Records.all (·.2.cond.isEmpty)

open CnLaw.Semantics.Constitution.EconomicOrder in
private def article15Texts :=
  ((CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSitesAt
    [article15] article15 .amended2018).getD []).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article15Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 15 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article15Records.map (fun (p, rule) => (p, rule.quote)) == article15Texts
#guard article15Records.map (·.2.kind) == [.purpose, .duty, .prohibition]
#guard article15Records.all (·.2.cond.isEmpty)
#guard (article15Records.find? (·.2.kind == .prohibition)).any (·.2.who == "任何组织或者个人")

open CnLaw.Semantics.Constitution.StateEnterprise in
private def article16Texts :=
  ((CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSitesAt
    [article16] article16 .amended2018).getD []).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article16Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 16 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article16Records.map (fun (p, rule) => (p, rule.quote)) == article16Texts
#guard article16Records.map (·.2.kind) == [.right, .duty]
#guard article16Records.map (·.2.cond) == [["在法律规定的范围内"], ["依照法律规定"]]
#guard article16Records.all (·.2.who == "国有企业")

open CnLaw.Semantics.Constitution.CollectiveEnterprise in
private def article17Texts :=
  ((CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSitesAt
    [article17] article17 .amended2018).getD []).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article17Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 17 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article17Records.map (fun (p, rule) => (p, rule.quote)) == article17Texts
#guard article17Records.map (·.2.kind) == [.right, .duty]
#guard article17Records.map (·.2.cond) == [["在遵守有关法律的前提下"], []]
#guard article17Records.all (·.2.who == "集体经济组织")

open CnLaw.Semantics.Constitution.ForeignInvestment in
private def article18Texts :=
  ((CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSitesAt
    [article18] article18 .amended2018).getD []).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article18Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 18 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article18Records.map (fun (p, rule) => (p, rule.quote)) == article18Texts
#guard article18Records.map (·.2.kind) == [.permission, .duty, .right]
#guard article18Records.map (·.2.cond) == [["依照中华人民共和国法律的规定"], [], []]
#guard (article18Records.find? (·.2.kind == .duty)).map (·.2.who) ==
  (article18Records.find? (·.2.kind == .right)).map (·.2.who)

open CnLaw.Semantics.Constitution.Education in
private def article19Texts :=
  ((CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSitesAt
    [article19] article19 .amended2018).getD []).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article19Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 19 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article19Records.map (fun (p, rule) => (p, rule.quote)) == article19Texts
#guard article19Records.map (·.2.kind) == [.duty, .duty, .duty, .permission, .duty]
#guard article19Records.map (·.2.cond) == [[], [], [], ["依照法律规定"], []]
-- Extraction calls the encouragement a permission. The typed model preserves
-- the state's support and the legal-basis condition without granting a license.
#guard (show Option Bool from do
  let db ← (HistoricalCorpus.registryFor [Education.article19]).toOption
  let s ← (db.atEdition (Education.article19.key `encourageSocialEducation) .amended2018).toOption
  let support := (← (query s `encourageSocialEducation.support).toOption).cursor
  return support.node.row.grammar.dependency == some .ccomp && support.modality == some .purpose).getD false

open CnLaw.Semantics.Constitution.ScienceAndTechnology in
private def article20Texts :=
  ((CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSitesAt
    [article20] article20 .amended2018).getD []).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article20Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 20 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article20Records.map (fun (p, rule) => (p, rule.quote)) == article20Texts
#guard article20Records.map (·.2.kind) == [.duty]
#guard article20Records.all (fun r => r.2.cond.isEmpty && r.2.who == "国家")

open CnLaw.Semantics.Constitution.HealthAndSports in
private def article21Texts :=
  ((CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSitesAt
    [article21] article21 .amended2018).getD []).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article21Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 21 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article21Records.map (fun (p, rule) => (p, rule.quote)) == article21Texts
#guard article21Records.map (·.2.kind) == [.duty, .duty]
#guard article21Records.all (fun r => r.2.cond.isEmpty && r.2.who == "国家")

open CnLaw.Semantics.Constitution.CultureAndHeritage in
private def article22Texts :=
  ((CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSitesAt
    [article22] article22 .amended2018).getD []).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article22Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 22 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article22Records.map (fun (p, rule) => (p, rule.quote)) == article22Texts
#guard article22Records.map (·.2.kind) == [.duty, .duty]
#guard article22Records.all (fun r => r.2.cond.isEmpty && r.2.who == "国家")

open CnLaw.Semantics.Constitution.ProfessionalTalent in
private def article23Texts :=
  ((CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSitesAt
    [article23] article23 .amended2018).getD []).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article23Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 23 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article23Records.map (fun (p, rule) => (p, rule.quote)) == article23Texts
#guard article23Records.map (·.2.kind) == [.duty]
#guard article23Records.all (fun r => r.2.cond.isEmpty && r.2.who == "国家")

open CnLaw.Semantics.Constitution.CivicEducation in
private def article24Texts :=
  ((CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSitesAt
    [article24] article24 .amended2018).getD []).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article24Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 24 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article24Records.map (fun (p, rule) => (p, rule.quote)) == article24Texts
#guard article24Records.map (·.2.kind) == [.duty, .duty]
#guard article24Records.all (fun r => r.2.cond.isEmpty && r.2.who == "国家")

open CnLaw.Semantics.Constitution.PopulationPolicy in
private def article25Texts :=
  ((CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSitesAt
    [article25] article25 .amended2018).getD []).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article25Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 25 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article25Records.map (fun (p, rule) => (p, rule.quote)) == article25Texts
#guard article25Records.map (·.2.kind) == [.purpose]
#guard article25Records.all (fun r => r.2.cond.isEmpty && r.2.who == "国家")

open CnLaw.Semantics.Constitution.Environment in
private def article26Texts :=
  ((CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSitesAt
    [article26] article26 .amended2018).getD []).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article26Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 26 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article26Records.map (fun (p, rule) => (p, rule.quote)) == article26Texts
#guard article26Records.map (·.2.kind) == [.duty, .duty]
#guard article26Records.all (fun r => r.2.cond.isEmpty && r.2.who == "国家")

open CnLaw.Semantics.Constitution.PublicService in
private def article27Texts :=
  ((CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSitesAt
    [article27] article27 .amended2018).getD []).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article27Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 27 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article27Records.map (fun (p, rule) => (p, rule.quote)) == article27Texts
#guard article27Records.all (·.2.kind == .duty)
#guard article27Records.map (·.2.cond) == [[], [], ["就职时"]]

open CnLaw.Semantics.Constitution.PublicOrder in
private def article28Texts :=
  ((CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSitesAt
    [article28] article28 .amended2018).getD []).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article28Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 28 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article28Records.map (fun (p, rule) => (p, rule.quote)) == article28Texts
#guard article28Records.map (·.2.kind) == [.duty]
#guard article28Records.all (fun r => r.2.cond.isEmpty && r.2.who == "国家")

open CnLaw.Semantics.Constitution.NationalDefense in
private def article29Texts :=
  let rows := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSitesAt
    [article29] article29 .amended2018).getD []
  ["1", "2"].map fun p =>
    (p, String.join ((rows.filter (·.source.provision.paragraph == p)).map (·.source.quotation)))

private def article29Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 29 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

-- The independent record quotes both first-paragraph sentences as one purpose.
#guard article29Records.map (fun (p, rule) => (p, rule.quote)) == article29Texts
#guard article29Records.map (·.2.kind) == [.purpose, .duty]
#guard article29Records.all (·.2.cond.isEmpty)

section Article30
open CnLaw.Objects

@[legal_auxiliary "第30条 Norm 与正式树的引句对照"]
private def article30Texts :=
  let rows := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSitesAt
    [article30] article30 .amended2018).getD []
  ["1", "2", "3"].map fun p =>
    (p, String.join ((rows.filter (fun r =>
      r.source.provision.paragraph == p || r.source.provision.paragraph.startsWith (p ++ "."))).map
        (·.source.quotation)))

@[legal_auxiliary "查找第30条已读且定位有效的独立 Norm 记录"]
private def article30Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 30 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article30Records.map (fun (p, rule) => (p, rule.quote)) == article30Texts
#guard article30Records.map (·.2.kind) == [.definition, .definition, .definition]

-- This vocabulary belongs to the independent decoder. It must not read the
-- identifiers from the formal tree it checks.
@[legal_auxiliary "将第30条独立 Norm 词项解码为带体系的分类引用"]
private def divisionCategory (key : String) : ObjectRef :=
  .category ⟨"cn.classification.administrative-division"⟩
    (ObjectId.ofString ("cn.category.administrative-division." ++ key))

@[legal_auxiliary "解码第30条首款与次款列明的区划名称"]
private def decodeDivisionName (word : String) : Option ObjectRef :=
  let names := [("省", "province"), ("自治区", "autonomous-region"), ("直辖市", "municipality"),
    ("自治州", "autonomous-prefecture"), ("县", "county"), ("自治县", "autonomous-county"),
    ("市", "city"), ("乡", "township"), ("民族乡", "ethnic-township"), ("镇", "town"),
    ("区", "municipal-district")]
  (names.lookup word).map divisionCategory

@[legal_auxiliary "保留第30条首款的印刷项号、父类与子类"]
private def decodeNumberedDivisions (text : String) :
    Option (List (Nat × Option ObjectRef × ObjectRef)) := do
  let body ← text.dropPrefix? "行政区域划分如下："
  let numbered ← (body.toString.splitOn "；").mapM fun group => do
    let markers : List (String × Nat) := [("（一）", 1), ("（二）", 2), ("（三）", 3)]
    let (mark, number) ← markers.find? (fun mark => group.startsWith mark.1)
    let [parentsText, childrenText] := (group.drop mark.length).toString.splitOn "分为" | none
    let parents ← if parentsText == "全国" then some [none]
      else (parentsText.splitOn "、").mapM (fun word => (decodeDivisionName word).map some)
    let children ← (childrenText.splitOn "、").mapM decodeDivisionName
    return (number, parents.flatMap (fun parent => children.map (fun child => (number, parent, child))))
  guard (numbered.map Prod.fst == [1, 2, 3])
  return numbered.flatMap Prod.snd

@[legal_auxiliary "从第30条首款三个正式节点提取项号及上下级类别"]
-- The actual state identity is declared at its first source in the
-- unnumbered body. This intentionally small positive registry includes
-- that owner, while the independent decoder and all mutation cases stay
-- exactly the same.
private def divisionSource := HistoricalCorpus.registryFor
  [GeneralPrinciple.article1,article30,CnLaw.Semantics.Constitution.Preamble.Paragraph05.preamble]

private def divisionSystem : Option ObjectId := do
  let db ← divisionSource.toOption
  let s ← (db.atEdition (article30.key `divisionOutline) .amended2018).toOption
  (← (query s `divisionOutline.system).toOption).cursor.identity

private def numberedDivisions (system : ObjectId) :
    Option (List (Nat × Option ObjectRef × ObjectRef)) := do
  let db ← divisionSource.toOption
  let s ← (db.atEdition (article30.key `divisionOutline) .amended2018).toOption
  let root := (← (query s `divisionOutline).toOption).cursor
  let [_,one,two,three] ← root.children | none
  let readCategory (node : Cursor s) : Option ObjectRef := do
    let ref ← node.objectReference.toOption
    guard (ref.categoryKeyFor? system |>.isSome)
    return ref
  let mut result := []
  for item in [one,two,three] do
    let [left,num,right,subject,predicate,_] ← item.children | none
    let some (.quantityMagnitude i) := (← num.binding).meaning | none
    guard (left.spelling == "（" && right.spelling == "）" &&
      subject.node.row.grammar.dependency == some .nsubj)
    let groups ← (← predicate.role .obj).coordination
    let children ← groups.members.mapM readCategory
    let parents : List (Option ObjectRef) ← if let some group := subject.coordination then do
        pure ((← group.members.mapM readCategory).map some)
      else do
        guard (subject.identity == some ⟨"cn-prc"⟩)
        pure [none]
    for parent in parents do
      for child in children do
        result := (i,parent,child) :: result
  return result.reverse

#guard Id.run do
  let [("1", first), _, _] := article30Records | return false
  let compare := fun (record : CnLaw.Norm) system =>
    compareEnumeratedRecord record .definition "中华人民共和国" [] []
      decodeNumberedDivisions ((numberedDivisions system).getD [])
  let some system := divisionSystem | return false
  let edit := fun change => { first with what := change first.what }
  return compare first system == some true &&
    compare first ⟨"fixture.other-system"⟩ == some false &&
    compare (edit (fun text => ((text.replace "（一）" "（临）").replace "（二）" "（一）").replace "（临）" "（二）")) system == none &&
    compare (edit (fun text => text.replace "省、自治区分为" "县、自治区分为")) system == some false &&
    compare (edit (fun text => text.replace "自治州、县、自治县、市" "县、自治州、自治县、市")) system == some true &&
    compare (edit (fun text => text.replace "民族乡" "未知地区")) system == none &&
    compare { first with who := "国务院" } system == some false &&
    compare { first with scope := "未知范围" } system == none

@[legal_auxiliary "解码第30条次款的父类、较大市限定及子类"]
private def decodeMunicipalDivisions (text : String) :
    Option (List (ObjectRef × Option ObjectId × ObjectRef)) :=
  decodeCoveredClauses "。" (fun clause => do
    let [parentsText, childrenText] := clause.splitOn "分为" | none
    let parents ← match parentsText with
      | "直辖市和较大的市" => some [(divisionCategory "municipality", none),
          (divisionCategory "city", some ⟨"cn.constitution.art30.legallyLargerCity"⟩)]
      | "自治州" => some [(divisionCategory "autonomous-prefecture", none)]
      | _ => none
    let children ← (childrenText.splitOn "、").mapM decodeDivisionName
    return parents.flatMap fun (parent, qualification) =>
      children.map fun child => (parent, qualification, child)) text

#guard Id.run do
  let [_, ("2", second), _] := article30Records | return false
  let some system := divisionSystem | return false
  let some edges := (show Option (List (ObjectRef × Option ObjectId × ObjectRef)) from do
    let db ← divisionSource.toOption
    let mut result := []
    for owner in [`cityDivision,`prefectureDivision] do
      let s ← (db.atEdition (article30.key owner) .amended2018).toOption
      let root := (← (query s owner).toOption).cursor
      let [subject,predicate,_] ← root.children | none
      guard (subject.node.row.grammar.dependency == some .nsubj)
      let parents := subject.coordination.map (·.members) |>.getD [subject]
      let units ← (← predicate.role .obj).coordination
      let children ← units.members.mapM fun node => do
        let ref ← node.objectReference.toOption
        guard (ref.categoryKeyFor? system |>.isSome)
        return ref
      for parent in parents do
        let head ← (← parent.nominalHead.toOption).objectReference.toOption
        guard (head.categoryKeyFor? system |>.isSome)
        let qualification ← if parent.node.children.isEmpty then pure none else do
          let [modifier,_] ← parent.children | none
          let [_,adjective,_] ← modifier.children | none
          guard (modifier.node.row.grammar.adjunction)
          pure (some (← adjective.identity))
        for child in children do
          result := (head,qualification,child) :: result
    return result.reverse) | return false
  let compare := fun (r : CnLaw.Norm) =>
    compareEnumeratedRecord r .definition "直辖市和较大的市、自治州" [] []
      decodeMunicipalDivisions edges
  return compare second == some true &&
    compare { second with what := second.what.replace "较大的市" "市" } == none &&
    compare { second with what := second.what.replace "分为区、县" "分为区、自治县" } == some false

#guard Id.run do
  let [_, _, ("3", third)] := article30Records | return false
  let some system := divisionSystem | return false
  let some (units,place,township) := (show Option (List ObjectRef × ObjectRef × ObjectRef) from do
    let db ← divisionSource.toOption
    let s ← (db.atEdition (article30.key `autonomousAreas) .amended2018).toOption
    let outline ← (db.atEdition (article30.key `divisionOutline) .amended2018).toOption
    let group ← (← (query s `autonomousAreas.units).toOption).cursor.coordination
    let members ← group.members.mapM (fun node => node.objectReference.toOption)
    let parent ← (← (query s `autonomousAreas.place).toOption).cursor.objectReference.toOption
    let other ← (← (query outline `divisionOutline.kindEthnicTownship).toOption).cursor.objectReference.toOption
    guard ((parent :: other :: members).all fun ref => (ref.categoryKeyFor? system).isSome)
    return (members,parent,other)) | return false
  let actual := units.map fun child => (child,place)
  let independentParent := ObjectRef.category ⟨"cn.classification.administrative-division"⟩
    ⟨"cn.constitution.art30.ethnicAutonomousLocality"⟩
  let decode := fun text => do
    guard (text == "都是民族自治地方")
    return ["autonomous-region", "autonomous-prefecture", "autonomous-county"].map
      fun key => (divisionCategory key, independentParent)
  return compareEnumeratedRecord third .definition "自治区、自治州、自治县" [] [] decode actual == some true &&
    compareEnumeratedRecord { third with who := "自治区、自治州、民族乡" }
      .definition "自治区、自治州、自治县" [] [] decode actual == some false &&
    !units.contains township

end Article30

open CnLaw.Semantics.Constitution.GeneralPrinciple in
private def article31Text :=
  String.join (((CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSitesAt
    [article31] article31 .amended2018).getD []).map (·.source.quotation))

private def article31Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 31 && row.read && row.loc.valid).flatMap (·.rules)

#guard article31Records.map (·.quote) == [article31Text]
#guard article31Records.map (·.kind) == [.power]
#guard article31Records.map (·.cond) == [["必要时"]]
private def regionChecks : Option (Bool × Bool) := do
  let [record] := article31Records | none
  let actualSources : List (Article Edition Label Bindings) := registered_articles%
  let db ← (HistoricalCorpus.registryFor actualSources).toOption
  let first ← (db.atEdition (article31.key `establishSpecialRegion) .amended2018).toOption
  let second ← (db.atEdition (article31.key `prescribeSpecialRegionSystem) .amended2018).toOption
  let establish ← (query first `establishSpecialRegion).toOption
  let prescribe ← (query second `prescribeSpecialRegionSystem).toOption
  let [state,predicate,_] ← establish.cursor.children | none
  let [_,modal,action,target] ← predicate.children | none
  let [_,process,_] ← prescribe.cursor.children | none
  let [circumstance,actor,instrument,act] ← process.children | none
  let [_,legislator] ← actor.children | none
  let [_,law] ← instrument.children | none
  let citation ← (legislator.resolve `powerOrgans.npcTerm).toOption
  let legal ← (law.resolve `constitutionalSupremacy.nationalLawTerm).toOption
  let condition ← (interpret establish).toOption
  let procedure ← (interpret prescribe).toOption
  let states := [CnLaw.Organization.FactStatus.established,.negated,.undetermined]
  let expected := first.record.site.source.quotation ++ second.record.site.source.quotation
  let same := fun (r : CnLaw.Norm) =>
    r.quote == expected && r.kind == .power && r.who == state.spelling &&
    r.cond == ["必要时"] && r.when == "必要时" && r.scope.isEmpty &&
    r.refs.isEmpty && r.amt.isEmpty && r.exc.isEmpty &&
    r.what == predicate.spelling ++ "。" ++ (second.record.site.source.quotation.dropEnd 1).toString
  guard (same record && !same { record with who := "" } && !same { record with what := "" } &&
    !same { record with when := "" } && !same { record with cond := [] } &&
    !same { record with quote := expected ++ "。" } && !same { record with kind := .duty })
  let creation := (← state.objectId.toOption).key == "cn-prc" && modal.modality == some .power &&
    action.identity.map (·.key) == some "cn.constitution.art31.establishRegion" &&
    (← target.nominalHead.toOption).identity.map (·.key) ==
      some "cn.category.administrative-division.special-administrative-region" &&
    condition.inputs == [`establishSpecialRegion.requirement] &&
    states.all fun status => condition.evaluate (fun _ => status) == status
  let enactment := citation.targetKey == article2.key `powerOrgans &&
    citation.origin.objectReference.toOption == some (.object ⟨"cn-npc"⟩) &&
    legal.targetKey == RuleOfLaw.article5.key `constitutionalSupremacy &&
    legal.origin.identity.map (·.key) == some "cn.constitution.art5.nationalLaw" &&
    act.identity.map (·.key) == some "cn.constitution.art31.prescribeRegime" &&
    circumstance.node.row.grammar.adjunction &&
    procedure.inputs == [`prescribeSpecialRegionSystem.circumstances,
      `prescribeSpecialRegionSystem.legislator,`prescribeSpecialRegionSystem.law] &&
    procedure.inputs.all fun name => states.all fun status =>
      procedure.evaluate (fun input => if input == name then status else .established) == status
  return (creation,enactment)

#guard regionChecks.map Prod.fst == some true
#guard regionChecks.map Prod.snd == some true

open CnLaw.Semantics.Constitution.ForeignPersons in
private def article32Texts :=
  ((CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSitesAt
    [article32] article32 .amended2018).getD []).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article32Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 32 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

-- The first native record covers the compound sentence, and its second record
-- extracts the compliance subclause of that same sentence, not a new source.
#guard article32Records.map (·.2.kind) == [.right, .duty, .permission]
#guard article32Records.map (·.2.cond) == [[], [], ["因为政治原因要求避难"]]
#guard article32Records.length == 3
#guard article32Records[0]?.any (fun r => some (r.1, r.2.quote) == article32Texts[0]?)
#guard article32Records[1]?.any (fun r =>
  r.1 == "1" && (article32Texts[0]?.map (·.2.endsWith r.2.quote)).getD false)
#guard article32Records[2]?.any (fun r => some (r.1, r.2.quote) == article32Texts[1]?)

open CnLaw.Semantics.Constitution.CitizenshipAndRights in
private def article33Texts :=
  ((CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSitesAt
    [article33] article33 .amended2018).getD []).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article33Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 33 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard (article33Records.map (fun (p, rule) => (p, rule.quote))).eraseDups == article33Texts
#guard article33Records.map (·.2.kind) == [.definition, .right, .duty, .right, .duty]
#guard article33Records.map (·.2.cond) == [["具有中华人民共和国国籍"], [], [], [], []]

open CnLaw.Semantics.Constitution.ElectoralRights in
private def article34Texts :=
  ((CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSitesAt
    [article34] article34 .amended2018).getD []).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article34Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 34 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article34Records.map (fun (p, rule) => (p, rule.quote)) == article34Texts
#guard article34Records.map (·.2.kind) == [.right]
#guard article34Records.map (·.2.cond) ==
  [["年满十八周岁", "不分民族、种族、性别、职业、家庭出身、宗教信仰、教育程度、财产状况、居住期限"]]

-- Check the independent exception and its subject even when the quotation is
-- unchanged. This is a field alignment check, not evidence of individual loss.
open CnLaw.Semantics.Constitution.ElectoralRights in
private def electoralFieldsMatch (who what : String) (conditions exceptions : List String) : Bool :=
  match conditions, exceptions with
  | [age, disregard], [loss] =>
    let body := who ++ "，" ++ disregard ++ "，" ++ what ++ "；但是" ++ loss ++ "。"
    article34Texts == [("1", body)] &&
      (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites
    [article34] article34
        (fun _ index =>
          (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.childSpellings index).any fun groups =>
            groups.contains ["中华人民共和国", age ++ "的", "公民"] &&
            groups.any fun
              | ["但是", subject, "除外"] => loss == subject ++ "除外"
              | _ => false)).isSome
  | _, _ => false

#guard article34Records.any fun (_, rule) =>
  electoralFieldsMatch rule.who rule.what rule.cond rule.exc &&
  !electoralFieldsMatch rule.who rule.what rule.cond [] &&
  !electoralFieldsMatch rule.who rule.what rule.cond ["被剥夺政治权利的人除外"] &&
  !electoralFieldsMatch rule.who "都有选举权" rule.cond rule.exc

open CnLaw.Semantics.Constitution.PoliticalFreedoms in
private def article35Texts :=
  ((CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSitesAt
    [article35] article35 .amended2018).getD []).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article35Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 35 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article35Records.map (fun (p, rule) => (p, rule.quote)) == article35Texts
#guard article35Records.map (·.2.kind) == [.right]
#guard article35Records.all (·.2.cond.isEmpty)

open CnLaw.Semantics.Constitution.ReligiousFreedom in
private def article36Texts :=
  ((CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSitesAt
    [article36] article36 .amended2018).getD []).map
    (fun r => (r.source.provision.paragraph, r.source.quotation))

private def article36Records := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 36 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

-- 独立快照按四个款抽取为五条：第一款权利、第二款一条合并禁令、第三款
-- 保护义务与滥用禁令、第四款独立地位。本模型在第二款内部再分强制与歧视，
-- 故这里比对逐句文本、主体与规范类型，不把模型内部规则条数当作 Norm 字段。
#guard (article36Records.map (fun (p, rule) => (p, rule.quote))).eraseDups == article36Texts
#guard article36Records.map (·.2.kind) == [.right, .prohibition, .duty, .prohibition, .prohibition]
#guard article36Records.map (·.2.who) ==
  ["中华人民共和国公民", "任何国家机关、社会团体和个人", "国家", "任何人", "宗教团体和宗教事务"]
#guard article36Records.all (·.2.cond.isEmpty)

open CnLaw.Semantics.Constitution.PersonalFreedom in
private def article37Texts :=
  ((CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSitesAt
    [article37] article37 .amended2018).getD []).map
    (fun row => (row.source.provision.paragraph, row.source.quotation))

private def article37Norms := (source.items.filter fun row =>
    row.loc.sec.articleId == .ordinary 37 && row.read && row.loc.valid).flatMap fun row =>
  row.rules.map (fun rule => (row.loc.path, rule))

#guard article37Norms.map (fun (p, rule) => (p, rule.quote)) == article37Texts
#guard article37Norms.map (·.2.kind) == [.right, .prohibition, .prohibition]
#guard article37Norms.map (·.2.who) == ["中华人民共和国公民", "任何公民", "任何组织或个人"]
#guard article37Norms.map (·.2.cond) ==
  [[], ["非经人民检察院批准或者决定或者人民法院决定，并由公安机关执行"], []]

section
open CnLawNormVerify.ArticleAlignment CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionEconomy
open CnLaw.Semantics.Constitution.StateOwnershipEconomy
private def compareGuarantee (effects : List Lean.Name := [`protectEconomy.guarantee])
    (kind : CnLaw.NKind := .duty) (base : Snapshot := source) :=
  reviewedVerdicts article7 [{ guarantee with review := { guarantee.review with effects, kind } }] base
#guard compareGuarantee [`protectEconomy.guarantee] == [.unavailable, .agrees]
#guard compareGuarantee [] == [.unavailable, .unavailable]
#guard compareGuarantee [`protectEconomy.guarantee,`protectEconomy.guarantee] == [.unavailable, .unavailable]
#guard compareGuarantee [`protectEconomy.secure] == [.unavailable, .unavailable]
#guard compareGuarantee (kind := .power) == [.unavailable, .unavailable]
#guard compareGuarantee (base := { source with edition := "1988-04-12" }) == [.unavailable, .unavailable]
#guard compareGuarantee (base := { source with items := [] }) == [.unavailable, .unavailable]
#guard compareGuarantee (base := { source with items := source.items.map fun item =>
  { item with rules := item.rules.map fun rule => { rule with who := "其他" } } }) == [.unavailable, .differs]
#guard (CheckedSentence.regressions guarantee source).all id
end

section
open CnLawNormVerify.ArticleAlignment CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionCollective
open CnLaw.Semantics.Constitution.CollectiveEconomy
private def collectiveVerdicts (snapshot : Snapshot) :=
  reviewedVerdicts article8 [rural,rights,urban,protection] snapshot

#guard collectiveVerdicts source == [.unavailable, .agrees, .agrees, .agrees, .agrees]
#guard collectiveVerdicts { source with edition := "2004-03-14" } == List.replicate 5 .unavailable
#guard collectiveVerdicts { source with items := [] } == List.replicate 5 .unavailable

private def rightsVerdict (change : List CnLaw.Norm → List CnLaw.Norm) :=
  collectiveVerdicts { source with items := source.items.map fun item =>
    if item.loc.sec.articleId == rights.source.provision.article && item.loc.path == rights.source.provision.paragraph
    then { item with rules := change item.rules } else item }
private def editRight (change : CnLaw.Norm → CnLaw.Norm) :=
  rightsVerdict (List.map fun rule => if rule.quote == rights.source.quotation then change rule else rule)
private def missingRight : List Result := [.unavailable, .agrees, .unavailable, .agrees, .agrees]
private def differentRight : List Result := [.unavailable, .agrees, .differs, .agrees, .agrees]
#guard rightsVerdict (List.filter fun rule => rule.quote != rights.source.quotation) == missingRight
#guard rightsVerdict (List.flatMap fun rule =>
  if rule.quote == rights.source.quotation then [rule,rule] else [rule]) == missingRight
#guard editRight (fun rule => { rule with cond := [] }) == differentRight
#guard editRight (fun rule => { rule with who := "农村集体经济组织" }) == differentRight
#guard editRight (fun rule => { rule with kind := .power }) == differentRight

private def withRight (effects : List Lean.Name) (kind : CnLaw.NKind := .right) :=
  let changed := { rights.review with effects, kind }
  reviewedVerdicts article8 [rural,{ rights with review := changed },urban,protection] source
#guard withRight [] == missingRight
#guard withRight (List.replicate 2 `boundedRuralRights.modality) == missingRight
#guard withRight [`boundedRuralRights.modality] .duty == missingRight
#guard withRight [`boundedRuralRights.holder] == missingRight
end

section
open CnLawNormVerify.ArticleAlignment CnLaw.Semantics.Constitution.NaturalResources
open CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionResources
private def resourceResults (snapshot : Snapshot) :=
  reviewedVerdicts article9 [ownership,duties,ban] snapshot
#guard resourceResults source == [.agrees, .agrees, .agrees]
#guard resourceResults { source with edition := "2004-03-14" } == List.replicate 3 .unavailable
#guard resourceResults { source with items := [] } == List.replicate 3 .unavailable
#guard resourceResults { source with items := source.items.map fun item =>
  { item with rules := item.rules.map fun rule => { rule with exc := [] } } } ==
    [.differs, .agrees, .agrees]
#guard resourceResults { source with items := source.items.map fun item =>
  { item with rules := item.rules.map fun rule =>
    if rule.quote == ban.source.quotation then { rule with who := "个人" } else rule } } ==
    [.agrees, .agrees, .differs]

private def dutiesPayloads (replacement : List Lean.Name) (kind : CnLaw.NKind := .duty) :=
  let changed := { duties.review with effects := replacement, kind }
  reviewedVerdicts article9 [ownership,{ duties with review := changed },ban] source
private def firstDuty := `protectResources.guarantee
private def secondDuty := `protectResources.protection
#guard dutiesPayloads [secondDuty,firstDuty] == [.agrees,.agrees,.agrees]
#guard [[firstDuty], [secondDuty], [firstDuty,firstDuty], [secondDuty,secondDuty],
  [firstDuty,secondDuty,firstDuty], [firstDuty,secondDuty,`protectResources.reasonableness]].all fun payloads =>
    dutiesPayloads payloads == [.agrees,.unavailable,.agrees]
#guard dutiesPayloads [firstDuty,secondDuty] .right == [.agrees,.unavailable,.agrees]
end

end CnLawNormVerify.ConstitutionProjectionTests
