import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.CourtEstablishmentTenure
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article129
  retained_from .enacted1982
  source 124 retained_from .enacted1982 through .amended2004
  source 129 retained_from .amended2018
  where
  | S courtEstablishment source "1"
    | PROPN "中华人民共和国" .nsubj => use_term stateNature.prcTerm as country
    | VERB
      | VERB "设立" => model establish : ObjectId := ⟨"cn.action.establish"⟩
      | NOUN .obj as institutions
        | PROPN "最高人民法院" export_term supremeTerm => model supreme : ObjectId := ⟨"cn-spc"⟩
        | PUNCT "、"
        | NOUN .conj export_term localTerm model localOrgan : ObjectRef :=
            (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_court"⟩)
          | ADJ "地方各级" .amod => use_term powerOrgans.localLevelsTerm as localLevels
          | NOUN "人民法院" => model institution := stateOrganAccountability.court
        | CCONJ "和"
        | NOUN .conj as specialClass
          | NOUN "军事法院" .nmod export_term militaryTerm =>
              model military : ObjectRef := (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.military_court"⟩)
          | PART "等" => model openExtent : CnLaw.Interpretation.EnumerationExtent := .nonExhaustive =>
            { explanation := "军事机关是专门机关的明示例，不将其误作穷尽名单。" }
          | NOUN "专门人民法院" export_term specialTerm => model special : ObjectRef := (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.special_people_court"⟩)
    | PUNCT "。"
  | S courtTenure source "2"
    | S as tenureFrames
      | S
        | NOUN .nsubj
          | NOUN .nmod
            , { syntaxRef := some `tenureOffice }
            | PROPN "最高人民法院" .nmod => use_term courtEstablishment.supremeTerm as institution
            | NOUN "院长" => model office := powers.courtPresidentOffice
          | DET "每届" .det => model everyOfficeTerm := termLength.eachTerm
          | NOUN "任期" => use_term termLength.tenureTerm as officeTerm
        | VERB as duration
          | ADP .adjunction .obl
            | ADP "同"
            | NOUN .obl
              | PROPN "全国人民代表大会" .nmod => use_term powerOrgans.npcTerm as congress
              | DET "每届" .det => model everyCongressTerm := termLength.eachTerm
              | NOUN "任期" => use_term termLength.tenureTerm as congressTerm
          | ADJ "相同" => model equality : NumericComparison true true := .eq
      | PUNCT "，"
      | S .conj
        , { controlledSubjectFrom := some `tenureOffice }
        | VERB as consecutiveLimit
          | VERB .adjunction .advcl
            | ADV "连续" .advmod => model consecutive := CnLaw.Semantics.Constitution.StateCouncilTerm.limit.consecutive
            | VERB "任职" => model holding := CnLaw.Semantics.Constitution.StateCouncilTerm.limit.holding
          | AUX "不得" .aux => model prohibition : NKind := .prohibition
          | VERB "超过" => model exceed : NumericComparison true true := .gt
          | NOUN .obj
            | NUM "两" .nummod => model maximum : Nat := 2
            | NOUN "届" => model termCount : CnLaw.Quantitative.Unit := .count
      , { description := "前一分句比较职务每届任期，后一分句沿用同一首长而非各级法院或检察院首长；两项条件分别核验。" }
    | PUNCT "。"
  | S courtReserved source "3"
    | NOUN .nsubj
      | NOUN .adjunction .nmod
        | NOUN "人民法院" => model organization := stateOrganAccountability.court
        | PART "的" .case
      | NOUN "组织" => model arrangement : ObjectId := ⟨"cn.constitution.organization"⟩
    | VERB
      | ADP .adjunction .obl
        | ADP "由"
        | NOUN "法律" .obl => use_term constitutionalSupremacy.nationalLawTerm as statute
      | VERB "规定" => model reservation : NormativeBasis := .sourceRequired
      , { description := "组织法保留，不据此授予未有法律依据的个案职权。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.CourtEstablishmentTenure

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Tree.Quantity
import CnLaw.Kernel.Temporal.Edition.Prepared.Application
import CnLaw.Semantics.Constitution.Tests.Semantics.TenureEvidence
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«060-CongressTerm»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«087-StateCouncilTerm»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«101-LocalPersonnel»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«123-SupervisoryIdentity»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«124-SupervisoryOrganization»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«129-CourtEstablishmentTenure»

namespace CheckArticle129
open CnLaw CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.GeneralPrinciple CourtEstablishmentTenure
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

private def sourceChecks : Bool := Id.run do
  let some rows := checkedSites [article129] article129 | return false
  return rows.length == 18 && (rows.map (·.source.provision.edition)).eraseDups.length == 6 &&
    rows.all (fun row => row.source.provision.article == .ordinary
      (if row.source.provision.edition == "2018-03-11" then 129 else 124))

#guard sourceChecks

-- The physical article 129 changed meaning upon the 2018 renumbering.
-- Its earlier archived wording cannot be reused for the present court article.
#guard Id.run do
  let .ok db := registryFor [article129] | return false
  unless supportedEditions.all (fun e =>
    Corpus.coversDocument archive [article129] e (.ordinary (if e == .amended2018 then 129 else 124))) do
    return false
  let some groups := archive.rows (.ordinary 129) | return false
  let some old := ((groups.filter (fun group => group.1.contains .enacted1982)).flatMap (·.2)).head? | return false
  let key := article129.key `courtEstablishment
  let .ok selected := db.atEdition key .amended2018 | return false
  unless old.quotation != selected.record.site.source.quotation do return false
  let forged := {db with record := fun id e => do
    let record ← db.record id e
    if id != key || e != Edition.amended2018 then return record
    let source := {record.site.source with quotation := old.quotation}
    return {record with site := {record.site with source := source}}}
  return !(forged.atEdition key .amended2018).isOk

private def actualBindings : Option Bool := do
  let db ← (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.registryFor [article1,article2,article3,article129]).toOption
  for e in supportedEditions do
    let s0 ← (db.atEdition (article129.key `courtEstablishment) e).toOption
    let h0 ← (query s0 `courtEstablishment.supreme).toOption
    guard (h0.cursor.identity == some ⟨"cn-spc"⟩)
    guard ((query s0 `courtEstablishment.notDeclared).toOption.isNone)
    let s1 ← (db.atEdition (article129.key `courtEstablishment) e).toOption
    let h1 ← (query s1 `courtEstablishment.localOrgan).toOption
    let binding1 ← h1.cursor.binding
    guard (binding1.referent == some (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_court"⟩))
    guard ((query s1 `courtEstablishment.notDeclared).toOption.isNone)
    let s2 ← (db.atEdition (article129.key `courtEstablishment) e).toOption
    let h2 ← (query s2 `courtEstablishment.military).toOption
    let binding2 ← h2.cursor.binding
    guard (binding2.referent == some (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.military_court"⟩))
    guard ((query s2 `courtEstablishment.notDeclared).toOption.isNone)
    let s3 ← (db.atEdition (article129.key `courtEstablishment) e).toOption
    let h3 ← (query s3 `courtEstablishment.special).toOption
    let binding3 ← h3.cursor.binding
    guard (binding3.referent == some (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.special_people_court"⟩))
    guard ((query s3 `courtEstablishment.notDeclared).toOption.isNone)
  return true

#guard actualBindings == some true
-- Same actual supreme office, independent duration and consecutive-term
-- count; no implied local office limit and no same-date tenure requirement.
private def tenureControl : Option Bool := do
  let db ← (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.registryFor [article1,article2,article3,CongressStatus.article57,
    CongressTerm.article60,StateInstitution.article62,StateCouncilTerm.article87,LocalPersonnel.article101,
    SupervisoryIdentity.article123,SupervisoryOrganization.article124,article129]).toOption
  let office : ObjectId := ⟨"cn.office.courtPresident"⟩
  let institution : ObjectId := ⟨"cn-spc"⟩
  let reference : ObjectId := ⟨"cn-npc"⟩
  let owner : Option ObjectRef := some (.object institution)
  let outsider : ObjectId := ⟨"cn.office.procuratorGeneral"⟩
  for e in supportedEditions do
    let selected ← (db.atEdition (article129.key `courtTenure) e).toOption
    let equality ← (query selected `courtTenure.equality).toOption
    let frame ← equality.cursor.parent?
    let comparison ← frame.measureComparison.toOption
    let operands ← frame.comparisonOperands.toOption
    let endpoint ← (selected.syntaxEndpoint `tenureOffice true).toOption
    guard (endpoint.id == operands.leftOwner.id &&
      (selected.syntaxEndpoint `missingTenureOffice true).toOption.isNone)
    let congress ← (db.atEdition (CongressTerm.article60.key `termLength) e).toOption
    let origin ← (query congress `termLength.tenure).toOption
    guard (comparison.owner == office && comparison.referenceOwner == ⟨"cn-npc"⟩ &&
      comparison.magnitude == 5 && comparison.scale == .calendarYear &&
      comparison.operation == .eq && comparison.source == congress.record.site &&
      comparison.origin == origin.id &&
      comparison.ownerScope.map (·.identity) == owner && comparison.referenceScope.isNone &&
      comparison.comparisonSite == selected.record.site && comparison.comparisonOccurrence == frame.id &&
      comparison.evaluateFor office owner reference none 5 .calendarYear == some true &&
      comparison.evaluateFor office owner reference none 4 .calendarYear == some false &&
      comparison.evaluateFor office owner reference none 6 .calendarYear == some false &&
      (comparison.evaluateFor outsider owner reference none 5 .calendarYear).isNone &&
      (comparison.evaluateFor office owner ⟨"cn-npcsc"⟩ none 5 .calendarYear).isNone &&
      (comparison.evaluateFor office owner reference none 5 .count).isNone &&
      (comparison.evaluate office 5 .calendarYear).isNone)
    let exceed ← (query selected `courtTenure.exceed).toOption
    let bound ← (← exceed.cursor.parent?).memberBound.toOption
    guard (bound.participants == [office] && bound.members.all (fun member => member.owner.map (·.identity) == owner) &&
      bound.limit.amount == 2 && bound.limit.scale == .count &&
      bound.kind == .prohibition && !bound.op.test 2 2 && bound.op.test 3 2 &&
      Tests.TenureEvidence.samples bound [outsider,⟨"fixture.localOffice"⟩])
    let establishment ← (db.atEdition (article129.key `courtEstablishment) e).toOption
    let extent ← (query establishment `courtEstablishment.openExtent).toOption
    guard (extent.cursor.binding.bind (·.meaning) == some (.enumerationExtent .nonExhaustive))
    if e == .amended2018 then
      -- The actual local office has the SAME identity, not a made-up outsider.
      let localArticle ← (db.atEdition (LocalPersonnel.article101.key `localOfficers) e).toOption
      let localOffice ← (query localArticle `localOfficers.courtPresidentOffice).toOption
      let localOrg ← (query localArticle `localOfficers.court).toOption
      let localRef ← localOrg.cursor.objectReference.toOption
      guard (localOffice.cursor.identity == some office && some localRef != owner &&
        (comparison.evaluateFor office (some localRef) reference none 5 .calendarYear).isNone &&
        (bound.demandFor office (some localRef) "same.case").isNone)
      -- The same printed number in another edition is an unrelated source.
      let historical ← (db.atEdition (article129.key `courtTenure) .amended2004).toOption
      let cross ← (db.atEdition (SupervisoryOrganization.article124.key `nationalLimit) .amended2018).toOption
      guard (historical.record.site.source.provision.article == .ordinary 124 &&
        cross.record.site.source.provision.article == .ordinary 124 &&
        selected.record.site.source.provision.article == .ordinary 129 &&
        historical.record.site != cross.record.site && selected.record.site != historical.record.site &&
        articlePreparedWindows.referenceInForceAt historical.ref 20040314 &&
        !articlePreparedWindows.referenceInForceAt historical.ref 20180311 &&
        articlePreparedWindows.referenceInForceAt selected.ref 20180311 &&
        historical.active ((articlePreparedWindows.windowIndex article129.domain.editions).selectionAtLegalDay 20040314) &&
        !historical.active ((articlePreparedWindows.windowIndex article129.domain.editions).selectionAtLegalDay 20180311) &&
        selected.active ((articlePreparedWindows.windowIndex article129.domain.editions).selectionAtLegalDay 20180311))
      let historicalExceed ← (query historical `courtTenure.exceed).toOption
      let historicalBound ← (← historicalExceed.cursor.parent?).memberBound.toOption
      let oldKey ← historicalBound.demandFor office owner "same.case"
      let newKey ← bound.demandFor office owner "same.case"
      let basis : Quantitative.Basis := ⟨office.key,"consecutive-terms"⟩
      let sample : Quantitative.QuantitySample := ⟨3,.count,basis,"same.case"⟩
      guard (oldKey.site == historical.record.site && newKey.site == selected.record.site &&
        oldKey != newKey && newKey.site != cross.record.site &&
        bound.evaluateFor office owner "same.case" sample [(oldKey,basis)] == some .undetermined &&
        bound.evaluateFor office owner "same.case" sample [(newKey,basis)] == some .established &&
        (bound.evaluateFor office (some localRef) "same.case" sample [(newKey,basis)]).isNone)
  return true

#guard tenureControl == some true
end CheckArticle129
CNLAW-END-TESTS -/
