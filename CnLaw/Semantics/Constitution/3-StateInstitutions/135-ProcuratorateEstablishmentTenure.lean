import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.ProcuratorateEstablishmentTenure
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article135
  retained_from .enacted1982
  source 130 retained_from .enacted1982 through .amended2004
  source 135 retained_from .amended2018
  where
  | S procuratorateEstablishment source "1"
    | PROPN "中华人民共和国" .nsubj => use_term stateNature.prcTerm as country
    | VERB
      | VERB "设立" => model establish : ObjectId := ⟨"cn.action.establish"⟩
      | NOUN .obj as institutions
        | PROPN "最高人民检察院" export_term supremeTerm => model supreme : ObjectId := ⟨"cn-spp"⟩
        | PUNCT "、"
        | NOUN .conj export_term localTerm model localOrgan : ObjectRef :=
            (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_procuratorate"⟩)
          | ADJ "地方各级" .amod => use_term powerOrgans.localLevelsTerm as localLevels
          | NOUN "人民检察院" => model institution := stateOrganAccountability.procuratorate
        | CCONJ "和"
        | NOUN .conj as specialClass
          | NOUN "军事检察院" .nmod export_term militaryTerm =>
              model military : ObjectRef := (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.military_procuratorate"⟩)
          | PART "等" => model openExtent : CnLaw.Interpretation.EnumerationExtent := .nonExhaustive =>
            { explanation := "军事机关是专门机关的明示例，不将其误作穷尽名单。" }
          | NOUN "专门人民检察院" export_term specialTerm => model special : ObjectRef := (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.special_people_procuratorate"⟩)
    | PUNCT "。"
  | S procuratorateTenure source "2"
    | S as tenureFrames
      | S
        | NOUN .nsubj
          | NOUN .nmod
            , { syntaxRef := some `tenureOffice }
            | PROPN "最高人民检察院" .nmod => use_term procuratorateEstablishment.supremeTerm as institution
            | NOUN "检察长" => model office := powers.procuratorGeneralOffice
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
  | S procuratorateReserved source "3"
    | NOUN .nsubj
      | NOUN .adjunction .nmod
        | NOUN "人民检察院" => model organization := stateOrganAccountability.procuratorate
        | PART "的" .case
      | NOUN "组织" => model arrangement : ObjectId := ⟨"cn.constitution.organization"⟩
    | VERB
      | ADP .adjunction .obl
        | ADP "由"
        | NOUN "法律" .obl => use_term constitutionalSupremacy.nationalLawTerm as statute
      | VERB "规定" => model reservation : NormativeBasis := .sourceRequired
      , { description := "组织法保留，不据此授予未有法律依据的个案职权。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.ProcuratorateEstablishmentTenure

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
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«128-CourtNature»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«130-PublicTrialDefense»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«135-ProcuratorateEstablishmentTenure»

namespace CheckArticle135
open CnLaw CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.GeneralPrinciple ProcuratorateEstablishmentTenure
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

private def sourceChecks : Bool := Id.run do
  let some rows := checkedSites [article135] article135 | return false
  return rows.length == 18 && (rows.map (·.source.provision.edition)).eraseDups.length == 6 &&
    rows.all (fun row => row.source.provision.article == .ordinary
      (if row.source.provision.edition == "2018-03-11" then 135 else 130))

#guard sourceChecks

private def actualBindings : Option Bool := do
  let db ← (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.registryFor [article1,article2,article3,article135]).toOption
  for e in supportedEditions do
    let s0 ← (db.atEdition (article135.key `procuratorateEstablishment) e).toOption
    let h0 ← (query s0 `procuratorateEstablishment.supreme).toOption
    guard (h0.cursor.identity == some ⟨"cn-spp"⟩)
    guard ((query s0 `procuratorateEstablishment.notDeclared).toOption.isNone)
    let s1 ← (db.atEdition (article135.key `procuratorateEstablishment) e).toOption
    let h1 ← (query s1 `procuratorateEstablishment.localOrgan).toOption
    let binding1 ← h1.cursor.binding
    guard (binding1.referent == some (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_procuratorate"⟩))
    guard ((query s1 `procuratorateEstablishment.notDeclared).toOption.isNone)
    let s2 ← (db.atEdition (article135.key `procuratorateEstablishment) e).toOption
    let h2 ← (query s2 `procuratorateEstablishment.military).toOption
    let binding2 ← h2.cursor.binding
    guard (binding2.referent == some (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.military_procuratorate"⟩))
    guard ((query s2 `procuratorateEstablishment.notDeclared).toOption.isNone)
    let s3 ← (db.atEdition (article135.key `procuratorateEstablishment) e).toOption
    let h3 ← (query s3 `procuratorateEstablishment.special).toOption
    let binding3 ← h3.cursor.binding
    guard (binding3.referent == some (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.special_people_procuratorate"⟩))
    guard ((query s3 `procuratorateEstablishment.notDeclared).toOption.isNone)
  return true

#guard actualBindings == some true
-- Same actual supreme office, independent duration and consecutive-term
-- count; no implied local office limit and no same-date tenure requirement.
private def diagnosticResult {α : Type u} (name : String) (result : Except Failure α) : Except String α :=
  match result with
  | .ok value => .ok value
  | .error failure => .error (name ++ ": " ++ reprStr failure)

private def diagnosticOption {α : Type u} (name : String) (result : Option α) : Except String α :=
  match result with
  | some value => .ok value
  | none => .error (name ++ ": none")

private def tenureControlAt (e : Edition) : Except String Bool := do
  let db ← diagnosticResult "db" ((CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.registryFor [article1,article2,article3,CongressStatus.article57, CongressTerm.article60,StateInstitution.article62,StateCouncilTerm.article87,LocalPersonnel.article101, RuleOfLaw.article5,CourtNature.article128,PublicTrialDefense.article130,article135]))
  let office : ObjectId := ⟨"cn.office.procuratorGeneral"⟩
  let institution : ObjectId := ⟨"cn-spp"⟩
  let reference : ObjectId := ⟨"cn-npc"⟩
  let owner : Option ObjectRef := some (.object institution)
  let outsider : ObjectId := ⟨"cn.office.courtPresident"⟩
  let selected ← diagnosticResult "selected" ((db.atEdition (article135.key `procuratorateTenure) e))
  let equality ← diagnosticResult "equality" ((query selected `procuratorateTenure.equality))
  let frame ← diagnosticOption "frame" (equality.cursor.parent?)
  let comparison ← diagnosticResult "comparison" (frame.measureComparison)
  let operands ← diagnosticResult "operands" frame.comparisonOperands
  let endpoint ← diagnosticResult "tenureOffice endpoint" (selected.syntaxEndpoint `tenureOffice true)
  unless endpoint.id == operands.leftOwner.id do throw "tenureOffice does not identify actual comparison owner"
  unless (selected.syntaxEndpoint `missingTenureOffice true).toOption.isNone do throw "missing endpoint unexpectedly resolved"
  let congress ← diagnosticResult "congress" ((db.atEdition (CongressTerm.article60.key `termLength) e))
  let origin ← diagnosticResult "origin" ((query congress `termLength.tenure))
  unless (comparison.owner == office) do throw "check 1: comparison.owner == office"
  unless (comparison.referenceOwner == ⟨"cn-npc"⟩) do throw "check 2: comparison.referenceOwner == ⟨\"cn-npc\"⟩"
  unless (comparison.magnitude == 5) do throw "check 3: comparison.magnitude == 5"
  unless (comparison.scale == .calendarYear) do throw "check 4: comparison.scale == .calendarYear"
  unless (comparison.operation == .eq) do throw "check 5: comparison.operation == .eq"
  unless (comparison.source == congress.record.site) do throw "check 6: comparison.source == congress.record.site"
  unless (comparison.origin == origin.id) do throw "check 7: comparison.origin == origin.id"
  unless (comparison.ownerScope.map (·.identity) == owner) do throw "check 8: comparison.ownerScope.map (·.identity) == owner"
  unless (comparison.referenceScope.isNone) do throw "check 9: comparison.referenceScope.isNone"
  unless (comparison.comparisonSite == selected.record.site) do throw "check 10: comparison.comparisonSite == selected.record.site"
  unless (comparison.comparisonOccurrence == frame.id) do throw "check 11: comparison.comparisonOccurrence == frame.id"
  unless (comparison.evaluateFor office owner reference none 5 .calendarYear == some true) do throw "check 12: comparison.evaluateFor office owner reference none 5 .calendarYear == some true"
  unless (comparison.evaluateFor office owner reference none 4 .calendarYear == some false) do throw "check 13: comparison.evaluateFor office owner reference none 4 .calendarYear == some false"
  unless (comparison.evaluateFor office owner reference none 6 .calendarYear == some false) do throw "check 14: comparison.evaluateFor office owner reference none 6 .calendarYear == some false"
  unless ((comparison.evaluateFor outsider owner reference none 5 .calendarYear).isNone) do throw "check 15: (comparison.evaluateFor outsider owner reference none 5 .calendarYear).isNone"
  unless ((comparison.evaluateFor office owner ⟨"cn-npcsc"⟩ none 5 .calendarYear).isNone) do throw "check 16: (comparison.evaluateFor office owner ⟨\"cn-npcsc\"⟩ none 5 .calendarYear).isNone"
  unless ((comparison.evaluateFor office owner reference none 5 .count).isNone) do throw "check 17: (comparison.evaluateFor office owner reference none 5 .count).isNone"
  unless ((comparison.evaluate office 5 .calendarYear).isNone) do throw "check 18: (comparison.evaluate office 5 .calendarYear).isNone"
  let exceed ← diagnosticResult "exceed" ((query selected `procuratorateTenure.exceed))
  let parent ← diagnosticOption "bound.parent" exceed.cursor.parent?
  let endpointDiagnostic := reprStr ((selected.syntaxEndpoint `tenureOffice true).map (·.id))
  let bound ← diagnosticResult ("bound; control endpoint=" ++ endpointDiagnostic) (parent.memberBound)
  unless (bound.participants == [office]) do throw "check 19: bound.participants == [office]"
  unless (bound.members.all (fun member => member.owner.map (·.identity) == owner)) do throw "check 20: bound.members.all (fun member => member.owner.map (·.identity) == owner)"
  unless (bound.limit.amount == 2) do throw "check 21: bound.limit.amount == 2"
  unless (bound.limit.scale == .count) do throw "check 22: bound.limit.scale == .count"
  unless (bound.kind == .prohibition) do throw "check 23: bound.kind == .prohibition"
  unless (!bound.op.test 2 2) do throw "check 24: !bound.op.test 2 2"
  unless (bound.op.test 3 2) do throw "check 25: bound.op.test 3 2"
  unless (Tests.TenureEvidence.samples bound [outsider,⟨"fixture.localOffice"⟩]) do throw "check 26: Tests.TenureEvidence.samples bound [outsider,⟨\"fixture.localOffice\"⟩]"
  let establishment ← diagnosticResult "establishment" ((db.atEdition (article135.key `procuratorateEstablishment) e))
  let extent ← diagnosticResult "extent" ((query establishment `procuratorateEstablishment.openExtent))
  unless (extent.cursor.binding.bind (·.meaning) == some (.enumerationExtent .nonExhaustive)) do throw "check 27: extent.cursor.binding.bind (·.meaning) == some (.enumerationExtent .nonExhaustive)"
  if e == .amended2018 then
    -- The actual local office has the SAME identity, not a made-up outsider.
    let localArticle ← diagnosticResult "localArticle" ((db.atEdition (LocalPersonnel.article101.key `localOfficers) e))
    let localOffice ← diagnosticResult "localOffice" ((query localArticle `localOfficers.procuratorGeneralOffice))
    let localOrg ← diagnosticResult "localOrg" ((query localArticle `localOfficers.procuratorate))
    let localRef ← diagnosticResult "localRef" (localOrg.cursor.objectReference)
    unless (localOffice.cursor.identity == some office) do throw "check 28: localOffice.cursor.identity == some office"
    unless (some localRef != owner) do throw "check 29: some localRef != owner"
    unless ((comparison.evaluateFor office (some localRef) reference none 5 .calendarYear).isNone) do throw "check 30: (comparison.evaluateFor office (some localRef) reference none 5 .calendarYear).isNone"
    unless ((bound.demandFor office (some localRef) "same.case").isNone) do throw "check 31: (bound.demandFor office (some localRef) \"same.case\").isNone"
    -- The same printed number in another edition is an unrelated source.
    let historical ← diagnosticResult "historical" ((db.atEdition (article135.key `procuratorateTenure) .amended2004))
    let cross ← diagnosticResult "cross" ((db.atEdition (PublicTrialDefense.article130.key `publicTrial) .amended2018))
    unless (historical.record.site.source.provision.article == .ordinary 130) do throw "check 32: historical.record.site.source.provision.article == .ordinary 130"
    unless (cross.record.site.source.provision.article == .ordinary 130) do throw "check 33: cross.record.site.source.provision.article == .ordinary 130"
    unless (selected.record.site.source.provision.article == .ordinary 135) do throw "check 34: selected.record.site.source.provision.article == .ordinary 135"
    unless (historical.record.site != cross.record.site) do throw "check 35: historical.record.site != cross.record.site"
    unless (selected.record.site != historical.record.site) do throw "check 36: selected.record.site != historical.record.site"
    unless (articlePreparedWindows.referenceInForceAt historical.ref 20040314) do throw "check 37: articlePreparedWindows.referenceInForceAt historical.ref 20040314"
    unless (!articlePreparedWindows.referenceInForceAt historical.ref 20180311) do throw "check 38: !articlePreparedWindows.referenceInForceAt historical.ref 20180311"
    unless (articlePreparedWindows.referenceInForceAt selected.ref 20180311) do throw "check 39: articlePreparedWindows.referenceInForceAt selected.ref 20180311"
    unless (historical.active ((articlePreparedWindows.windowIndex article135.domain.editions).selectionAtLegalDay 20040314)) do throw "check 40: historical.active ((articlePreparedWindows.windowIndex article135.domain.editions).selectionAtLegalDay 20040314)"
    unless (!historical.active ((articlePreparedWindows.windowIndex article135.domain.editions).selectionAtLegalDay 20180311)) do throw "check 41: !historical.active ((articlePreparedWindows.windowIndex article135.domain.editions).selectionAtLegalDay 20180311)"
    unless (selected.active ((articlePreparedWindows.windowIndex article135.domain.editions).selectionAtLegalDay 20180311)) do throw "check 42: selected.active ((articlePreparedWindows.windowIndex article135.domain.editions).selectionAtLegalDay 20180311)"
    let historicalExceed ← diagnosticResult "historicalExceed" ((query historical `procuratorateTenure.exceed))
    let parent ← diagnosticOption "historicalBound.parent" historicalExceed.cursor.parent?
    let historicalBound ← diagnosticResult "historicalBound" (parent.memberBound)
    let oldKey ← diagnosticOption "oldKey" (historicalBound.demandFor office owner "same.case")
    let newKey ← diagnosticOption "newKey" (bound.demandFor office owner "same.case")
    let basis : Quantitative.Basis := ⟨office.key,"consecutive-terms"⟩
    let sample : Quantitative.QuantitySample := ⟨3,.count,basis,"same.case"⟩
    unless (oldKey.site == historical.record.site) do throw "check 43: oldKey.site == historical.record.site"
    unless (newKey.site == selected.record.site) do throw "check 44: newKey.site == selected.record.site"
    unless (oldKey != newKey) do throw "check 45: oldKey != newKey"
    unless (newKey.site != cross.record.site) do throw "check 46: newKey.site != cross.record.site"
    unless (bound.evaluateFor office owner "same.case" sample [(oldKey,basis)] == some .undetermined) do throw "check 47: bound.evaluateFor office owner \"same.case\" sample [(oldKey,basis)] == some .undetermined"
    unless (bound.evaluateFor office owner "same.case" sample [(newKey,basis)] == some .established) do throw "check 48: bound.evaluateFor office owner \"same.case\" sample [(newKey,basis)] == some .established"
    unless ((bound.evaluateFor office (some localRef) "same.case" sample [(newKey,basis)]).isNone) do throw "check 49: (bound.evaluateFor office (some localRef) \"same.case\" sample [(newKey,basis)]).isNone"
  return true


#eval supportedEditions.zipIdx.map (fun (e,i) => (i, tenureControlAt e))

private def tenureControl : Option Bool := do
  for e in supportedEditions do
    let passed ← (tenureControlAt e).toOption
    guard passed
  return true

#guard tenureControl == some true
end CheckArticle135
CNLAW-END-TESTS -/
