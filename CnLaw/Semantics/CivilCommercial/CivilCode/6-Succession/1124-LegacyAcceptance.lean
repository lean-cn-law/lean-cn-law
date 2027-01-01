import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.CivilCommercial.CivilCode.Editions

namespace CnLaw.Semantics.CivilCommercial.CivilCode.LegacyAcceptance
open CnLaw CnLaw.Syntax CnLaw.Objects

/-! Article 1124(2) only. The words set a period relative to knowledge
of the legacy. Death and knowledge of death are interpretive anchors
requiring separate evidence, not additional statutory words. -/
formalized_article article1124
  retained_from .«enacted2020-05-28»
  source 1124
  where
  | S acceptance source "2"
    | S as declarationRule
      | NOUN "受遗赠人" .nsubj => model legatee : ObjectRef :=
          (.category ⟨"cn.classification.succession-role"⟩ ⟨"cn.succession.legatee"⟩)
      | VERB
        | AUX "应当" .aux => model procedure : NKind := .procedure
        | ADP .adjunction .obl as declarationWindow,
            { interpretations :=
              { alternatives :=
                [{ key := `caseDeath,
                    program := .deadline `acceptance.declarationWindow .opening [.systematic] .unverified
                      "石景山法院公开案例说明（推论）"
                      ⟨"https://www.bj148.org/fwts/202402/t20240221_1663000.html",20240221,
                        [("prior-knowledge","起算点应当是被继承人死亡之日"),
                         ("subsequent-knowledge","被遗赠人知道受遗赠之日")]⟩ },
                 { key := `draftNotice,
                    program := .deadline `acceptance.declarationWindow .openingNotice [.literal] .counterfactual
                      "最高人民法院继承编解释（二）征求意见稿第十二条"
                      ⟨"https://www.court.gov.cn/zixun/xiangqing/516691.html",20261110,
                        [("12.1","在知道被继承人死亡之日起六十日内"),
                         ("12.2","自知道受遗赠之日起六十日内")]⟩ }]
                window := .retainedFrom .«enacted2020-05-28»
                context := some (.periodPolicy .excludeStartDay .rolloverToNextWorkday
                  ⟨"https://www.gjxfj.gov.cn/2020-05/28/c_139952976.htm",20200528,
                    [("201","开始的当日不计入"),("203","以法定休假日结束的次日为期间的最后一日")]⟩) } }
          | ADP "在"
          | NOUN .obl
            | S .adjunction .advcl as knowledgeEvent
              | VERB "知道" => model knowledge : ObjectId := ⟨"cn.action.know"⟩
              | NOUN "受遗赠" .obj => model legacy : ObjectId := ⟨"cn.succession.legacy"⟩
              | PART "后" .mark => model afterKnowledge : Tense.Connective.Relation := .after
            | NOUN as duration
              | NUM "六十" .nummod => model days : Nat := 60
              | NOUN "日" => model calendarDay : CnLaw.Quantitative.Unit := .calendarDay
            | ADP "内" .case => model withinMarker : NumericComparison true true := .le
        | PUNCT "，"
        | VERB "作出" => model makeDeclaration : ObjectId := ⟨"cn.action.makeDeclaration"⟩
        | NOUN .obj
          | VERB .adjunction .acl
            | VERB
              | VERB "接受" => model accept : ObjectId := ⟨"cn.action.accept"⟩
              | CCONJ "或者"
              | VERB "放弃" .conj => model waive : ObjectId := ⟨"cn.action.waive"⟩
            | NOUN "受遗赠" .obj => model declarationObject := acceptance.legacy
            | PART "的" .case
          | NOUN "表示" => model declaration : ObjectId := ⟨"cn.succession.legacyDeclaration"⟩
    | PUNCT "；"
    | S .conj as silenceRule
      | VERB
        | S .conditional as lapsePremise
          | VERB condition
            | VERB "到期" .advmod as expiry,
                { deadlineSource := .expiredFrom `acceptance.declarationWindow }
            | ADV "没有" .advmod => model silence : SourceOperation := .negation
            | VERB "表示" => model noDeclaration := acceptance.declaration
          | PART "的" .mark
        | PUNCT "，"
        | VERB "视为" => model effect : NKind := .effect
        | VERB .ccomp
          | VERB "放弃" => model deemedWaiver := acceptance.waive
          | NOUN "受遗赠" .obj => model deemedObject := acceptance.legacy
    | PUNCT "。"

end CnLaw.Semantics.CivilCommercial.CivilCode.LegacyAcceptance

/- CNLAW-EMBEDDED-TESTS
-- @audit-tag civil-legacy-acceptance-case
import CnLaw.Semantics.CivilCommercial.CivilCode.«6-Succession».«1124-LegacyAcceptance»
import CnLaw.Semantics.CivilCommercial.Succession.LegacyAcceptance
import CnLaw.Kernel.Syntax.Tree.Corpus
import CnLaw.Generated.Corpus.National.cn_03_001
import CnLaw.Kernel.Syntax.Tree.Quantity
import CnLaw.Kernel.Syntax.Tree.DeadlineEvidence
import CnLaw.Kernel.Syntax.Artifact.Codec
import CnLawNational.N.CivilCommercial.S001.Part013

namespace CivilLegacyAcceptanceFixture
open CnLaw CnLaw.Syntax.Static CnLaw.Syntax.Static.Corpus
open CnLaw.Semantics.CivilCommercial.CivilCode
open CnLaw.Semantics.CivilCommercial.CivilCode.LegacyAcceptance
open CnLaw.TimePeriod CnLaw.Syntax.NodeCompetition CnLaw.Organization

-- Independent corpus/civil_code_succession.md, manifest-pinned SHA256;
-- the National extraction is checked separately, not used to create
-- an expected quote from the authored syntax.
private def quote : String :=
  "受遗赠人应当在知道受遗赠后六十日内，作出接受或者放弃受遗赠的表示；到期没有表示的，视为放弃受遗赠。"
-- The independently generated archive verifies the entire Civil Code
-- snapshot and its individual succession-file pin:
-- 695f35a7f487e009ac2785a7f40c54d88856bd7bc55ef5f033f1a3a53a7e6f95.
private abbrev archive := CnLaw.Generated.Corpus.National.cn_03_001.archive

private def sourceChecks : Bool := (show Option Bool from do
  guard (!Corpus.coversDocument archive [article1124] .«enacted2020-05-28» (.ordinary 1124))
  let db ← (Corpus.registryFor archive editionFamily.reference? [article1124]).toOption
  let s ← (db.atEdition (article1124.key `acceptance) .«enacted2020-05-28»).toOption
  let [norm] := CnLawNational.N.CivilCommercial.S001.i_1567.rules | none
  let root ← (query s `acceptance).toOption
  let length ← (query s `acceptance.duration).toOption
  let number ← (query s `acceptance.days).toOption
  let unit ← (query s `acceptance.calendarDay).toOption
  let measure ← length.cursor.measure.toOption
  let event ← (query s `acceptance.knowledgeEvent).toOption
  let marker ← (query s `acceptance.afterKnowledge).toOption
  let window ← (query s `acceptance.declarationWindow).toOption
  let withinMarker ← (query s `acceptance.withinMarker).toOption
  let lapse ← (query s `acceptance.lapsePremise).toOption
  let silence ← (query s `acceptance.silence).toOption
  let effect ← (query s `acceptance.effect).toOption
  guard (s.ref.key == "2020-05-28" &&
    s.record.site.position.sha256 == "326230a203be22abd8c7f14235a117b80018bbdb9f97288c69f5c0345b9cdbe5" &&
    s.record.site.position.path == [2,1] &&
    s.record.site.source.provision.article == .ordinary 1124 &&
    s.record.site.source.provision.paragraph == "2" &&
    s.record.site.source.quotation == quote && root.cursor.spelling == quote &&
    norm.quote == quote && norm.who == "受遗赠人" &&
    norm.«when» == "知道受遗赠后六十日内" && norm.amt == "六十日" &&
    measure.amount == 60 && measure.scale == .calendarDay &&
    measure.number.id == number.id && measure.unit.id == unit.id &&
    event.cursor.spelling == "知道受遗赠后" && marker.cursor.spelling == "后" &&
    marker.cursor.binding.any (·.meaning == some (.eventTimeRelation .after)) &&
    window.cursor.node.start ≤ event.id && event.id ≤ window.id &&
    window.cursor.node.start ≤ length.id && length.id ≤ window.id &&
    window.cursor.node.start ≤ withinMarker.id && withinMarker.id ≤ window.id &&
    withinMarker.cursor.binding.any (·.meaning == some (.numericComparison .le)) &&
    lapse.cursor.node.start ≤ silence.id && silence.id ≤ lapse.id &&
    silence.cursor.binding.any (·.meaning == some (.operation .negation)) &&
    effect.cursor.modality == some .effect)
  return true).getD false

#guard sourceChecks

-- The period quantity comes from the selected statutory source, not from
-- a second handwritten sixty-day model. These comparisons do not select
-- an authoritative interpretation; the two start dates are hypotheses.
private def sourcePeriod : Option PeriodSpec := do
  let db ← (Corpus.registryFor archive editionFamily.reference? [article1124]).toOption
  let s ← (db.atEdition (article1124.key `acceptance) .«enacted2020-05-28»).toOption
  let length ← (query s `acceptance.duration).toOption
  let measure ← length.cursor.measure.toOption
  let marker ← (query s `acceptance.withinMarker).toOption
  guard (measure.scale == .calendarDay && measure.amount > 0 &&
    marker.cursor.binding.any (·.meaning == some (.numericComparison .le)))
  return .days measure.amount

private def onObservedDates : Bool := (show Option Bool from do
  let spec ← sourcePeriod
  let death : Ymd := ⟨2022,7,3⟩
  let display : Ymd := ⟨2022,7,5⟩
  let written : Ymd := ⟨2022,7,24⟩
  let n := display.toOrdinal - death.toOrdinal
  -- All possible published notice dates are timely; an exact notice
  -- date is not asserted. Test each possibility using one common schedule.
  guard ((List.range (n+1)).all fun offset =>
    match death.addDays? offset with
    | none => false
    | some learned =>
      checkPeriodAt learned written spec .excludeStartDay .rolloverToNextWorkday
        (fun _ => .unknown) none == .determined .timely)
  return true).getD false

#guard onObservedDates

private def onDelayedHypothesis : Bool := (show Option Bool from do
  let spec ← sourcePeriod
  let death : Ymd := ⟨2026,1,10⟩
  let notice : Ymd := ⟨2026,3,26⟩
  let declared : Ymd := ⟨2026,3,27⟩
  let lastDeath : Ymd := ⟨2026,3,11⟩
  let lastNotice : Ymd := ⟨2026,5,25⟩
  let sched : DaySchedule := fun d =>
    if d == lastDeath || d == lastNotice then .workday else .unknown
  -- The workday statuses above are shared explicit hypothetical facts,
  -- not observations from the actual court file.
  let eval := fun start day clock =>
    checkPeriodAt start day spec .excludeStartDay .rolloverToNextWorkday sched clock
  guard (eval death declared none == .determined .expired &&
    eval notice declared none == .determined .timely &&
    eval death lastDeath none == .unknown .missingLastDayClock &&
    eval death lastDeath (some (1440,1440)) == .determined .timely &&
    eval death lastDeath (some (1001,1000)) == .determined .expired &&
    checkPeriodAt death declared spec .excludeStartDay .rolloverToNextWorkday
      (fun _ => .unknown) none == .unknown .missingHolidayData &&
    checkPeriodAt death declared spec .excludeStartDay .rolloverToNextWorkday
      (fun _ => .conflict) none == .unknown .scheduleConflict)
  return true).getD false

#guard onDelayedHypothesis

-- The consultation text (Art. 12) has two independent conditions:
-- prior knowledge of the disposition, and the date of learning of the
-- opening event. In the post-opening branch, actual knowledge of the
-- disposition is required; knowledge of opening cannot substitute for it.
private def openingEvidenceControls : Bool := (show Option Bool from do
  let spec ← sourcePeriod
  let death : Ymd := ⟨2026,1,10⟩
  let earlier : Ymd := ⟨2026,1,9⟩
  let notice : Ymd := ⟨2026,3,26⟩
  let knowledge : Ymd := ⟨2026,4,1⟩
  let declaration : Ymd := ⟨2026,4,2⟩
  let firstEnd : Ymd := ⟨2026,3,11⟩
  let sched : DaySchedule := fun d => if d == firstEnd then .workday else .unknown
  let observation : DeadlineObservation := ⟨declaration,sched,none⟩
  let priorCase : OpeningKnowledgeEvidence := ⟨some death,some notice,some earlier,.established⟩
  let subsequentCase : OpeningKnowledgeEvidence := ⟨some death,some notice,some knowledge,.negated⟩
  let read := fun evidence reading => deadlineStatus spec .excludeStartDay
    .rolloverToNextWorkday observation (OpeningKnowledgeEvidence.anchor evidence reading)
  return priorCase.anchor .opening == some death &&
    priorCase.anchor .openingNotice == some notice &&
    read priorCase .opening == .negated && read priorCase .openingNotice == .established &&
    subsequentCase.anchor .opening == some knowledge && subsequentCase.anchor .openingNotice == some knowledge &&
    read subsequentCase .opening == .established && read subsequentCase .openingNotice == .established &&
    ({subsequentCase with knowledgeOfEvent := none} : OpeningKnowledgeEvidence).anchor .openingNotice == none &&
    ({subsequentCase with knowledgeOfEvent := none} : OpeningKnowledgeEvidence).anchor .opening == none &&
    ({subsequentCase with knowledgeOfEvent := some earlier} : OpeningKnowledgeEvidence).anchor .openingNotice == none &&
    ({priorCase with knowledgeOfEvent := some knowledge} : OpeningKnowledgeEvidence).anchor .opening == none &&
    ({priorCase with knowledgeOfOpening := some earlier} : OpeningKnowledgeEvidence).anchor .opening == none &&
    ({priorCase with priorKnowledge := .undetermined} : OpeningKnowledgeEvidence).anchor .opening == none &&
    ({priorCase with priorKnowledge := .undetermined} : OpeningKnowledgeEvidence).anchor .openingNotice == none &&
    read {priorCase with priorKnowledge := .undetermined} .opening == .undetermined &&
    read {priorCase with knowledgeOfOpening := none} .openingNotice == .undetermined).getD false

#guard openingEvidenceControls

-- Independently checked documentary excerpts from the official public
-- pages. This roster is not computed from the author's interpretation
-- declaration, and it does not grant normative force to either reading.
private def documents : List DocumentaryPin :=
  [⟨"https://www.bj148.org/fwts/202402/t20240221_1663000.html",20240221,
    [("prior-knowledge","起算点应当是被继承人死亡之日"),
     ("subsequent-knowledge","被遗赠人知道受遗赠之日")]⟩,
   ⟨"https://www.court.gov.cn/zixun/xiangqing/516691.html",20261110,
    [("12.1","在知道被继承人死亡之日起六十日内"),
     ("12.2","自知道受遗赠之日起六十日内")]⟩,
   ⟨"https://www.gjxfj.gov.cn/2020-05/28/c_139952976.htm",20200528,
    [("201","开始的当日不计入"),("203","以法定休假日结束的次日为期间的最后一日")]⟩]

private def canonicalCertificates : Option Bool := do
  let db ← (Corpus.registryFor archive editionFamily.reference? [article1124]).toOption
  let s ← (db.atEdition (article1124.key `acceptance) .«enacted2020-05-28»).toOption
  let window ← (query s `acceptance.declarationWindow).toOption
  let wrong ← (query s `acceptance.duration).toOption
  let group ← (window.cursor.declaredDeadline documents).toOption
  let expiry ← (query s `acceptance.expiry).toOption
  guard (group.holder.identity == (.category ⟨"cn.classification.succession-role"⟩ ⟨"cn.succession.legatee"⟩ : CnLaw.Objects.ObjectRef) &&
    expiry.cursor.expiredDeadline.toOption.isNone &&
    (expiry.cursor.expiredPeriodSource.toOption.map (·.scope.id)) == some window.id &&
    (window.cursor.expiredPeriodSource).toOption.isNone &&
    (window.cursor.declaredDeadline []).toOption.isNone &&
    (window.cursor.declaredDeadline (documents ++ documents)).toOption.isNone &&
    (wrong.cursor.declaredDeadline documents).toOption.isNone &&
    group.roster.preferred.isNone &&
    group.roster.alternatives.map (·.program.status) == [.unverified,.counterfactual])
  let d : Ymd := ⟨2026,1,10⟩
  let n : Ymd := ⟨2026,3,26⟩
  let a : Ymd := ⟨2026,3,27⟩
  let early : Ymd := ⟨2026,1,9⟩
  let last : Ymd := ⟨2026,3,11⟩
  let event : DeadlineCaseInstance :=
    ⟨⟨⟨"hypothetical:declaration"⟩,a⟩,⟨"hypothetical:legatee"⟩,⟨"hypothetical:legacy"⟩⟩
  let observed : DeadlineObservation := ⟨a,(fun day => if day == last then .workday else .unknown),none⟩
  let key := group.knowledgeKey event
  let dates := [(key .opening,d),(key .openingNotice,n),(key .eventKnowledge,early)]
  let prior := [(key .priorKnowledge,FactStatus.established),(key .holderEligibility,.established)]
  let hypothetical ← (group.prepareCase event observed dates prior).toOption
  let unknown ← (group.prepareCase event observed dates [(key .holderEligibility,.established)]).toOption
  let noEligibility ← (group.prepareCase event observed dates [(key .priorKnowledge,.established)]).toOption
  let falseEligibility ← (group.prepareCase event observed dates
    [(key .priorKnowledge,.established),(key .holderEligibility,.negated)]).toOption
  let wrongActor := {event with person := ⟨"hypothetical:other-person"⟩}
  let wrongMatter := {event with matter := ⟨"hypothetical:other-legacy"⟩}
  let wrongOccurrence := {event with event := {event.event with event := ⟨"hypothetical:other-declaration"⟩}}
  let otherActor ← (group.prepareCase wrongActor observed dates prior).toOption
  let otherMatter ← (group.prepareCase wrongMatter observed dates prior).toOption
  let otherOccurrence ← (group.prepareCase wrongOccurrence observed dates prior).toOption
  let duplicate ← (group.prepareCase event observed (dates ++ dates) prior).toOption
  let exactOpening := key .opening
  let wrongSource := {exactOpening with occurrence := group.scope}
  let wrongOwner ← (group.prepareCase event observed
    [(wrongSource,d),(key .openingNotice,n),(key .eventKnowledge,early)] prior).toOption
  let windows := articlePreparedWindows.windowIndex articleOrdinals.editions
  let candidates := group.candidates windows
  let certificates := group.certificates windows [(hypothetical,20261231)]
  let noDifference := fun cases => (group.certificates windows cases).isEmpty
  guard ((hypothetical.expiryStatuses expiry.cursor).toOption == some [(`caseDeath,.established),(`draftNotice,.negated)] &&
    (unknown.expiryStatuses expiry.cursor).toOption == some [(`caseDeath,.undetermined),(`draftNotice,.undetermined)] &&
    (hypothetical.expiryStatuses wrong.cursor).toOption.isNone &&
    hypothetical.statuses == [(`caseDeath,.negated),(`draftNotice,.established)] &&
    certificates.size == 1 &&
    (missingPairs (coverage candidates certificates)).isEmpty &&
    noDifference [(hypothetical,20261109)] &&
    noDifference [(unknown,20261231),(noEligibility,20261231),(falseEligibility,20261231),
      (otherActor,20261231),(otherMatter,20261231),
      (otherOccurrence,20261231),(duplicate,20261231),(wrongOwner,20261231)])
  -- Genuine case: only the death and written declaration dates are
  -- independently established in this point record. The publication
  -- does not settle prior knowledge or the exact first notice date.
  let actual : DeadlineCaseInstance := ⟨⟨⟨"bj148:20240221:written"⟩,⟨2022,7,24⟩⟩,
    ⟨"bj148:20240221:legatee"⟩,⟨"bj148:20240221:property"⟩⟩
  let actualObs : DeadlineObservation := ⟨actual.event.instant,(fun _ => .unknown),none⟩
  let actualKey := group.knowledgeKey actual
  let actualFacts ← (group.prepareCase actual actualObs [(actualKey .opening,⟨2022,7,3⟩)]
    [(actualKey .holderEligibility,.established)]).toOption
  return actualFacts.statuses == [(`caseDeath,.undetermined),(`draftNotice,.undetermined)] &&
    noDifference [(actualFacts,20261231)]

#guard canonicalCertificates == some true

open CnLaw.Syntax.Static.Artifact in
private def deadlinePacketChecks : Option Bool := do
  let packet ← (Packet.fromArticles "cn_03_001" articleOrdinals editionFamily.reference? [article1124]).toOption
  let bound := 64*1024*1024
  let verified ← (verify bound packet (encode packet)).toOption
  guard (agrees verified.decoded packet &&
    ([3,4,5,6].all fun schema => !(decode bound (encode {packet with schema})).isOk))
  let [recovered] ← (verified.decoded.toArticles "cn_03_001" articleOrdinals editionFamily.reference?).toOption | none
  let db ← (Corpus.registryFor archive editionFamily.reference? [recovered]).toOption
  let s ← (db.atEdition (recovered.key `acceptance) .«enacted2020-05-28»).toOption
  let window ← (query s `acceptance.declarationWindow).toOption
  let group ← (window.cursor.declaredDeadline documents).toOption
  let removedPolicy := {packet with articles := packet.articles.map fun article =>
    {article with sentences := article.sentences.map fun sentence =>
      {sentence with rows := sentence.rows.map fun row =>
        {row with row := {row.row with grammar := {row.row.grammar with
          references := row.row.grammar.references.map fun link => match link with
            | .alternatives (.eventDeadline roster) =>
              .alternatives (.eventDeadline {roster with context := none})
            | _ => link}}}}}}
  guard (!(verify bound packet (encode removedPolicy)).isOk)
  let decoded ← (decode bound (encode removedPolicy)).toOption
  let [changed] ← (decoded.toArticles "cn_03_001" articleOrdinals editionFamily.reference?).toOption | none
  let missingDb ← (Corpus.registryFor archive editionFamily.reference? [changed]).toOption
  let missingSource ← (missingDb.atEdition (changed.key `acceptance) .«enacted2020-05-28»).toOption
  let missingScope ← (query missingSource `acceptance.declarationWindow).toOption
  guard ((missingScope.cursor.declaredDeadline documents).toOption.isNone)
  return group.roster.context.isSome && group.roster.keys == [`caseDeath,`draftNotice] &&
    group.roster.alternatives.map (·.program.status) == [.unverified,.counterfactual]

#guard deadlinePacketChecks == some true





open CnLaw.Semantics.LegacyAcceptance in
private def actualPromptCase : Bool := Id.run do
  -- Beijing political/legal portal, 2024-02-21, account of Shijingshan
  -- court: death 2022-07-03; will displayed at funeral 07-05; written
  -- acceptance 07-24. No exact first-notice date is published.
  let death : Ymd := ⟨2022,7,3⟩
  let display : Ymd := ⟨2022,7,5⟩
  let writing : Ymd := ⟨2022,7,24⟩
  unless [death,display,writing].all Ymd.valid do return false
  let d := death.toOrdinal
  let upper := display.toOrdinal
  let accepted := writing.toOrdinal
  -- No closing-calendar evidence needed before the nominal last day.
  let cal : ClosingCalendar := fun _ => none
  return upper-d == 2 && accepted-d == 21 &&
    assessAt cal .caseDeath d (.beforeDeath none) accepted none == .within &&
    assessAt cal .draftNotice d (.beforeDeath none) accepted none == .unestablished &&
    (List.range (upper-d+1)).all (fun n =>
      [Reading.caseDeath,.draftNotice].all (fun r =>
        assessAt cal r d (.beforeDeath (some (d+n))) accepted none == .within &&
        assessAt cal r d (.afterOpening (some (d+n))) accepted none == .within))

#guard actualPromptCase

open CnLaw.Semantics.LegacyAcceptance in
private def delayedHypothesis : Bool := Id.run do
  -- #172 hypothetical, not an adjudicated fact. Verified dates are only
  -- assumptions of this scenario; both nominal last days are assumed workdays.
  let death : Ymd := ⟨2026,1,10⟩
  let notice : Ymd := ⟨2026,3,26⟩
  let writing : Ymd := ⟨2026,3,27⟩
  let firstLast : Ymd := ⟨2026,3,11⟩
  let secondLast : Ymd := ⟨2026,5,25⟩
  unless [death,notice,writing,firstLast,secondLast].all Ymd.valid do return false
  let d := death.toOrdinal
  let n := notice.toOrdinal
  let a := writing.toOrdinal
  let cal : ClosingCalendar := fun day =>
    if day == firstLast.toOrdinal || day == secondLast.toOrdinal then some day else none
  return n-d == 75 && a-d == 76 &&
    deadline cal d == some firstLast.toOrdinal &&
    deadline cal n == some secondLast.toOrdinal &&
    assessAt cal .caseDeath d (.beforeDeath (some n)) a none == .late &&
    assessAt cal .draftNotice d (.beforeDeath (some n)) a none == .within &&
    assessAt (fun _ => none) .caseDeath d (.beforeDeath (some n)) a none == .unestablished &&
    assessAt cal .draftNotice d (.beforeDeath none) a none == .unestablished &&
    assessAt cal .caseDeath d (.beforeDeath (some (d-1))) a none == .unestablished &&
    lateNoticeStatus .caseDeath == .unverified &&
    lateNoticeStatus .draftNotice == .counterfactual &&
    !(lateNoticeStatus .caseDeath).inCurrentRuleSet &&
    !(lateNoticeStatus .draftNotice).inCurrentRuleSet

#guard delayedHypothesis
end CivilLegacyAcceptanceFixture
CNLAW-END-TESTS -/
