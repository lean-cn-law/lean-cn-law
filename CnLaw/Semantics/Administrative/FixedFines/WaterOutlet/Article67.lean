import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Administrative.FixedFines.WaterOutlet.Editions

/-! Historical comparison of the independently pinned 2016 consolidated Water
Law, Article 67 paragraph 1, and its two unadopted readings. This source does
not determine current-law applicability or any later revision or overlapping
Ecology Code regime. The archive includes paragraph 2 without formalizing it. -/

namespace CnLaw.Semantics.FixedFine.WaterOutlet
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.LegalModel

formalized_article article67 retained_from .amended2016 where
  | S outletPenalty source 67 "1"
    | VERB
      | S .conditional .all
        | S .advcl .all
          | VERB .all
            | ADP .adjunction .obl condition protectedArea
              | ADP "在", { relationSlot := .participant ⟨"role.location"⟩ }
              | NOUN .obl
                | NOUN .nmod
                  | NOUN "饮用水" .nmod => model drinkingWater : ObjectId := ⟨"cn.water.drinkingWater"⟩
                  | NOUN "水源" => model waterSource : ObjectId := ⟨"cn.water.source"⟩
                | NOUN "保护区" => model protectedArea : ObjectId := ⟨"cn.environment.protectionArea"⟩
                | ADP "内" .case
            | VERB condition installedOutlet
              | VERB "设置" => model installedOutlet : ObjectId := ⟨"cn.action.install"⟩
              | NOUN "排污口" .obj => model outlet : ObjectId := ⟨"cn.water.pollutionOutlet"⟩
          | PART "的" .mark
        | PUNCT "，"
        | VERB as orderFrame condition order
          | ADP .adjunction .obl
            | ADP "由" => model orderActorRole : ArgumentStructure.ThetaRole := .agent
            | NOUN .obl
              | NOUN "县级" .nmod => model countyLevel : ObjectId := ⟨"cn.rank.local.county"⟩
              | ADP "以上" .nmod => model inclusive : ObjectId := ⟨"relation.rank.atLeast"⟩
              | NOUN "地方人民政府" => model localGovernment : ObjectRef :=
                  (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_government"⟩)
          | VERB "责令" => model order : ObjectId := ⟨"cn.action.order"⟩
          | VERB .xcomp
            | ADV "限期" .advmod as deadline,
                { deadlineSource := .specifiedBy `outletPenalty.order }
            | VERB
              | VERB "拆除" export_term removalActionTerm => model orderedRemoval : ObjectId := ⟨"cn.action.remove"⟩ =>
                  { argumentSources := [{ role := .obj, target := `outletPenalty.outlet }] }
            | PUNCT "、"
            | VERB .conj
              | VERB "恢复" export_term restorationActionTerm => model orderedRestoration : ObjectId := ⟨"cn.action.restore"⟩
              | NOUN "原状" .obj export_term originalStateTerm => model originalState : ObjectId := ⟨"cn.water.originalState"⟩
        | PUNCT "；"
        | S .advcl .all
          | ADV .advmod condition overdue
            | ADV "逾期" .advmod as overdue,
                { deadlineSource := .expiredFrom `outletPenalty.deadline }
          -- Neither reading has been adopted. Only the group operator differs.
          | VERB .all as omissionGroup,
              { interpretations :=
                  { alternatives :=
                      [{ key := `bothMissing
                         program := .grouping `outletPenalty.omissionGroup .all [.literal]
                           "第67条第1款并列否定的合取假设" "仅比较共同前提满足后两项遗漏的组合，待复核" },
                       { key := `anyMissing
                         program := .grouping `outletPenalty.omissionGroup .any [.systematic,.purposive]
                           "第67条第1款未完整履行责令事项的假设" "仅比较共同前提满足后两项遗漏的组合，待复核" }]
                    window := .retainedFrom .amended2016 } }
            | VERB .not
              | ADV "不" .advmod => model removalNegation : SourceOperation := .negation
              | VERB condition removed
                | VERB "拆除" => use_term outletPenalty.removalActionTerm as removed =>
                    { argumentSources := [{ role := .obj, target := `outletPenalty.outlet }] }
            | PUNCT "、"
            | VERB .conj .not
              | ADV "不" .advmod => model restorationNegation : SourceOperation := .negation
              | VERB condition restored
                | VERB "恢复" => use_term outletPenalty.restorationActionTerm as restored
                | NOUN "原状" .obj => use_term outletPenalty.originalStateTerm
          | PART "的" .mark
      | PUNCT "，"
      | VERB
        | VERB as enforcementFrame
          | ADV "强行" .advmod => model coerciveManner : LexicalModifier := .coerciveExecution
          | VERB
            | VERB "拆除" => use_term outletPenalty.removalActionTerm as enforceRemoval =>
                { argumentSources := [{ role := .obj, target := `outletPenalty.outlet }] }
          | PUNCT "、"
          | VERB .conj
            | VERB "恢复" => use_term outletPenalty.restorationActionTerm as enforceRestoration
            | NOUN "原状" .obj => use_term outletPenalty.originalStateTerm
        | PUNCT "，"
        | VERB .conj as fineFrame model fineDuty : NKind := .duty
          | ADV "并" .advmod => model additiveFine : LexicalModifier := .additiveFocus
          | VERB "处" => model imposeFine : ObjectId := ⟨"cn.action.impose"⟩
          | NOUN .obj
            | NUM .nummod
              | NUM
                | NUM "五万" .nummod => model minimumFine : Nat := 50000
                | NOUN "元" => model minimumUnit : Quantitative.Unit := .yuan
              | ADJ "以上" => model minimumComparison : NumericComparison true true := .ge
            | NUM .nummod
              | NUM
                | NUM "十万" .nummod => model maximumFine : Nat := 100000
                | NOUN "元" => model maximumUnit : Quantitative.Unit := .yuan
              | ADJ "以下" => model maximumComparison : NumericComparison true true := .le
            | PART "的" .case
            | NOUN "罚款" => model fine : ObjectId := ⟨"cn.administration.fine"⟩
    | PUNCT "。"

end CnLaw.Semantics.FixedFine.WaterOutlet

/- CNLAW-EMBEDDED-TESTS
-- @audit-tag water-outlet-competition-case
import CnLaw.Semantics.Administrative.FixedFines.WaterOutlet.Article67
import CnLaw.Kernel.Syntax.Tree.Corpus
import CnLaw.Generated.Corpus.National.cn_07_007
import CnLaw.Kernel.Syntax.Tree.Quantity
import CnLaw.Kernel.Syntax.Tree.Audit
import CnLaw.Kernel.Syntax.Reference.Competition.Grouping
import CnLawNational.N.Ecology.S007.Part001

namespace WaterOutletCompetitionFixture
open CnLaw CnLaw.Syntax.Static CnLaw.Syntax.Static.Corpus CnLaw.Objects CnLaw.Organization
open CnLaw.TimePeriod CnLaw.Syntax.NodeCompetition
open CnLaw.Semantics.FixedFine.WaterOutlet

-- Actual manifest-pinned corpus/national/cn_07_007/articles/第067条.md.
-- SHA256 ada44f0ce205ccb22f766d064f5eddd4f8db8cf07554266656260098796d1821.
-- National extraction is independently checked below. Paragraph 2 is
-- present in the archive but not modeled by this expressly limited pilot.
private def quotation : String :=
  "在饮用水水源保护区内设置排污口的，由县级以上地方人民政府责令限期拆除、恢复原状；逾期不拆除、不恢复原状的，强行拆除、恢复原状，并处五万元以上十万元以下的罚款。"
private abbrev archive := CnLaw.Generated.Corpus.National.cn_07_007.archive

private def registry := Corpus.registryFor archive editionFamily.reference? [article67]

private def sourceChecks : Bool := (show Option Bool from do
  guard (!Corpus.coversDocument archive [article67] .amended2016 (.ordinary 67))
  let db ← registry.toOption
  let s ← (db.atEdition (article67.key `outletPenalty) .amended2016).toOption
  let [first,second] := CnLawNational.N.Ecology.S007.i_115.rules | none
  let root ← (query s `outletPenalty).toOption
  let anchor ← (query s `outletPenalty.omissionGroup).toOption
  let group ← (root.declaredGroupingPlans anchor).toOption
  let fine ← (query s `outletPenalty.fineFrame).toOption
  let impose ← (query s `outletPenalty.imposeFine).toOption
  let effect ← (group.quantityConclusion impose.cursor).toOption
  let band := effect.band
  let coercive ← (query s `outletPenalty.coerciveManner).toOption
  let additive ← (query s `outletPenalty.additiveFine).toOption
  let remove ← (query s `outletPenalty.enforceRemoval).toOption
  let restore ← (query s `outletPenalty.enforceRestoration).toOption
  let removalFrame ← (remove.cursor.predicateContentFor none).toOption
  let restorationFrame ← (restore.cursor.predicateContentFor none).toOption
  let fineContent ← (impose.cursor.predicateContentFor none).toOption
  let [removedManner] ← removalFrame.lexicalModifiers.toOption | none
  let [restoredManner] ← restorationFrame.lexicalModifiers.toOption | none
  let [fineManner] ← fineContent.lexicalModifiers.toOption | none
  guard (removedManner.marker.id == coercive.id && restoredManner.marker.id == coercive.id &&
    removedManner.meaning == .lexicalModifier .coerciveExecution &&
    restoredManner.meaning == removedManner.meaning &&
    fineManner.marker.id == additive.id && fineManner.meaning == .lexicalModifier .additiveFocus)
  guard (effect.predicate.occurrence == impose.id && effect.operator == fine.id &&
    effect.modality == .duty)
  return s.ref.key == "2016-07-02" && s.record.site.source.provision.article == .ordinary 67 &&
    s.record.site.source.provision.paragraph == "1" && s.record.site.source.quotation == quotation &&
    root.cursor.spelling == quotation && s.auditLocal.isOk &&
    first.quote ++ "；" ++ second.quote ++ "。" == quotation &&
    first.who == "县级以上地方人民政府" && second.who == first.who &&
    second.amt == "五万元以上十万元以下" &&
    group.roster.keys == [`bothMissing,`anyMissing] && group.roster.preferred.isNone &&
    group.roster.alternatives.all (fun row => row.program.status == .unverified) &&
    group.plans.all (fun (_,plan) => plan.plan.inputs ==
      [`outletPenalty.protectedArea,`outletPenalty.installedOutlet,`outletPenalty.order,
       `outletPenalty.overdue,`outletPenalty.removed,`outletPenalty.restored]) &&
    band.lower.limit.amount == 50000 && band.upper.limit.amount == 100000 &&
    band.lower.limit.scale == .yuan && band.upper.limit.scale == .yuan &&
    band.lower.operation == .ge && band.upper.operation == .le).getD false

#guard sourceChecks

private def hypotheticalCaseChecks : Bool := (show Option Bool from do
  let db ← registry.toOption
  let s ← (db.atEdition (article67.key `outletPenalty) .amended2016).toOption
  let root ← (query s `outletPenalty).toOption
  let anchor ← (query s `outletPenalty.omissionGroup).toOption
  let group ← (root.declaredGroupingPlans anchor).toOption
  let install ← (query s `outletPenalty.installedOutlet).toOption
  let order ← (query s `outletPenalty.order).toOption
  let issuer ← (query s `outletPenalty.localGovernment).toOption
  let outlet ← (query s `outletPenalty.outlet).toOption
  let removal ← (query s `outletPenalty.removed).toOption
  let restoration ← (query s `outletPenalty.restored).toOption
  let fine ← (query s `outletPenalty.fineFrame).toOption
  let impose ← (query s `outletPenalty.imposeFine).toOption
  let effect ← (group.quantityConclusion impose.cursor).toOption
  let band := effect.band
  guard (effect.predicate.occurrence == impose.id && effect.operator == fine.id &&
    effect.modality == .duty)
  let assessed : Ymd := ⟨2020,1,11⟩
  let context : SourceCaseContext Ymd := {
    site := s.record.site
    assessment := ⟨⟨"hypothetical:assessment"⟩,assessed⟩
    person := ⟨"hypothetical:addressee"⟩
    matter := ⟨"hypothetical:outlet"⟩
    events := [⟨install.id,⟨⟨"hypothetical:install"⟩,⟨2020,1,1⟩⟩⟩,
      ⟨order.id,⟨⟨"hypothetical:order"⟩,⟨2020,1,2⟩⟩⟩,
      ⟨removal.id,⟨⟨"hypothetical:removal-state"⟩,assessed⟩⟩,
      ⟨restoration.id,⟨⟨"hypothetical:restoration-state"⟩,assessed⟩⟩]
    participants := [⟨issuer.id,⟨"hypothetical:competent-issuer"⟩⟩] }
  let observation : DeadlineObservation := {event := assessed,schedule := fun _ => .unknown,clock := none}
  let empty ← (group.prepareScopedCase context [] observation []).toOption
  let evidence ← empty.scopedEvidence
  let [due] := evidence.dateDemands | none
  let keys := evidence.observationDemands
  guard (keys.length == 6 &&
    keys.any (fun key => match key.role with
      | .adjunctObservation frame whereAt => frame.predicate.occurrence == install.id &&
          frame.target.occurrence == outlet.id && whereAt.meaning == .namedRole ⟨"role.location"⟩ &&
          whereAt.qualifications.length == 2
      | _ => false) &&
    (keys.filter (fun key => match key.role with
      | .clauseObservation _ _ _ (some governance) => governance.governor.occurrence == order.id &&
          governance.participant.occurrence == issuer.id &&
          governance.participant.identity == .category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_government"⟩ &&
          governance.participantQualifications.length == 2
      | _ => false)).length == 2)
  let rawFacts := fun p i o a b => keys.map fun key =>
    (key,match key.role with
      | .adjunctObservation .. => p
      | .clauseObservation .. => o
      | .qualifiedCondition _ predicate .. =>
        if predicate.occurrence == removal.id then a
        else if predicate.occurrence == restoration.id then b
        else i
      | _ => .undetermined)
  let dates := [(due,(⟨2020,1,10⟩ : Ymd))]
  let checked := fun p i o a b dues => (group.prepareScopedCase context (rawFacts p i o a b) observation dues).toOption
  let allYes := FactStatus.established
  let partialCase ← checked allYes allYes allYes .established .negated dates
  let unknown ← checked allYes allYes allYes .established .negated []
  let noOrder ← checked allYes allYes .undetermined .established .negated dates
  let windows := articlePreparedWindows.windowIndex articleOrdinals.editions
  let clock : TemporalValidity.EditionClock Ymd := {legalDay := Ymd.toDay}
  guard (partialCase.statuses == [(`bothMissing,.negated),(`anyMissing,.established)] &&
    unknown.statuses == [(`bothMissing,.negated),(`anyMissing,.undetermined)] &&
    noOrder.statuses == unknown.statuses &&
    (group.certificates windows clock [(partialCase,assessed)]).size == 1 &&
    (group.certificates windows clock [(unknown,assessed)]).isEmpty)
  let proposalInstance : ScopedObservationInstance Ymd := ⟨context.assessment,context.person,context.matter⟩
  let proposal := band.demand proposalInstance context.person
  let amount := fun n => (⟨n,.yuan,100⟩ : ScaledMagnitude)
  let samples := fun n => [(proposal,amount n)]
  guard ([4999999,5000000,5000001,10000000,10000001].map
      (fun n => band.assess proposalInstance context.person (samples n)) ==
      [.negated,.established,.established,.established,.negated] &&
    (group.quantityConclusion order.cursor).toOption.isNone &&
    (group.quantityConclusion removal.cursor).toOption.isNone &&
    (effect.assess partialCase windows clock `bothMissing (samples 5000000)).toOption == some .negated &&
    (effect.assess partialCase windows clock `anyMissing (samples 5000000)).toOption == some .established &&
    (effect.assess partialCase windows clock `anyMissing (samples 10000001)).toOption == some .negated &&
    (effect.assess unknown windows clock `anyMissing (samples 5000000)).toOption == some .undetermined &&
    (effect.assess partialCase windows clock `anyMissing []).toOption == some .undetermined)
  let states := [FactStatus.established,.negated,.undetermined]
  return states.all fun a => states.all fun b =>
    ((checked allYes allYes allYes a b dates).map (·.statuses)) ==
      some [(`bothMissing,a.not.and b.not),(`anyMissing,a.not.or b.not)]).getD false

#guard hypotheticalCaseChecks

end WaterOutletCompetitionFixture
CNLAW-END-TESTS -/
