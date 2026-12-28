import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«060-CongressTerm»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«065-StandingCommitteeComposition»

/-!
# 全国人大常委会任期与连续任职限制

任期等长、履职延续、个人连续任职届数须分别核对。届期届满本身不能作为
下届全国人大已经选出新常委会的证据。
-/
namespace CnLaw.Semantics.Constitution.StandingCommitteeDuration

open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution.StandingCommitteeComposition (offices)
open CnLaw.Semantics.Constitution.CongressTerm (termLength)

formalized_article article66
  retained_from .enacted1982
  where
  | S duration source 66 "1"
    -- AI 层级原文：句子｜全国人民代表大会常务委员会每届任期同全国人民代表大会每届任期相同，它行使职权到下届全国人民代表大会选出新的常务委员会为止。
    | VERB as comparison
      | NOUN .nsubj  -- AI 层级原文：名词短语｜全国人民代表大会常务委员会每届任期
        | PROPN "全国人民代表大会常务委员会" .nmod => use_term standing.npcscTerm as committee =>
            { explanation := "实际任期所属机关。" }
        | DET "每届" .det =>
            model everyCommitteeTerm := termLength.eachTerm =>
              { explanation := "逐届适用。" }
        | NOUN "任期" => use_term termLength.tenureTerm as committeeTerm => { explanation := "同第六十条的任期概念。" }
      | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜同全国人民代表大会每届任期
        | ADP "同", { explanation := "引出任期比较对象。" }
        | NOUN .obl  -- AI 层级原文：名词短语｜全国人民代表大会每届任期
          | PROPN "全国人民代表大会" .nmod => use_term powerOrgans.npcTerm as congress =>
              { explanation := "沿用第二条的全国人民代表大会。" }
          | DET "每届" .det =>
              model everyLegislativeTerm := termLength.eachTerm =>
                { explanation := "逐届适用。" }
          | NOUN "任期" => use_term termLength.tenureTerm as legislativeTerm => { explanation := "同第六十条的任期概念。" }
      | ADJ "相同" =>
          model equality : NumericComparison true true := .eq =>
            { explanation := "比较两个实际机关任期，不规定同日起止。" }
    | PUNCT "，"
    | VERB  -- AI 层级原文：动词短语｜它行使职权到下届全国人民代表大会选出新的常务委员会为止
      | PRON "它" .nsubj => model outgoingCommittee := duration.committee =>
          { explanation := "回指本届常委会，不回指后文新一届常委会。" }
      | VERB "行使", { explanation := "本届常委会继续履职，截止条件另核。", value := .term duration.continuesAt }
      | NOUN "职权", { explanation := "延续的是现有职权范围。", value := .term duration.continuesAt }
      | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜到下届全国人民代表大会选出新的常务委员会为止
        | ADP "到"
        | VERB  -- AI 层级原文：动词短语｜下届全国人民代表大会选出新的常务委员会
          | NOUN  -- AI 层级原文：名词短语｜下届全国人民代表大会
            | ADJ "下届",
              { explanation := "选举机关是下届全国人大，须核对应届次。", value := .term duration.continuesAt }
            | PROPN "全国人民代表大会" => use_term powerOrgans.npcTerm as successorElector =>
                { explanation := "选出新常委会的机关。" }
          | VERB "选出" =>
              model completion := FactStatus.not =>
                { explanation := "选出新常委会时原常委会的履职延续结束；缺证时继续待定。" }
          | NOUN  -- AI 层级原文：名词短语｜新的常务委员会
            | ADJ .adjunction  -- AI 层级原文：形容词短语·修饰｜新的
              | ADJ "新",
                { explanation := "新、旧常委会属同一制度机关的不同届次。", value := .term duration.continuesAt }
              | PART "的"
            | NOUN "常务委员会" => use_term standing.npcscTerm as electedBody =>
                { explanation := "这一选举的目标是新一届全国人大常委会。" }
        | PART "为止"
      , { formalization := fun node =>
          model continuesAt :
              (ObjectId → ObjectId → ObjectId → ObjectId →
                (ObjectId → ObjectId → ObjectId → CnLaw.Objects.ObjectRef → ObjectId → CnLaw.Objects.ObjectRef → FactStatus) →
                FactStatus) :=
            (fun event outgoing incomingCongress incomingCommittee observed =>
              if outgoing == incomingCommittee then .undetermined
              else duration.completion
                (observed event outgoing incomingCongress duration.successorElector
                  incomingCommittee duration.electedBody)) => node }
    | PUNCT "。"
  | S consecutiveTenure source 66 "2"  -- AI 层级原文：句子｜委员长、副委员长连续任职不得超过两届。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜委员长、副委员长
      | NOUN "委员长" => use_term offices.chairTerm as chair =>
          { explanation := "对应常委会职务。" }
      | PUNCT "、", { explanation := "连接同一谓语支配的职务。" }
      | NOUN "副委员长" .conj => use_term offices.viceChairTerm as viceChair =>
          { explanation := "对应常委会职务。" }
    | VERB as limitFrame  -- AI 层级原文：动词短语｜连续任职不得超过两届
      | VERB .adjunction .advcl  -- AI 层级原文：动词短语·修饰｜连续任职
        | ADV "连续" .advmod =>
            model consecutive : ObjectId := ⟨"cn.constitution.art66.consecutive"⟩ =>
              { explanation := "限制的是连续任职。" }
        | VERB "任职" =>
            model holding : ObjectId := ⟨"cn.constitution.art66.holding"⟩ =>
              { explanation := "计数对象为连续任职的届数。" }
      | AUX "不得" .aux => model force : NKind := .prohibition => { explanation := "禁止超出两届。" }
      | VERB "超过" =>
          model exceed : NumericComparison true true := .gt =>
            { explanation := "恰好两届在本上限以内。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜两届
        | NUM "两" .nummod => model maximum : Nat := 2 => { explanation := "连续届数的上限。" }
        | NOUN "届" => model termCount : CnLaw.Semantics.ComparisonConditions.Unit := .count =>
            { explanation := "按连续任职的届数计。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StandingCommitteeDuration

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Query.Quantifiers
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«066-StandingCommitteeDuration»
import CnLawNational.N.Constitution.S001.Part002

open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Semantics.Constitution CnLaw.Syntax
open CnLaw.Semantics.Constitution.StandingCommitteeComposition (offices)
open CnLaw.Semantics.Constitution.StandingCommitteeDuration
open CnLawNational.N.Constitution.S001

private def rows := article66.reviewProjection.get.sentences
example : duration.congress = GeneralPrinciple.powerOrgans.npcTerm.exportedModel.value := rfl
example : duration.successorElector = GeneralPrinciple.powerOrgans.npcTerm.exportedModel.value := rfl

#guard rows.length == 12
#guard (rows.map (·.source.provision.edition)).eraseDups.length == 6

-- The independent extraction combines term equality and transition in one record.
-- It supplies each paragraph's quotation and the second paragraph's explicit cap.
#guard (rows.filter (·.source.provision.edition == "2018-03-11")).all fun row =>
  let item := if row.source.provision.paragraph == "1" then i_146 else i_147
  match item.rules with
  | [rule] => rule.quote == row.source.quotation && item.loc.valid &&
    item.loc.sec.articleId == .ordinary 66 && item.loc.path == row.source.provision.paragraph
  | _ => false
#guard i_147.rules.any (·.kind == .prohibition) &&
  consecutiveTenure.force == .prohibition && consecutiveTenure.maximum == 2

#guard duration.equality.test 6 6 && !duration.equality.test 5 6

-- The pronoun and the successor institution have the same legal identity,
-- but distinct source positions. The compiler's ordinary direct reference
-- must resolve to the outgoing occurrence, not the later lexical occurrence.
#guard [Edition.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018].all fun edition =>
  (duration.outgoingCommittee.queryAt edition).any fun pronoun =>
    (duration.committee.queryAt edition).any fun outgoing =>
      (duration.electedBody.queryAt edition).any fun successor =>
        pronoun.value == successor.value && pronoun.value == outgoing.value &&
        pronoun.referencesExactly outgoing && !pronoun.referencesExactly successor &&
        (let redirected := pronoun.withReference successor
         redirected.tree.components.map (·.text) == pronoun.tree.components.map (·.text) &&
         redirected.value == pronoun.value && !redirected.referencesExactly outgoing)


private def election : ObjectId := ⟨"successor election"⟩
private def outgoing : ObjectId := ⟨"outgoing standing committee"⟩
private def incomingCongress : ObjectId := ⟨"next congress"⟩
private def incomingCommittee : ObjectId := ⟨"new standing committee"⟩

#guard [FactStatus.established, .negated, .undetermined].all fun evidence =>
  let observed := fun (event old congress : ObjectId) (actor : CnLaw.Objects.ObjectRef)
      (committee : ObjectId) (target : CnLaw.Objects.ObjectRef) =>
    if event == election && old == outgoing && congress == incomingCongress &&
       committee == incomingCommittee &&
       actor == CnLaw.Semantics.Constitution.GeneralPrinciple.powerOrgans.npc &&
       target == CnLaw.Semantics.Constitution.CongressStatus.standing.committee
    then evidence else .undetermined
  let run := duration.continuesAt
  run election outgoing incomingCongress incomingCommittee observed == evidence.not &&
  run outgoing election incomingCongress incomingCommittee observed == .undetermined &&
  run election outgoing incomingCommittee incomingCongress observed == .undetermined &&
  run election outgoing incomingCongress outgoing observed == .undetermined

open CnLaw.Semantics.Constitution
-- The operation and its two actual endpoints share one dated reading.
open CnLaw.Semantics.Constitution.CongressTerm

private def durationCase (e : CnLaw.Semantics.Constitution.Edition) (body : ObjectRef)
    (years : Nat) : QualifiedMeasureComparisonCase where
  firstOwner := body
  sources := article60.nativeSourcesAt e
  qualifierRole := none
  qualification :=
    { candidate := ⟨"cn-npcsc"⟩
      member := fun _ _ => .undetermined
      modifier := fun _ _ _ => .undetermined
      predicate := fun _ _ _ => .undetermined }
  magnitude := years
  unit := .calendarYear

#guard
  let dates := [CnLaw.Semantics.Constitution.Edition.enacted1982,.amended1988,.amended1993,
    .amended1999,.amended2004,.amended2018]
  dates.all fun e => (duration.comparison.queryAt e).any (fun query =>
    (durationCase e (.object ⟨"cn-npcsc"⟩) 5).evaluate query == some true &&
    (durationCase e (.object ⟨"cn-npcsc"⟩) 6).evaluate query == some false &&
    (durationCase e (.object ⟨"another.organ"⟩) 5).evaluate query == none)

#guard Id.run do
  let some query := duration.comparison.queryAt .amended2018 | return false
  let facts := durationCase .amended2018 (.object ⟨"cn-npcsc"⟩) 5
  let first :: second :: _ := facts.sources | return false
  let wrong := { first with reading := second.reading }
  let malformed : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := first.tree.fold fun label children =>
    let node : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := RoseTree.node label children
    if label.cat.payloads.any (fun payload => match payload.meaning with
      | some (.quantityMagnitude _) => true
      | _ => false) then node.withDependency .nmod else node
  let bad := { first with originCertificate := none, tree := malformed }
  return ({ facts with sources := facts.sources ++ facts.sources }).evaluate query == none &&
    ({ facts with sources := [wrong] ++ facts.sources.tail }).evaluate query == none &&
    ({ facts with sources := [bad] ++ facts.sources.tail }).evaluate query == none &&
    ({ facts with sources := article60.nativeSourcesAt .enacted1982 }).evaluate query == none &&
    ({ facts with unit := .calendarMonth }).evaluate query == none

#guard consecutiveTenure.force == .prohibition
#guard Id.run do
  let some binding := consecutiveTenure.retainedBinding .amended2018 | return false
  let rel := binding.asRelation article66.sourceWindow TemporalValidity.dateClock ObjectId
  let active := rel.history.attributesAt (fun _ _ => true) binding.view.key
  let [row] := active 20180311 | return false
  let frame := row.value.limitFrame
  let some boundary := consecutiveTenure.syntax.numericBoundaryFor? frame .obj | return false
  return (active 20180310).isEmpty && frame == consecutiveTenure.limitFrame &&
    frame.membersAt? .nsubj == some [⟨"cn.constitution.art65.chair"⟩,⟨"cn.constitution.art65.viceChair"⟩] &&
    boundary.operation.value == .gt && boundary.modality.value == .prohibition &&
    boundary.measure.magnitude.value == 2 && boundary.measure.unit.value == .count &&
    !boundary.operation.value.test 2 2 && boundary.operation.value.test 3 2

private def countingBasis (office : ObjectId) : CnLaw.Semantics.ComparisonConditions.Basis :=
  ⟨office.key,"consecutive-terms"⟩

private def boundFacts (office : ObjectId) (n : Nat) : NumericMemberBoundCase where
  participant := .object office
  caseKey := "test.term"
  sample := ⟨n,.count,countingBasis office,"test.term"⟩
  observeParticipant member := if member.attachments.isEmpty then .established else .undetermined
  observeBasis _ contexts :=
    match contexts with
    | [frame] =>
      if frame.predicate == some consecutiveTenure.holding &&
          (frame.singleBindingAt? .advmod).any (·.value == some consecutiveTenure.consecutive) then
        some (countingBasis office)
      else none
    | _ => none

private def exceeds (facts : NumericMemberBoundCase) : Option FactStatus :=
  (((consecutiveTenure.limitFrame.query.evaluate facts).toOption).join).map (·.status)

#guard
  let premier : ObjectId := ⟨"cn.constitution.art65.chair"⟩
  let vice : ObjectId := ⟨"cn.constitution.art65.viceChair"⟩
  exceeds (boundFacts premier 2) == some .negated &&
    exceeds (boundFacts premier 3) == some .established &&
    exceeds (boundFacts vice 3) == some .established &&
    exceeds (boundFacts ⟨"cn.constitution.art65.ordinaryMember"⟩ 3) == none &&
    exceeds (boundFacts ⟨"other.office"⟩ 3) == none

#guard
  let facts := boundFacts ⟨"cn.constitution.art65.chair"⟩ 3
  exceeds ({ facts with sample := { facts.sample with unit := .calendarYear } }) == some .undetermined &&
    exceeds ({ facts with sample := { facts.sample with basis := ⟨"other","nonconsecutive"⟩ } }) == some .undetermined &&
    exceeds ({ facts with sample := { facts.sample with caseKey := "other.case" } }) == some .undetermined &&
    exceeds ({ facts with observeBasis := fun _ _ => none }) == some .undetermined

#guard
  let q := consecutiveTenure.limitFrame.query
  let changed : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := q.tree.fold fun label children =>
    let node : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``consecutiveTenure.consecutive then node.withDependency .nmod else node
  q.tree.components.map (·.text) == changed.components.map (·.text) &&
    (match ({ q with originCertificate := none, tree := changed }).evaluate (boundFacts ⟨"cn.constitution.art65.chair"⟩ 3) with
     | .error _ | .ok none => true
     | .ok (some report) => report.status == .undetermined)
CNLAW-END-TESTS -/
