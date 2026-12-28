import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«060-CongressTerm»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«085-StateCouncilIdentity»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«086-StateCouncilOrganization»

/-!
# 国务院任期及连续任职上限

每届任期同全国人大。连续两届的限制只列总理、副总理、国务委员。
-/

namespace CnLaw.Semantics.Constitution.StateCouncilTerm
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.CongressTerm (termLength)
open CnLaw.Semantics.Constitution.StateCouncilIdentity (identity)
open CnLaw.Semantics.Constitution.StateCouncilOrganization (composition councilResponsibility)

formalized_article article87
  retained_from .enacted1982
  where
  | S duration source 87 "1" ({ conclusion := "两个实际任期的比较。", scopeNote := "每届任期逐届比较。", value := some comparison })  -- AI 层级原文：句子｜国务院每届任期同全国人民代表大会每届任期相同。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜国务院每届任期
      | PROPN "国务院" .nmod => use_term identity.cabinetTerm as cabinet =>
          { explanation := "实际任期所属机关。" }
      | DET "每届" .det =>
          model everyCabinetTerm := termLength.eachTerm =>
            { explanation := "逐届适用。" }
      | NOUN "任期" => use_term termLength.tenureTerm as cabinetTerm => { explanation := "同第六十条的任期概念。" }
    | VERB as comparison  -- AI 层级原文：动词短语｜同全国人民代表大会每届任期相同
      | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜同全国人民代表大会每届任期
        | ADP "同", { explanation := "引出任期比较对象。" }
        | NOUN .obl  -- AI 层级原文：名词短语｜全国人民代表大会每届任期
          | PROPN "全国人民代表大会" .nmod => use_term powerOrgans.npcTerm as legislature =>
              { explanation := "沿用第二条的全国人民代表大会。" }
          | DET "每届" .det =>
              model everyLegislativeTerm := termLength.eachTerm =>
                { explanation := "逐届适用。" }
          | NOUN "任期" => use_term termLength.tenureTerm as legislativeTerm => { explanation := "同第六十条的任期概念。" }
      | ADJ "相同" =>
          model equality : NumericComparison true true := .eq =>
            { explanation := "比较两个实际机关任期，不规定同日起止。" }
    | PUNCT "。"
  | S limit source 87 "2"  -- AI 层级原文：句子｜总理、副总理、国务委员连续任职不得超过两届。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜总理、副总理、国务委员
      | NOUN "总理" => model premier := councilResponsibility.head =>
          { explanation := "与国务院组成中的对应职务一致。" }
      | PUNCT "、", { explanation := "连接同一谓语支配的职务。" }
      | NOUN "副总理" .conj => model vice := composition.viceSeat =>
          { explanation := "与国务院组成中的对应职务一致。" }
      | PUNCT "、", { explanation := "连接同一谓语支配的职务。" }
      | NOUN "国务委员" .conj => model councillor := composition.councillorSeat =>
          { explanation := "与国务院组成中的对应职务一致。" }
    | VERB as limitFrame  -- AI 层级原文：动词短语｜连续任职不得超过两届
      | VERB .adjunction .advcl  -- AI 层级原文：动词短语·修饰｜连续任职
        | ADV "连续" .advmod =>
            model consecutive : ObjectId := ⟨"cn.constitution.art87.consecutive"⟩ =>
              { explanation := "限制的是连续任职。" }
        | VERB "任职" =>
            model holding : ObjectId := ⟨"cn.constitution.art87.holding"⟩ =>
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

end CnLaw.Semantics.Constitution.StateCouncilTerm

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Query.SourceQueries.PredicateCases
import CnLaw.Kernel.Syntax.Query.Quantifiers
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«087-StateCouncilTerm»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.StateCouncilTerm
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)

private def rows := article87.reviewProjection.get.sentences
private def reference := CnLawNational.N.Constitution.S001.i_186.rules ++ CnLawNational.N.Constitution.S001.i_187.rules
#guard rows.length == 12 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) ==
  reference.map (·.quote)
#guard reference.map (·.kind) == [.other, .prohibition]
private def states : List FactStatus := [.established, .negated, .undetermined]

open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.StateCouncilOrganization (composition)
-- The operation and its two actual endpoints share one dated reading.
#guard Id.run do
  let some binding := duration.retainedBinding .amended2004 | return false
  let rel := binding.asRelation article87.sourceWindow TemporalValidity.dateClock ObjectId
  let active := rel.history.attributesAt (fun _ _ => true) binding.view.key
  let [row] := active 20040314 | return false
  let some comparison := row.value.measureComparison? | return false
  return (active 20040313).isEmpty && (active 20180311).isEmpty &&
    comparison.first.owner.reference? == some (.object ⟨"cn-state-council"⟩) &&
    comparison.second.owner.reference? == some (.object ⟨"cn-npc"⟩) &&
    comparison.first.quantifier.value == .universal && comparison.second.quantifier.value == .universal &&
    comparison.first.quantity.value == some ⟨"cn.constitution.art60.tenure"⟩ &&
    comparison.second.quantity.value == some ⟨"cn.constitution.art60.tenure"⟩ &&
    comparison.operation.value.test 5 5 && comparison.operation.value.test 6 6 &&
    !comparison.operation.value.test 5 6 && !comparison.operation.value.test 6 5

open CnLaw.Semantics.Constitution.CongressTerm

private def durationCase (e : CnLaw.Semantics.Constitution.Edition) (body : ObjectRef)
    (years : Nat) : QualifiedMeasureComparisonCase where
  firstOwner := body
  sources := article60.nativeSourcesAt e
  qualifierRole := none
  qualification :=
    { candidate := ⟨"cn-state-council"⟩
      member := fun _ _ => .undetermined
      modifier := fun _ _ _ => .undetermined
      predicate := fun _ _ _ => .undetermined }
  magnitude := years
  unit := .calendarYear

#guard
  let dates := [CnLaw.Semantics.Constitution.Edition.enacted1982,.amended1988,.amended1993,
    .amended1999,.amended2004,.amended2018]
  dates.all fun e => (duration.comparison.queryAt e).any (fun query =>
    (durationCase e (.object ⟨"cn-state-council"⟩) 5).evaluate query == some true &&
    (durationCase e (.object ⟨"cn-state-council"⟩) 6).evaluate query == some false &&
    (durationCase e (.object ⟨"another.organ"⟩) 5).evaluate query == none)

#guard Id.run do
  let some query := duration.comparison.queryAt .amended2018 | return false
  let facts := durationCase .amended2018 (.object ⟨"cn-state-council"⟩) 5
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

#guard limit.force == .prohibition
#guard Id.run do
  let some binding := limit.retainedBinding .amended2018 | return false
  let rel := binding.asRelation article87.sourceWindow TemporalValidity.dateClock ObjectId
  let active := rel.history.attributesAt (fun _ _ => true) binding.view.key
  let [row] := active 20180311 | return false
  let frame := row.value.limitFrame
  let some boundary := limit.syntax.numericBoundaryFor? frame .obj | return false
  return (active 20180310).isEmpty && frame == limit.limitFrame &&
    frame.membersAt? .nsubj == some [⟨"cn.office.premier"⟩,⟨"cn.office.vicePremier"⟩,⟨"cn.office.stateCouncillor"⟩] &&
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
      if frame.predicate == some limit.holding &&
          (frame.singleBindingAt? .advmod).any (·.value == some limit.consecutive) then
        some (countingBasis office)
      else none
    | _ => none

private def exceeds (facts : NumericMemberBoundCase) : Option FactStatus :=
  (((limit.limitFrame.query.evaluate facts).toOption).join).map (·.status)

#guard
  let premier : ObjectId := ⟨"cn.office.premier"⟩
  let vice : ObjectId := ⟨"cn.office.vicePremier"⟩
  let councillor : ObjectId := ⟨"cn.office.stateCouncillor"⟩
  exceeds (boundFacts premier 2) == some .negated &&
    exceeds (boundFacts premier 3) == some .established &&
    exceeds (boundFacts vice 3) == some .established &&
    exceeds (boundFacts councillor 3) == some .established &&
    (composition.syntax.nominalMembersAtSyntaxRef? `compositionMembers).any (fun members =>
      members.any (fun member =>
        member.headBinding.any (fun binding => binding.value == some ⟨"cn.office.secretaryGeneral"⟩))) &&
    exceeds (boundFacts ⟨"cn.office.secretaryGeneral"⟩ 3) == none &&
    exceeds (boundFacts ⟨"cn.office.minister"⟩ 3) == none

#guard
  let facts := boundFacts ⟨"cn.office.premier"⟩ 3
  exceeds ({ facts with sample := { facts.sample with unit := .calendarYear } }) == some .undetermined &&
    exceeds ({ facts with sample := { facts.sample with basis := ⟨"other","nonconsecutive"⟩ } }) == some .undetermined &&
    exceeds ({ facts with sample := { facts.sample with caseKey := "other.case" } }) == some .undetermined &&
    exceeds ({ facts with observeBasis := fun _ _ => none }) == some .undetermined

#guard
  let q := limit.limitFrame.query
  let changed : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := q.tree.fold fun label children =>
    let node : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``limit.consecutive then node.withDependency .nmod else node
  q.tree.components.map (·.text) == changed.components.map (·.text) &&
    (match ({ q with originCertificate := none, tree := changed }).evaluate (boundFacts ⟨"cn.office.premier"⟩ 3) with
     | .error _ | .ok none => true
     | .ok (some report) => report.status == .undetermined)
CNLAW-END-TESTS -/
