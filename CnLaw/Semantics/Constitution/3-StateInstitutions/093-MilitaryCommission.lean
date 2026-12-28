import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«060-CongressTerm»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»

/-!
# 中央军事委员会的领导职权、组成、主席负责制与任期

名单的三行接续第二款。职务不等于具体任职人。领导全国武装力量与第二十九条的归属关系分别核对。
-/
namespace CnLaw.Semantics.Constitution.MilitaryCommission

open CnLaw CnLaw.Objects CnLaw.Syntax CnLaw.Organization
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature powerOrgans)
open CnLaw.Semantics.Constitution.StateInstitution
open CnLaw.Semantics.Constitution.CongressTerm (termLength)
open CnLaw.Semantics.Constitution.RuleOfLaw

formalized_article article93
  retained_from .enacted1982
  source 93
  where
  | S leadership source "1"  -- AI 层级原文：句子｜中华人民共和国中央军事委员会领导全国武装力量。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜中华人民共和国中央军事委员会
      | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as country =>
          { explanation := "限定本条规定的国家机关。" }
      | PROPN "中央军事委员会" export_term commissionTerm =>
          model commission := powers.militaryChairInstitution =>
            { explanation := "沿用第六十二条选举军委主席所指的机关，区别于主席本人。" }
    | VERB as mandate model mandateKind : NKind := .power  -- AI 层级原文：动词短语｜领导全国武装力量
      | VERB "领导" =>
          model lead : ObjectId := ⟨"action.lead.armed-forces"⟩ =>
            { explanation := "机关的领导职能，不据此确认具体命令合法或已经实施。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜全国武装力量
        | NOUN "全国" .nmod => model nationwide := leadership.country => { explanation := "限定武装力量的国家范围。" }
        | NOUN "武装力量" =>
            use_term complianceDuty.armedForcesTerm as forces =>
              { explanation := "武装力量整体，与某次行动的执行人分开。" }
    | PUNCT "。"
  | S composition source "2"  -- AI 层级原文：句子｜中央军事委员会由下列人员组成：主席，副主席若干人，委员若干人。
    | PROPN "中央军事委员会" .nsubj =>
        use_term leadership.commissionTerm as commission =>
          { explanation := "本款列本机关的组成职务。" }
    | VERB as seatsFrame  -- AI 层级原文：动词短语｜由下列人员组成：主席，副主席若干人，委员若干人
      | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜由下列人员
        | ADP "由", { explanation := "引出组成成员。" }
        | NOUN  -- AI 层级原文：名词短语｜下列人员
          | DET "下列", { explanation := "统领冒号以下全部三项。" }
          | NOUN "人员", { explanation := "按职务列出，不确定具体任职人。" }
      | VERB "组成" =>
          model compose : ObjectId := ⟨"relation.office-composition"⟩ =>
            { explanation := "把列出的职务与本机关相联系。" }
      | PUNCT "："
      | NOUN .obj  -- AI 层级原文：名词短语｜主席，副主席若干人，委员若干人
        | NOUN "主席" =>
            model chairSeat : ObjectId := powers.militaryChairBinding =>
              { explanation := "主席单列，未附若干人。" }
        | PUNCT "，"
        | NOUN .conj  -- AI 层级原文：名词短语｜副主席若干人
          | NOUN "副主席" =>
              model viceSeat : ObjectId := ⟨"cn.office.militaryViceChair"⟩ =>
                { explanation := "军委副主席，区别于国家副主席。" }
          | NUM "若干" .nummod => model viceCount : ObjectId := ⟨"scope.office.unspecifiedNumber"⟩ => { explanation := "未指定确数。" }
          | NOUN "人" .clf, { explanation := "人数只限定副主席。" }
        | PUNCT "，"
        | NOUN .conj  -- AI 层级原文：名词短语｜委员若干人
          | NOUN "委员" =>
              model memberSeat : ObjectId := ⟨"cn.office.militaryCommissioner"⟩ =>
                { explanation := "只指委员，不是第六十二条除主席外的全部组成人员。" }
          | NUM "若干" .nummod => model memberCount := composition.viceCount => { explanation := "委员人数另定，不必等于副主席人数。" }
          | NOUN "人" .clf, { explanation := "人数只限定委员。" }
    | PUNCT "。"
  | S responsibility source "3"  -- AI 层级原文：句子｜中央军事委员会实行主席负责制。
    | PROPN "中央军事委员会" .nsubj =>
        use_term leadership.commissionTerm as commission =>
          { explanation := "主席负责制适用于军委。" }
    | VERB as responsibilityFrame  -- AI 层级原文：动词短语｜实行主席负责制
      | VERB "实行" =>
          model practice : ObjectId := ⟨"action.apply.responsibility-system"⟩ =>
            { explanation := "实行本款指明的负责制度。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜主席负责制
        | NOUN "主席" .nmod => model head := composition.chairSeat => { explanation := "沿用第二款的军委主席职务。" }
        | NOUN "负责制" =>
            model system : ObjectId := ⟨"institution.chair-responsibility"⟩ =>
              { explanation := "本款未列明主席向谁负责。" }
    | PUNCT "。"
  | S duration source "4" ({ conclusion := "两个实际任期的比较。", scopeNote := "每届任期逐届比较。", value := some comparison })  -- AI 层级原文：句子｜中央军事委员会每届任期同全国人民代表大会每届任期相同。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜中央军事委员会每届任期
      | PROPN "中央军事委员会" .nmod => use_term leadership.commissionTerm as commission =>
          { explanation := "实际任期所属机关。" }
      | DET "每届" .det =>
          model everyCommissionTerm := termLength.eachTerm =>
            { explanation := "逐届适用。" }
      | NOUN "任期" => use_term termLength.tenureTerm as commissionTerm => { explanation := "同第六十条的任期概念。" }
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
          model equality := (NumericComparison.eq : NumericComparison true true) =>
            { explanation := "比较两个实际机关任期，不规定同日起止。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.MilitaryCommission

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Query.SourceQueries.BranchEvents
import CnLaw.Kernel.Syntax.Query.Quantifiers
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«093-MilitaryCommission»
import CnLawNational.N.Constitution.S001.Part002

open CnLaw CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.MilitaryCommission
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans stateNature)
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.StateInstitution
open CnLawNational.N.Constitution.S001

private def rows93 := article93.reviewProjection.get.sentences
private def reference93 := [i_197, i_198, i_199, i_200, i_201, i_202, i_203].flatMap (·.rules)

-- The independent 2018 extraction has seven printed spans, including
-- the heading and three lines of the second statutory paragraph.
#guard reference93.map (·.kind) ==
  [.power, .definition, .definition, .definition, .definition, .other, .other]
#guard
  let quotes := reference93.map (·.quote)
  let editions := (rows93.map (·.source.provision.edition)).eraseDups
  editions.length == 6 && editions.all fun edition =>
    let rows := rows93.filter (·.source.provision.edition == edition)
    rows.map (·.source.provision.paragraph) == ["1", "2", "3", "4"] &&
      rows.map (fun row => String.join row.tree.tokens) ==
        quotes.take 1 ++ [String.join ((quotes.drop 1).take 4)] ++ quotes.drop 5

private def cmc93 : ObjectId := ⟨"cn-cmc"⟩
private def chair93 : ObjectId := ⟨"cn.office.militaryChair"⟩
private def vice93 : ObjectId := ⟨"cn.office.militaryViceChair"⟩
private def member93 : ObjectId := ⟨"cn.office.militaryCommissioner"⟩
#guard leadership.mandateKind == .power
#guard
  let frame := leadership.mandate
  frame.predicate == some leadership.lead && frame.membersAt? .nsubj == some [cmc93] &&
    frame.membersAt? .obj == some [complianceDuty.armedForces] &&
    (frame.argumentAt? .obj).any (fun arg =>
      arg.nominalStructure.any (fun member =>
        (member.ownerAlong? [.nmod]).any (·.value == some stateNature.subject)))
#guard
  let reading := leadership.model.reading
  let event : ObjectId := ⟨"test.order"⟩
  let observe (actor target : ObjectId) (answer : Bool) :
      CnLaw.Objects.RelationClaims.DatedClaim Nat CnLaw.LawSource.SourceText :=
    let roles : List (ObjectId × ObjectId) :=
      [(⟨"role.actor"⟩, actor), (⟨"role.event"⟩, event),
       (⟨"role.target"⟩, target), (⟨"role.country"⟩, stateNature.subject)]
    ⟨fun role => roles.lookup role,
      ⟨event, [], [⟨event, leadership.lead, answer, ⟨fun t => t == 20201201⟩, .recorded reading.source⟩]⟩⟩
  let query := fun day records occurrence =>
    leadership.mandate.query.evaluate ({
      evidence := ⟨day, [⟨leadership.lead, [reading], []⟩], records, fun _ _ => true⟩
      sourceRoles := [⟨⟨"role.actor"⟩,[.subject],.identity⟩,⟨⟨"role.target"⟩,[.argument .obj],.identity⟩,
        ⟨⟨"role.country"⟩,[.argument .obj [.nmod]],.identity⟩]
      observedRoles := [(⟨"role.event"⟩,occurrence)] } : PredicateEventCase Nat)
  let positive := observe cmc93 complianceDuty.armedForces true
  query 20201201 [] event == none &&
    query 20201201 [positive] event == some true &&
    query 20201201 [observe cmc93 complianceDuty.armedForces false] event == some false &&
    query 20201201 [positive] ⟨"test.other"⟩ == none &&
    query 20201202 [positive] event == none &&
    query 20201201 [observe complianceDuty.armedForces cmc93 true] event == none

#guard
  let frame := composition.seatsFrame
  frame.membersAt? .nsubj == some [cmc93] &&
    frame.membersAt? .obj == some [chair93,vice93,member93] &&
    (frame.argumentAt? .obj).any (fun arg =>
      match arg.nominalStructure with
      | [chair,vice,ordinary] =>
          chair.attachments.isEmpty &&
          (vice.ownerAlong? [.nummod]).any (·.value == some composition.viceCount) &&
          (ordinary.ownerAlong? [.nummod]).any (·.value == some composition.memberCount) &&
          (vice.ownerAlong? [.nummod]).map (·.source) != (ordinary.ownerAlong? [.nummod]).map (·.source)
      | _ => false) &&
    !(frame.membersAt? .obj).any (·.contains powers.militaryMemberBinding) &&
    !(frame.membersAt? .nsubj).any (·.contains ⟨"cn-state-council"⟩)

#guard
  let frame := responsibility.responsibilityFrame
  let applicable := fun body office =>
    frame.membersAt? .nsubj == some [body] &&
      (frame.argumentAt? .obj).any (fun arg =>
        arg.nominalStructure.any (fun member =>
          (member.ownerAlong? [.nmod]).any (·.value == some office)))
  applicable cmc93 chair93 && !applicable cmc93 vice93 &&
    !applicable ⟨"cn-state-council"⟩ chair93
-- The operation and its two actual endpoints share one dated reading.
#guard Id.run do
  let some binding := duration.retainedBinding .amended2004 | return false
  let rel := binding.asRelation article93.sourceWindow TemporalValidity.dateClock ObjectId
  let active := rel.history.attributesAt (fun _ _ => true) binding.view.key
  let [row] := active 20040314 | return false
  let some comparison := row.value.measureComparison? | return false
  return (active 20040313).isEmpty && (active 20180311).isEmpty &&
    comparison.first.owner.reference? == some (.object ⟨"cn-cmc"⟩) &&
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
    { candidate := ⟨"cn-cmc"⟩
      member := fun _ _ => .undetermined
      modifier := fun _ _ _ => .undetermined
      predicate := fun _ _ _ => .undetermined }
  magnitude := years
  unit := .calendarYear

#guard
  let dates := [CnLaw.Semantics.Constitution.Edition.enacted1982,.amended1988,.amended1993,
    .amended1999,.amended2004,.amended2018]
  dates.all fun e => (duration.comparison.queryAt e).any (fun query =>
    (durationCase e (.object ⟨"cn-cmc"⟩) 5).evaluate query == some true &&
    (durationCase e (.object ⟨"cn-cmc"⟩) 6).evaluate query == some false &&
    (durationCase e (.object ⟨"another.organ"⟩) 5).evaluate query == none)

#guard Id.run do
  let some query := duration.comparison.queryAt .amended2018 | return false
  let facts := durationCase .amended2018 (.object ⟨"cn-cmc"⟩) 5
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

CNLAW-END-TESTS -/
