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
    | NOUN  -- AI 层级原文：名词短语｜中华人民共和国中央军事委员会
      | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as country =>
          { explanation := "限定本条规定的国家机关。" }
      | PROPN "中央军事委员会" export_term commissionTerm =>
          model commission := powers.militaryChairInstitution =>
            { explanation := "沿用第六十二条选举军委主席所指的机关，区别于主席本人。" }
    | VERB  -- AI 层级原文：动词短语｜领导全国武装力量
      | VERB "领导" =>
          model lead : ObjectId := ⟨"action.lead.armed-forces"⟩ =>
            { explanation := "机关的领导职能，不据此确认具体命令合法或已经实施。" }
      | NOUN  -- AI 层级原文：名词短语｜全国武装力量
        | NOUN "全国" .nmod => model nationwide := leadership.country => { explanation := "限定武装力量的国家范围。" }
        | NOUN "武装力量" =>
            use_term complianceDuty.armedForcesTerm as forces =>
              { explanation := "武装力量整体，与某次行动的执行人分开。" }
      , { formalization := fun node =>
            model mandate : (NKind × ObjectId × ObjectId × ObjectId × ObjectId) :=
              (.power, leadership.commission, leadership.lead, leadership.nationwide, leadership.forces) =>
            model occurrenceAt :=
              (fun (facts : CnLaw.Syntax.RelationClaims.EvidenceAt CnLaw.TemporalValidity.Day) event =>
                match leadership.mandate with
                | (_, commission, lead, nationwide, forces) =>
                  facts.answer lead [(⟨"role.actor"⟩, commission),
                    (⟨"role.event"⟩, event), (⟨"role.target"⟩, forces),
                    (⟨"role.country"⟩, nationwide)]) => node }
    | PUNCT "。"
  | S composition source "2"  -- AI 层级原文：句子｜中央军事委员会由下列人员组成：主席，副主席若干人，委员若干人。
    | PROPN "中央军事委员会" =>
        use_term leadership.commissionTerm as commission =>
          { explanation := "本款列本机关的组成职务。" }
    | VERB  -- AI 层级原文：动词短语｜由下列人员组成：主席，副主席若干人，委员若干人
      | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜由下列人员
        | ADP "由", { explanation := "引出组成成员。", value := .term composition.slots }
        | NOUN  -- AI 层级原文：名词短语｜下列人员
          | DET "下列", { explanation := "统领冒号以下全部三项。", value := .term composition.slots }
          | NOUN "人员", { explanation := "按职务列出，不确定具体任职人。", value := .term composition.slots }
      | VERB "组成" =>
          model compose : ObjectId := ⟨"relation.office-composition"⟩ =>
            { explanation := "把列出的职务与本机关相联系。" }
      | PUNCT "："
      | NOUN collect slots  -- AI 层级原文：名词短语｜主席，副主席若干人，委员若干人
        | NOUN "主席" =>
            model chairSeat : (ClauseKey `office × ObjectId) :=
              (powers.militaryChairBinding, ⟨"scope.office.listed"⟩) =>
              { explanation := "主席单列，未附若干人。" }
        | PUNCT "，"
        | NOUN .conj  -- AI 层级原文：名词短语｜副主席若干人
          | NOUN "副主席" =>
              model viceSeat : (ClauseKey `office × ObjectId) :=
                (⟨⟨"cn.office.militaryViceChair"⟩⟩, ⟨"scope.office.unspecifiedNumber"⟩) =>
                { explanation := "军委副主席，区别于国家副主席。" }
          | NUM "若干", { explanation := "未指定确数。", value := .term composition.viceSeat.2 }
          | NOUN "人", { explanation := "人数只限定副主席。", value := .term composition.viceSeat.2 }
        | PUNCT "，"
        | NOUN .conj  -- AI 层级原文：名词短语｜委员若干人
          | NOUN "委员" =>
              model memberSeat : (ClauseKey `office × ObjectId) :=
                (⟨⟨"cn.office.militaryCommissioner"⟩⟩, composition.viceSeat.2) =>
                { explanation := "只指委员，不是第六十二条除主席外的全部组成人员。" }
          | NUM "若干", { explanation := "委员人数另定，不必等于副主席人数。", value := .term composition.memberSeat.2 }
          | NOUN "人", { explanation := "人数只限定委员。", value := .term composition.memberSeat.2 }
      , { formalization := fun node =>
            model rule :=
              (composition.commission, composition.compose, composition.slots) =>
            model seatScope :=
              (fun body office => if body == composition.commission then
                composition.slots.lookup office else none) => node }
    | PUNCT "。"
  | S responsibility source "3"  -- AI 层级原文：句子｜中央军事委员会实行主席负责制。
    | PROPN "中央军事委员会" =>
        use_term leadership.commissionTerm as commission =>
          { explanation := "主席负责制适用于军委。" }
    | VERB  -- AI 层级原文：动词短语｜实行主席负责制
      | VERB "实行" =>
          model practice : ObjectId := ⟨"action.apply.responsibility-system"⟩ =>
            { explanation := "实行本款指明的负责制度。" }
      | NOUN  -- AI 层级原文：名词短语｜主席负责制
        | NOUN "主席" => model head := composition.chairSeat.1 => { explanation := "沿用第二款的军委主席职务。" }
        | NOUN "负责制" =>
            model system : ObjectId := ⟨"institution.chair-responsibility"⟩ =>
              { explanation := "本款未列明主席向谁负责。" }
      , { formalization := fun node =>
            model rule : (ObjectId × ObjectId × ClauseKey `office × ObjectId) :=
              (responsibility.commission, responsibility.practice, responsibility.head, responsibility.system) =>
            model responsibleHere := (fun body office =>
              body == responsibility.commission && office == responsibility.head) => node }
    | PUNCT "。"
  | S duration source "4"  -- AI 层级原文：句子｜中央军事委员会每届任期同全国人民代表大会每届任期相同。
    | NOUN  -- AI 层级原文：名词短语｜中央军事委员会每届任期
      | PROPN "中央军事委员会" =>
          use_term leadership.commissionTerm as commission =>
            { explanation := "指第一款规定的中央军事委员会。" }
      | NOUN  -- AI 层级原文：名词短语｜每届任期
        | DET "每届" =>
            model everyCommissionTerm := termLength.eachTerm =>
              { explanation := "逐届适用。" }
        | NOUN "任期" => use_term termLength.tenureTerm as commissionTerm => { explanation := "同第六十条的任期概念。" }
    | VERB  -- AI 层级原文：动词短语｜同全国人民代表大会每届任期相同
      | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜同全国人民代表大会每届任期
        | ADP "同", { explanation := "引出任期比较的对象。", value := .term duration.legislature }
        | NOUN  -- AI 层级原文：名词短语｜全国人民代表大会每届任期
          | PROPN "全国人民代表大会" => use_term powerOrgans.npcTerm as legislature =>
              { explanation := "沿用第二条的全国人民代表大会。" }
          | NOUN  -- AI 层级原文：名词短语｜每届任期
            | DET "每届" =>
                model everyLegislativeTerm := termLength.eachTerm =>
                  { explanation := "逐届适用。" }
            | NOUN "任期" =>
                use_term termLength.tenureTerm as legislativeTerm =>
                  { explanation := "同第六十条的任期概念。" }
      | ADJ "相同" =>
          model equality : (Nat → Nat → Bool) := NumericComparison.eq.test =>
            { explanation := "两机关每届任期相同。" }
      , { formalization := fun node =>
          model rule :
            ((ObjectId × CnLaw.LegalModel.ScopeQuantifier × ObjectId) ×
              (CnLaw.Objects.ObjectRef × CnLaw.LegalModel.ScopeQuantifier × ObjectId)) :=
            ((duration.commission, duration.everyCommissionTerm, duration.commissionTerm),
              (duration.legislature, duration.everyLegislativeTerm, duration.legislativeTerm)) =>
          model sameDuration := duration.equality => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.MilitaryCommission

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«093-MilitaryCommission»
import CnLawNational.N.Constitution.S001.Part002

open CnLaw CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.MilitaryCommission
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans stateNature)
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.StateInstitution
open CnLawNational.N.Constitution.S001

private def rows93 := article93.reviewProjection.sentences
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
private def chair93 : ClauseKey `office := ⟨⟨"cn.office.militaryChair"⟩⟩
private def vice93 : ClauseKey `office := ⟨⟨"cn.office.militaryViceChair"⟩⟩
private def member93 : ClauseKey `office := ⟨⟨"cn.office.militaryCommissioner"⟩⟩
#guard leadership.mandate ==
  (.power, cmc93, ⟨"action.lead.armed-forces"⟩, stateNature.subject, complianceDuty.armedForces)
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
  let query := fun day records =>
    leadership.occurrenceAt ⟨day, [⟨leadership.lead, [reading], []⟩], records, fun _ _ => true⟩
  let positive := observe cmc93 complianceDuty.armedForces true
  query 20201201 [] event == none &&
    query 20201201 [positive] event == some true &&
    query 20201201 [observe cmc93 complianceDuty.armedForces false] event == some false &&
    query 20201201 [positive] ⟨"test.other"⟩ == none &&
    query 20201202 [positive] event == none &&
    query 20201201 [observe complianceDuty.armedForces cmc93 true] event == none

#guard composition.slots.map Prod.fst == [chair93, vice93, member93]
#guard composition.seatScope cmc93 chair93 == some ⟨"scope.office.listed"⟩
#guard [vice93, member93].all fun role =>
  composition.seatScope cmc93 role == some ⟨"scope.office.unspecifiedNumber"⟩
#guard composition.seatScope cmc93 powers.militaryMemberBinding == none
#guard composition.seatScope ⟨"cn-state-council"⟩ chair93 == none
#guard responsibility.responsibleHere cmc93 chair93 &&
  !responsibility.responsibleHere cmc93 vice93 &&
  !responsibility.responsibleHere ⟨"cn-state-council"⟩ chair93
-- The operation and its two endpoints must share a dated reading.
#guard Id.run do
  let some binding := duration.retainedBinding .amended2004 | return false
  let rel := binding.asRelation article93.sourceWindow TemporalValidity.dateClock ObjectId
  let active := rel.history.attributesAt (fun _ _ => true) binding.view.key
  let [row] := active 20040314 | return false
  return (active 20040313).isEmpty && (active 20180311).isEmpty &&
    row.value.rule == duration.rule &&
    row.value.sameDuration 5 5 && !row.value.sameDuration 5 6 && !row.value.sameDuration 6 5

#guard duration.rule ==
  ((cmc93, .universal, ⟨"cn.constitution.art60.tenure"⟩),
   (powerOrgans.npc, .universal, ⟨"cn.constitution.art60.tenure"⟩))
#guard duration.sameDuration 5 5 && !duration.sameDuration 4 5
CNLAW-END-TESTS -/
