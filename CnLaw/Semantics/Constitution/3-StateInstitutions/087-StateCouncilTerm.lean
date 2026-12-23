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
  | S duration source 87 "1"  -- AI 层级原文：句子｜国务院每届任期同全国人民代表大会每届任期相同。
    | NOUN  -- AI 层级原文：名词短语｜国务院每届任期
      | PROPN "国务院" => use_term identity.cabinetTerm as cabinet => { explanation := "指第八十五条规定的国务院。" }
      | NOUN  -- AI 层级原文：名词短语｜每届任期
        | DET "每届" =>
            model everyCabinetTerm := termLength.eachTerm =>
              { explanation := "逐届适用。" }
        | NOUN "任期" => use_term termLength.tenureTerm as cabinetTerm => { explanation := "同第六十条的任期概念。" }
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
            ((duration.cabinet, duration.everyCabinetTerm, duration.cabinetTerm),
              (duration.legislature, duration.everyLegislativeTerm, duration.legislativeTerm)) =>
          model sameDuration := duration.equality => node }
    | PUNCT "。"
  | S limit source 87 "2"  -- AI 层级原文：句子｜总理、副总理、国务委员连续任职不得超过两届。
    | NOUN collect offices  -- AI 层级原文：名词短语｜总理、副总理、国务委员
      | NOUN "总理" =>
          model premier := councilResponsibility.head =>
            { explanation := "与国务院组成中的对应职务一致。" }
      | PUNCT "、", { explanation := "连接同一谓语支配的职务。", value := .term offices }
      | NOUN "副总理" .conj =>
          model vice : (ClauseKey `office) := composition.viceSeat.1 =>
            { explanation := "与国务院组成中的对应职务一致。" }
      | PUNCT "、", { explanation := "连接同一谓语支配的职务。", value := .term offices }
      | NOUN "国务委员" .conj =>
          model councillor : (ClauseKey `office) := composition.councillorSeat.1 =>
            { explanation := "与国务院组成中的对应职务一致。" }
    | VERB  -- AI 层级原文：动词短语｜连续任职不得超过两届
      | VERB .adjunction  -- AI 层级原文：动词短语·修饰｜连续任职
        | ADV "连续" .advmod =>
            model consecutive : ObjectId := ⟨"cn.constitution.art87.consecutive"⟩ =>
              { explanation := "限制的是连续任职。" }
        | VERB "任职" =>
            model holding : ObjectId := ⟨"cn.constitution.art87.holding"⟩ =>
              { explanation := "计数对象为连续任职的届数。" }
      | VERB  -- AI 层级原文：动词短语｜不得超过两届
        | AUX "不得" => model force : NKind := .prohibition => { explanation := "禁止超出两届。" }
        | VERB "超过" =>
            model exceed : NumericComparison true false := .gt =>
              { explanation := "恰好两届在本上限以内。" }
        | NOUN  -- AI 层级原文：名词短语｜两届
          | NUM "两" => model maximum : Nat := 2 => { explanation := "连续届数的上限。" }
          | NOUN "届", { explanation := "届数是任职期间的计数。", value := .term limit.holding }
      , { formalization := fun node =>
          model rule :=
            (limit.offices, limit.consecutive, limit.holding, limit.maximum, limit.force, limit.exceed) =>
          model exceedsLimit :=
            (fun (office : (ClauseKey `office)) (consecutiveTerms : Nat) =>
              match limit.rule with
              | (offices, _, _, maximum, _, op) =>
                if offices.contains office then some (op.test consecutiveTerms maximum) else none) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StateCouncilTerm

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«087-StateCouncilTerm»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.StateCouncilTerm
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)

private def rows := article87.reviewProjection.sentences
private def reference := CnLawNational.N.Constitution.S001.i_186.rules ++ CnLawNational.N.Constitution.S001.i_187.rules
#guard rows.length == 12 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) ==
  reference.map (·.quote)
#guard reference.map (·.kind) == [.other, .prohibition]
private def states : List FactStatus := [.established, .negated, .undetermined]

open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.StateCouncilOrganization (composition)
-- The operation and its two endpoints must share a dated reading.
#guard Id.run do
  let some binding := duration.retainedBinding .amended2004 | return false
  let rel := binding.asRelation article87.sourceWindow TemporalValidity.dateClock ObjectId
  let active := rel.history.attributesAt (fun _ _ => true) binding.view.key
  let [row] := active 20040314 | return false
  return (active 20040313).isEmpty && (active 20180311).isEmpty &&
    row.value.rule == duration.rule &&
    row.value.sameDuration 5 5 && !row.value.sameDuration 5 6 && !row.value.sameDuration 6 5

#guard duration.rule ==
  ((⟨"cn-state-council"⟩, .universal, ⟨"cn.constitution.art60.tenure"⟩),
    (powerOrgans.npc, .universal, ⟨"cn.constitution.art60.tenure"⟩))
#guard duration.sameDuration 5 5 && duration.sameDuration 6 6 && !duration.sameDuration 5 6
#guard limit.offices == [⟨⟨"cn.office.premier"⟩⟩, ⟨⟨"cn.office.vicePremier"⟩⟩, ⟨⟨"cn.office.stateCouncillor"⟩⟩]
#guard limit.force == .prohibition
#guard Id.run do
  let some b := limit.retainedBinding .amended2018 | return false
  let rel := b.asRelation article87.sourceWindow TemporalValidity.dateClock ObjectId
  let active := rel.history.attributesAt (fun _ _ => true) b.view.key
  let [row] := active 20180311 | return false
  let (offices, consecutive, holding, bound, kind, op) := row.value.rule
  return (active 20180310).isEmpty && offices == limit.offices && consecutive == limit.consecutive &&
    holding == limit.holding && bound == 2 && kind == NKind.prohibition && !op.test 2 bound && op.test 3 bound
#guard limit.exceedsLimit ⟨⟨"cn.office.premier"⟩⟩ 2 == some false && limit.exceedsLimit ⟨⟨"cn.office.premier"⟩⟩ 3 == some true
#guard limit.exceedsLimit ⟨⟨"cn.office.vicePremier"⟩⟩ 3 == some true &&
  limit.exceedsLimit ⟨⟨"cn.office.stateCouncillor"⟩⟩ 3 == some true
#guard (composition.seatScope ⟨⟨"cn.office.secretaryGeneral"⟩⟩).isSome &&
  limit.exceedsLimit ⟨⟨"cn.office.secretaryGeneral"⟩⟩ 3 == none
#guard limit.exceedsLimit ⟨⟨"cn.office.minister"⟩⟩ 3 == none

CNLAW-END-TESTS -/
