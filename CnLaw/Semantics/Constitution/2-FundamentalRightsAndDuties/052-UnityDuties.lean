import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»

/-!
# 公民维护国家统一和全国各民族团结的义务

同一义务主体、同一维护行为，下接两种不同类型的对象。分别核对履行证据，
不从维护其中一项推出另一项成立，也不从义务本身推断国家或民族关系的现状。
-/

namespace CnLaw.Semantics.Constitution.UnityDuties

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.PrivateProperty (protectListedOwnership)
open CnLaw.Semantics.Constitution.EthnicRelations (ethnicEquality ethnicConductBans)

formalized_article article52
  retained_from .enacted1982
  where
  | S maintainUnity source 52 "1"  -- AI 层级原文：句子｜中华人民共和国公民有维护国家统一和全国各民族团结的义务。
    model maintenance
    | NOUN .nsubj condition citizen  -- AI 层级原文：名词短语｜中华人民共和国公民
      | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as country =>
          { explanation := "限定义务主体的国籍。" }
      | NOUN "公民" =>
          use_term protectListedOwnership.citizenTerm =>
            model citizen := protectListedOwnership.citizen =>
              { explanation := "两项维护义务共用公民主体。" }
    | VERB  -- AI 层级原文：动词短语｜有维护国家统一和全国各民族团结的义务
      | VERB "有" => model ascription : NormativeAscription := .ascribes => { explanation := "将义务归于公民。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜维护国家统一和全国各民族团结的义务
        | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜维护国家统一和全国各民族团结的
          | VERB  -- AI 层级原文：动词短语｜维护国家统一和全国各民族团结
            | VERB "维护" =>
                model maintain : ObjectId := ⟨"cn.constitution.art52.maintain"⟩ =>
                  { explanation := "同时支配国家统一和全国各民族团结。" }
            | NOUN .obj  -- AI 层级原文：名词短语｜国家统一和全国各民族团结
              | NOUN export_term nationalUnityTerm as nationalUnity : (PropertyAttribution ObjectId ObjectId)  -- AI 层级原文：名词短语｜国家统一
                | NOUN "国家" .nmod =>
                    model state := stateNature.subject =>
                      { explanation := "统一所指的国家，沿用第一条的国家主体。" }
                | NOUN "统一" =>
                    model unity : ObjectId := ⟨"cn.constitution.art52.unity"⟩ =>
                      { explanation := "指国家统一，不等同于法制统一或统一领导。" }
              | CCONJ "和", { explanation := "两个并列对象各有履行要求。", value := .term maintainUnity.maintain }
              | NOUN .conj  -- AI 层级原文：名词短语｜全国各民族团结
                | NOUN .nmod  -- AI 层级原文：名词短语｜全国各民族
                  | NOUN "全国" .nmod =>
                      model nationwide := maintainUnity.country =>
                        { explanation := "各民族的地域范围为全国。" }
                  | NOUN  -- AI 层级原文：名词短语｜各民族
                    | DET "各" .det =>
                        model everyCommunity := ethnicEquality.quantifier =>
                          { explanation := "沿用第四条各民族的全称范围，不限少数民族。" }
                    | NOUN "民族" =>
                        use_term ethnicEquality.communityTerm as community =>
                          { explanation := "第四条各民族的同一群体概念。" }
                | NOUN "团结" =>
                    model solidarity := ethnicConductBans.unityHead =>
                      { explanation := "沿用第四条民族团结的关系，不把禁止破坏当作本条义务的全部内容。" }
          | PART "的", { explanation := "维护及其全部并列对象限定义务内容。", value := .term maintainUnity.maintain }
        | NOUN "义务" => model obligation : NKind := .duty => { explanation := "规定公民的义务，不在本条增设处罚。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.UnityDuties

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Query.SourceQueries.PredicateCases
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«052-UnityDuties»
import CnLawNational.N.Constitution.S001.Part001

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.UnityDuties
private def sentences := article52.reviewProjection.get.sentences
#guard sentences.length == 6
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
open maintainUnity
open EthnicRelations
private def national52 := CnLawNational.N.Constitution.S001.i_119.rules
#guard national52.map (·.quote) == (sentences.map (·.source.quotation)).eraseDups
#guard national52.map (·.kind) == maintainUnity.maintenance.effect.positions.map (·.modality.value)
#guard maintenance.effect.positions.any (fun position => position.contents.any (fun content =>
  content.predicate == some maintain && content.membersAt? .obj == some [unity, solidarity]))
#guard sentences.all fun row =>
  let parts := row.tree.subtrees.map fun n => n.children.map (String.join ∘ Tree.tokens)
  parts.contains ["中华人民共和国公民","有维护国家统一和全国各民族团结的义务","。"] &&
  parts.contains ["维护","国家统一和全国各民族团结"] &&
  parts.contains ["国家统一","和","全国各民族团结"] &&
  parts.contains ["国家","统一"] && parts.contains ["全国各民族","团结"] &&
  parts.contains ["全国","各民族"] && parts.contains ["各","民族"]

private def country52 := GeneralPrinciple.stateNature.subject
private def stateGoal52 : PropertyAttribution ObjectId ObjectId :=
  ⟨country52, ⟨"cn.constitution.art52.unity"⟩⟩
private def communityGoal52 :
    PropertyAttribution (ObjectId × CnLaw.LegalModel.ScopeQuantifier × ObjectId) ObjectId :=
  ⟨(country52, .universal, ethnicEquality.community), protectionAndRelations.unity⟩
#guard maintainUnity.nationalUnity == stateGoal52
#guard maintainUnity.nationalUnityTerm.exportedModel.value == stateGoal52
-- The actual two object heads retain their own qualifications. The
-- universal quantifier belongs to the ethnic group in the second object.
#guard maintenance.effect.positions.any (fun position => position.contents.any (fun frame =>
  (frame.argumentAt? .obj).any (fun arg => arg.nominalFrames.map (fun nominal =>
    (nominal.head, nominal.qualifications.map (fun edge => (edge.governed.value, edge.role, edge.modifier.value)))) ==
    [(unity, [(unity, .nmod, state)]),
      (solidarity, [(solidarity, .nmod, community), (community, .nmod, nationwide)])])))
#guard (maintainUnity.syntax.fieldOccurrence? ``maintainUnity.everyCommunity).any (fun (path, _) =>
  (maintainUnity.syntax.sourceBindingAt? path).any (fun binding =>
    binding.dependency == some .det && binding.meaning == some (.quantifier .universal)))
#guard maintenance.effect.positions.any (fun position => position.contents.any (fun frame =>
  (frame.argumentAt? .obj).any (fun arg => arg.nominalFrames.any (fun nominal =>
    nominal.head == solidarity && nominal.meanings.any (fun edge =>
      edge.governed.value == community && edge.role == .det &&
      edge.modifier.declaration == ``maintainUnity.everyCommunity &&
      nominal.quantifierAt? edge.governed.source == some .universal) &&
    nominal.head == communityGoal52.property &&
    nominal.qualifications.map (fun edge => (edge.governed.value, edge.modifier.value)) ==
      [(communityGoal52.property, communityGoal52.subject.2.2),
        (communityGoal52.subject.2.2, communityGoal52.subject.1)]))))
-- Reinterpreting only the actual quantifier changes the resolved frame;
-- a stale query cannot silently evaluate the earlier universal reading.
#guard
  let original := maintenance.query.tree
  let key : Lean.Name := ``maintainUnity.everyCommunity
  let changed : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := original.fold fun label children =>
    let updated := if label.cat.fields.contains key then
      match label with
      | .terminal cat tok => .terminal { cat with payloads := cat.payloads.map fun payload =>
          if payload.declaration == (some key) then
            { payload with meaning := some (.quantifier .existential) } else payload } tok
      | _ => label
      else label
    RoseTree.node updated children
  original.components.map (·.text) == changed.components.map (·.text) &&
    (changed.normativeAscriptionFor? ``maintainUnity.maintenance).any (fun updated => updated != maintenance.effect) &&
    (let query := { maintenance.query with originCertificate := none, tree := changed }
     (query.evaluate (NormativeMemberCase.mk .established
       (⟨citizen, fun _ _ => .established, fun _ _ _ => .established⟩ : QualifiedNominalEvidence) (.dependency .obj) (fun _ _ _ => .established)) :
       Except ConditionError (FactStatus × List (NKind × List (List NormativeMemberReport)))) |>.toOption |>.isNone)
#guard solidarity == ethnicConductBans.unityHead && solidarity != unity
#guard citizen == PrivateProperty.protectListedOwnership.citizen

private def event52 : ObjectId := ⟨"event"⟩
private def person52 : ObjectId := ⟨"person"⟩
private def another52 : ObjectId := ⟨"other"⟩
private def statuses52 : List FactStatus := [.established,.negated,.undetermined]
private def test52 (member first second : FactStatus)
    (firstEvent firstPerson secondEvent secondPerson : ObjectId) :=
  let result : Except ConditionError (FactStatus × List (NKind × List (List NormativeMemberReport))) :=
    maintenance.query.evaluate (NormativeMemberCase.mk .established
    (⟨person52, fun _ _ => .undetermined, fun p category org =>
      if p == person52 && org == country52 && category == PrivateProperty.protectListedOwnership.citizen
      then member else .undetermined⟩ : QualifiedNominalEvidence) (.dependency .obj)
    (fun _ frame target =>
      if frame.predicate != some maintain then .undetermined
      else if target.value == some unity && event52 == firstEvent && person52 == firstPerson then first
      else if target.value == some solidarity && event52 == secondEvent && person52 == secondPerson then second
      else .undetermined))
  result.map (fun row => (row.1, List.map
    (fun (position : NKind × List (List NormativeMemberReport)) =>
      (position.1, List.map (List.map (fun (report : NormativeMemberReport) =>
        (report.member.value, report.status))) position.2)) row.2))

-- 共同的适用条件不决定两项履行事实；欠缺一项证据不否定另一项。
#guard statuses52.all fun member => statuses52.all fun first => statuses52.all fun second =>
  (test52 member first second event52 person52 event52 person52).toOption ==
    some (member, [(.duty, [[(some unity, first), (some solidarity, second)]])])
#guard [(another52, person52), (event52, another52)].all fun (e,p) =>
  (test52 .established .established .established e p event52 person52).toOption ==
    some (.established, [(.duty, [[(some unity, .undetermined), (some solidarity, .established)]])]) &&
  (test52 .established .established .established event52 person52 e p).toOption ==
    some (.established, [(.duty, [[(some unity, .established), (some solidarity, .undetermined)]])])
#guard (maintenance.query.evaluate (NormativeMemberCase.mk .negated
  (⟨person52, fun _ _ => .established, fun _ _ _ => .established⟩ : QualifiedNominalEvidence) (.dependency .obj)
  (fun _ _ _ => .undetermined))).toOption.any (fun (scope, positions) =>
    scope == .negated && positions.map (fun row => row.2.map (List.map (·.status))) == [[[.undetermined, .undetermined]]])
#guard (maintenance.query.evaluate (NormativeMemberCase.mk .established
  (⟨person52, fun _ _ => .established, fun _ _ _ => .established⟩ : QualifiedNominalEvidence) (.dependency .obj)
  (fun _ frame _ => if frame.predicate == some ethnicConductBans.undermining then .established else .undetermined))).toOption.any
    (fun (scope, positions) => scope == .established && positions.map (fun row => row.2.map (List.map (·.status))) == [[[.undetermined, .undetermined]]])
CNLAW-END-TESTS -/
