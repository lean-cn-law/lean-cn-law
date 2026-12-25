import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«014-EconomicDevelopment»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«016-StateEnterprise»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»

/-!
# 宪法第二章：休息、休养设施、工作时间和休假制度

劳动者的休息权与国家制定制度的职责分开记录。国家发展劳动者休息
和休养两类设施，也规定职工的工作时间和休假制度。后一句用「职工」
限定制度对象，不把这个限定倒加到第一款的「劳动者」。
-/
namespace CnLaw.Semantics.Constitution.RestAndLeave

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.EconomicDevelopment
open CnLaw.Semantics.Constitution.StateEnterprise
open CnLaw.Semantics.Constitution.EthnicRelations

formalized_article article43
  retained_from .enacted1982
  where
  | S rightToRest source 43 "1"  -- AI 层级原文：句子｜中华人民共和国劳动者有休息的权利。
    | NOUN .nsubj condition worker  -- AI 层级原文：名词短语｜中华人民共和国劳动者
      | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as country =>
          { explanation := "劳动者所属范围，不附加国籍或职工身份条件。" }
      | NOUN "劳动者" =>
          model worker := developProductivity.workers =>
            { explanation := "沿用劳动者概念；本款不要求先证明属于第二款所说职工。" }
    | VERB model entitlement := (rightToRest.kind, rightToRest.rest)  -- AI 层级原文：动词短语｜有休息的权利
      | VERB "有", { explanation := "将休息权系于本款所属劳动者。", value := .fromSyntax }
      | NOUN .obj  -- AI 层级原文：名词短语｜休息的权利
        | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜休息的
          | VERB "休息" export_term restTerm =>
              model rest : ObjectId := ⟨"cn.constitution.art43.rest"⟩ =>
                { explanation := "休息是权利内容；本款不直接确定工时和休假天数。" }
          | PART "的", { explanation := "休息是权利的内容。", value := .term rightToRest.rest }
        | NOUN "权利" => model kind : NKind := .right => { explanation := "确认劳动者休息的权利，不意味着已行使权利。" }
      , { formalization := fun node =>
            model restAt :=
              (fun (person event : ObjectId) (scope : FactStatus)
                  (membershipAt : ObjectId → ObjectId → ObjectId → FactStatus)
                  (enjoyed : ObjectId → ObjectId → ObjectId → FactStatus) =>
                (entitlement.activeStatus (scope, membershipAt person country),
                 enjoyed person event entitlement.effect.2)) => node }
    | PUNCT "。"
  | S supportRest source 43 "2"  -- AI 层级原文：句子｜国家发展劳动者休息和休养的设施，规定职工的工作时间和休假制度。
    | NOUN .nsubj condition  -- AI 层级原文：名词短语｜国家
      | NOUN "国家" => use_term protectionAndRelations.stateActorTerm as state =>
          { explanation := "两项制度措施的主体，未指定某一执行机关。" }
    | VERB  -- AI 层级原文：动词短语｜发展劳动者休息和休养的设施，规定职工的工作时间和休假制度
      | VERB model developFacilities := (supportRest.development, supportRest.beneficiary, supportRest.facilities, supportRest.purposes)  -- AI 层级原文：动词短语｜发展劳动者休息和休养的设施
        | VERB "发展" => model development : NKind := .duty => { explanation := "对两种用途的设施承担发展职责。" }
        | NOUN  -- AI 层级原文：名词短语｜劳动者休息和休养的设施
          | S .adjunction  -- AI 层级原文：从句·修饰｜劳动者休息和休养的
            | NOUN "劳动者" =>
                model beneficiary := rightToRest.worker =>
                  { explanation := "设施服务于劳动者；不以职工身份作额外条件。" }
            | VERB as purposes  -- AI 层级原文：动词短语｜休息和休养
              | VERB "休息" =>
                  use_term rightToRest.restTerm as resting =>
                    { explanation := "设施供休息使用，复用第一款概念。" }
              | CCONJ "和", { explanation := "两项活动共享劳动者与设施。", value := .term supportRest.purposes }
              | VERB "休养" =>
                  model recuperation : ObjectId := ⟨"cn.constitution.art43.recuperation"⟩ =>
                    { explanation := "与休息并列的设施用途，不据此确定医疗待遇。" }
            | PART "的", { explanation := "设施供劳动者休息和休养。", value := .term supportRest.facilities }
          | NOUN "设施" =>
              model facilities : ObjectId := ⟨"cn.constitution.art43.facilities"⟩ =>
                { explanation := "同一中心语承载休息和休养两项用途，不必是两座不同设施。" }
        , { formalization := fun node =>
              model facilitiesAt :=
                (fun (event : ObjectId) (scope : FactStatus) (actor : ObjectId → FactStatus) developed =>
                  (fun (_, workers, site, uses) =>
                    Observation.eventActionsBy uses (event, state) (developFacilities.activeStatus (scope, actor))
                      (fun purpose => (purpose, workers, site, purpose)) none developed) developFacilities.effect) => node }
      | PUNCT "，"
      | VERB .conj model regulateTimeAndLeave := (supportRest.regulation, supportRest.employee, supportRest.subjects.map Prod.snd)  -- AI 层级原文：动词短语｜规定职工的工作时间和休假制度
        | VERB "规定" =>
            model regulation : NKind := .duty =>
              { explanation := "国家需规定工时和休假制度，不能用发展设施替代。" }
        | NOUN  -- AI 层级原文：名词短语｜职工的工作时间和休假制度
          | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜职工的
            | NOUN "职工" =>
                model employee := democraticManagement.workers =>
                  { explanation := "本句制度所指职工，复用第十六条的职工概念，不缩限第一款休息权。" }
            | PART "的", { explanation := "职工限定后列两项。", value := .term supportRest.employee }
          | NOUN as subjects  -- AI 层级原文：名词短语｜工作时间和休假制度
            | NOUN export_term workingTimeTerm  -- AI 层级原文：名词短语｜工作时间
              | VERB "工作" =>
                  model work : ObjectId := ⟨"cn.constitution.art43.work"⟩ =>
                    { explanation := "限定制度中的时间为工作时间，不是休假时段。" }
              | NOUN "时间" =>
                  model workingTime : ObjectId := ⟨"cn.constitution.art43.workingTime"⟩ =>
                    { explanation := "应规定工作时间，不由本条填入数值。" }
            | CCONJ "和", { explanation := "并列工作时间、休假制度。", value := .term supportRest.subjects }
            | NOUN .conj export_term leaveSystemTerm  -- AI 层级原文：名词短语｜休假制度
              | VERB "休假" =>
                  model leave : ObjectId := ⟨"cn.constitution.art43.leave"⟩ =>
                    { explanation := "独立制度事项，不等于所有休息方式。" }
              | NOUN "制度" =>
                  model leaveSystem : ObjectId := ⟨"cn.constitution.art43.leaveSystem"⟩ =>
                    { explanation := "应规定休假制度，不由本条判断具体假种和天数。" }
        , { formalization := fun node =>
              model rulesAt :=
                (fun (event : ObjectId) (scope : FactStatus) (actor : ObjectId → FactStatus) regulated =>
                  Observation.eventActionsBy subjects (event, state) (regulateTimeAndLeave.activeStatus (scope, actor))
                    (fun (activity, target) => (target, regulateTimeAndLeave.effect.2.1, activity, target)) none regulated) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.RestAndLeave

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«043-RestAndLeave»
import CnLawNational.N.Constitution.S001.Part001

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.RestAndLeave

private def national :=
  CnLawNational.N.Constitution.S001.i_102.rules ++ CnLawNational.N.Constitution.S001.i_103.rules
private def sentences := article43.reviewProjection.sentences
#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.map (·.source.quotation)).eraseDups == national.map (·.quote)
#guard (sentences.filter (·.source.provision.paragraph == "1")).length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 6

private def entitlement := rightToRest.model.expected.entitlement
private def facilities := supportRest.model.expected.developFacilities
private def regulation := supportRest.model.expected.regulateTimeAndLeave

#guard national.map (·.kind) == [entitlement.effect.1, facilities.effect.1]
#guard facilities.effect.1 == regulation.effect.1
#guard entitlement.effect.2 == rightToRest.rest
-- The actual grammatical carrier, nominal modality and content have
-- separate source positions. No legal effect is inferred from a noun's
-- modality alone; the existing normative rule still provides assertion.
#guard (rightToRest.syntax.predicateFrameFor? ``rightToRest.entitlement).any fun frame =>
  frame.head.isNone && frame.predicate.isNone && frame.modality?.isNone &&
  (frame.argumentAt? .obj).any (fun argument => argument.bindings.any (fun member =>
    member.declaration == ``rightToRest.kind && member.meaning == some (.modality .right) &&
    (rightToRest.syntax.nominalMemberDependents? argument member .acl).any (fun contents =>
      contents.length == 1 && contents.all (fun path =>
        (rightToRest.syntax.predicateFrameAt? path).any (fun content =>
          content.predicate == some rightToRest.rest)))))
#guard facilities.effect.2.1 == rightToRest.worker
#guard regulation.effect.2.1 == supportRest.employee
#guard rightToRest.worker != supportRest.employee
#guard facilities.effect.2.2.2 == [rightToRest.rest, supportRest.recuperation]
#guard regulation.effect.2.2 == [supportRest.workingTime, supportRest.leaveSystem]
#guard regulation.effect.2.2.eraseDups.length == 2

#guard entitlement.activeStatus (.established, fun key =>
  if key == rightToRest.worker then .established else .negated) == .established
#guard entitlement.activeStatus (.established, fun key =>
  if key == supportRest.employee then .established else .undetermined) == .undetermined
#guard entitlement.activeStatus (.established, fun _ => .negated) == .negated
#guard facilities.activeStatus (.established, fun id =>
  if id == supportRest.state then .established else .negated) == .established
#guard facilities.activeStatus (.established, fun _ => .undetermined) == .undetermined
#guard regulation.activeStatus (.established, fun id =>
  if id == supportRest.state then .established else .negated) == .established
#guard regulation.activeStatus (.established, fun _ => .negated) == .negated

-- One subject supplies both duties, but proof of performance is separate.
#guard (supportRest.syntax.compileCondition (Facts := Unit) fun name =>
    if name == `state then some (fun _ => .undetermined) else none).toOption.any fun plan =>
  plan.inputs == [`state] && plan.evaluate () == .undetermined
#guard [FactStatus.established, .negated, .undetermined].all fun status =>
  let actor := fun id => if id == supportRest.state then status else FactStatus.established
  facilities.activeStatus (.established, actor) == status &&
    regulation.activeStatus (.established, actor) == status
#guard (supportRest.syntax.fieldOccurrence? ``supportRest.developFacilities).any fun (i, group) =>
  (supportRest.syntax.fieldOccurrence? ``supportRest.regulateTimeAndLeave).any fun (j, other) =>
    i != j && group.value.cat.dependency.isNone && other.value.cat.dependency == some .conj

#guard rightToRest.termEntries.any (fun t => t.spelling == "休息" && t.declaresTerm)
#guard supportRest.termEntries.any (fun t => t.spelling == "休息" && !t.declaresTerm)
#guard supportRest.termEntries.any (fun t => t.spelling == "工作时间" && t.declaresTerm)
#guard supportRest.termEntries.any (fun t => t.spelling == "休假制度" && t.declaresTerm)

private def spanText (row : SentenceProjection) (span : Nat × Nat) : String :=
  ((row.source.quotation.drop span.1).take (span.2 - span.1)).toString
#guard (sentences.filter (·.source.provision.paragraph == "2")).all fun row =>
  row.tree.constituentSpans.any fun develop =>
    spanText row develop.span == "发展劳动者休息和休养的设施" &&
    row.tree.constituentSpans.any (fun regulate =>
      spanText row regulate.span == "规定职工的工作时间和休假制度" && regulate.parent == develop.parent)
private def scopedMarker (row : SentenceProjection) (phrase marker : String)
    (siblings : List String) (within : Bool) : Bool :=
  row.tree.constituentSpans.any fun owner =>
    let expectedParent := if within then some owner.id else owner.parent
    owner.phrase && owner.parent.isSome && spanText row owner.span == phrase &&
    row.tree.constituentSpans.any (fun leaf =>
      !leaf.phrase && spanText row leaf.span == marker && leaf.parent == some owner.id) &&
    siblings.all (fun text => row.tree.constituentSpans.any (fun child =>
      child.parent == expectedParent && spanText row child.span == text))

#guard (sentences.filter (·.source.provision.paragraph == "1")).all fun row =>
  scopedMarker row "休息的" "的" ["权利"] false
#guard (sentences.filter (·.source.provision.paragraph == "2")).all fun row =>
  scopedMarker row "发展劳动者休息和休养的设施，规定职工的工作时间和休假制度" "，"
    ["发展劳动者休息和休养的设施", "规定职工的工作时间和休假制度"] true &&
  scopedMarker row "劳动者休息和休养的" "的" ["设施"] false &&
  scopedMarker row "休息和休养" "和" ["休息", "休养"] true &&
  scopedMarker row "职工的" "的" ["工作时间和休假制度"] false &&
  scopedMarker row "工作时间和休假制度" "和" ["工作时间", "休假制度"] true

#print axioms supportRest.regulateTimeAndLeave

open CnLaw.Semantics.Constitution
private def person43 : ObjectId := ⟨"worker"⟩
private def event43 : ObjectId := ⟨"event"⟩
private def states43 : List FactStatus := [.established, .negated, .undetermined]
private def actor43 (g : ObjectId) : FactStatus :=
  if g == GeneralPrinciple.stateNature.subject then .established else .negated

#guard states43.all fun actual =>
  let query := fun who event => rightToRest.restAt who event .established
    (fun p country k => if p == person43 && actor43 country == .established &&
      k == EconomicDevelopment.developProductivity.workers then .established else .undetermined)
    (fun p e act => if p == person43 && e == event43 && act == rightToRest.rest then actual else .undetermined)
  query person43 event43 == (.established, actual) &&
    query person43 person43 == (.established, .undetermined) &&
    query event43 event43 == (.undetermined, .undetermined)

-- 同一事件中，两项用途与两项制度的履行证据分别读，不能用其中一项补另一项。
#guard states43.all fun scope => states43.all fun first => states43.all fun second =>
  let sites := supportRest.facilitiesAt event43 scope actor43 fun e g who site use =>
    if e != event43 || actor43 g != .established || who != rightToRest.worker ||
      site != ⟨"cn.constitution.art43.facilities"⟩ then .undetermined
    else if use == ⟨"cn.constitution.art43.rest"⟩ then first
    else if use == ⟨"cn.constitution.art43.recuperation"⟩ then second else .undetermined
  let rules := supportRest.rulesAt event43 scope actor43 fun e g who act target =>
    if e != event43 || actor43 g != .established || who != StateEnterprise.democraticManagement.workers then .undetermined
    else if act == ⟨"cn.constitution.art43.work"⟩ && target == ⟨"cn.constitution.art43.workingTime"⟩ then first
    else if act == ⟨"cn.constitution.art43.leave"⟩ && target == ⟨"cn.constitution.art43.leaveSystem"⟩ then second
    else .undetermined
  sites == [(rightToRest.rest, scope, first), (supportRest.recuperation, scope, second)] &&
    rules == [(supportRest.workingTime, scope, first), (supportRest.leaveSystem, scope, second)]
CNLAW-END-TESTS -/
