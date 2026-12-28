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
    model entitlement
    | NOUN .nsubj condition worker  -- AI 层级原文：名词短语｜中华人民共和国劳动者
      | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as country =>
          { explanation := "劳动者所属范围，不附加国籍或职工身份条件。" }
      | NOUN "劳动者" =>
          model worker := developProductivity.workers =>
            { explanation := "沿用劳动者概念；本款不要求先证明属于第二款所说职工。" }
    | VERB  -- AI 层级原文：动词短语｜有休息的权利
      | VERB "有" => model ascription : NormativeAscription := .ascribes =>
          { explanation := "将休息权系于本款所属劳动者。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜休息的权利
        | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜休息的
          | VERB "休息" export_term restTerm =>
              model rest : ObjectId := ⟨"cn.constitution.art43.rest"⟩ =>
                { explanation := "休息是权利内容；本款不直接确定工时和休假天数。" }
          | PART "的", { explanation := "休息是权利的内容。", value := .term rightToRest.rest }
        | NOUN "权利" => model kind : NKind := .right => { explanation := "确认劳动者休息的权利，不意味着已行使权利。" }
    | PUNCT "。"
  | S supportRest source 43 "2"  -- AI 层级原文：句子｜国家发展劳动者休息和休养的设施，规定职工的工作时间和休假制度。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜国家
      | NOUN "国家" => use_term protectionAndRelations.stateActorTerm as state =>
          { explanation := "两项制度措施的主体，未指定某一执行机关。" }
    | VERB  -- AI 层级原文：动词短语｜发展劳动者休息和休养的设施，规定职工的工作时间和休假制度
      | VERB as developFacilities  -- AI 层级原文：动词短语｜发展劳动者休息和休养的设施
        | VERB "发展" => model development : NKind := .duty => { explanation := "对两种用途的设施承担发展职责。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜劳动者休息和休养的设施
          | S .adjunction .acl  -- AI 层级原文：从句·修饰｜劳动者休息和休养的
            | NOUN "劳动者" .nsubj =>
                model beneficiary := rightToRest.worker =>
                  { explanation := "设施服务于劳动者；不以职工身份作额外条件。" }
            | VERB as purposes  -- AI 层级原文：动词短语｜休息和休养
              | VERB "休息" =>
                  use_term rightToRest.restTerm as resting =>
                    { explanation := "设施供休息使用，复用第一款概念。" }
              | CCONJ "和", { explanation := "两项活动共享劳动者与设施。" }
              | VERB "休养" .conj =>
                  model recuperation : ObjectId := ⟨"cn.constitution.art43.recuperation"⟩ =>
                    { explanation := "与休息并列的设施用途，不据此确定医疗待遇。" }
            | PART "的" .case, { explanation := "设施供劳动者休息和休养。" }
          | NOUN "设施" =>
              model facilities : ObjectId := ⟨"cn.constitution.art43.facilities"⟩ =>
                { explanation := "同一中心语承载休息和休养两项用途，不必是两座不同设施。" }
      | PUNCT "，"
      | VERB .conj as regulateTimeAndLeave  -- AI 层级原文：动词短语｜规定职工的工作时间和休假制度
        | VERB "规定" =>
            model regulation : NKind := .duty =>
              { explanation := "国家需规定工时和休假制度，不能用发展设施替代。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜职工的工作时间和休假制度
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜职工的
            | NOUN "职工" =>
                model employee := democraticManagement.workers =>
                  { explanation := "本句制度所指职工，复用第十六条的职工概念，不缩限第一款休息权。" }
            | PART "的" .case, { explanation := "职工限定后列两项。" }
            , { description := "共享所属限定分别作用两项制度。", adjunctDistribution := .distributive }
          | NOUN  -- AI 层级原文：名词短语｜工作时间和休假制度
            | NOUN export_term workingTimeTerm  -- AI 层级原文：名词短语｜工作时间
              | VERB "工作" .compound =>
                  model work : ObjectId := ⟨"cn.constitution.art43.work"⟩ =>
                    { explanation := "限定制度中的时间为工作时间，不是休假时段。" }
              | NOUN "时间" =>
                  model workingTime : ObjectId := ⟨"cn.constitution.art43.workingTime"⟩ =>
                    { explanation := "应规定工作时间，不由本条填入数值。" }
            | CCONJ "和", { explanation := "并列工作时间、休假制度。" }
            | NOUN .conj export_term leaveSystemTerm  -- AI 层级原文：名词短语｜休假制度
              | VERB "休假" .compound =>
                  model leave : ObjectId := ⟨"cn.constitution.art43.leave"⟩ =>
                    { explanation := "独立制度事项，不等于所有休息方式。" }
              | NOUN "制度" =>
                  model leaveSystem : ObjectId := ⟨"cn.constitution.art43.leaveSystem"⟩ =>
                    { explanation := "应规定休假制度，不由本条判断具体假种和天数。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.RestAndLeave

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Query.SourceQueries.PredicateCases
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«043-RestAndLeave»
import CnLawNational.N.Constitution.S001.Part001

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.RestAndLeave

private def national :=
  CnLawNational.N.Constitution.S001.i_102.rules ++ CnLawNational.N.Constitution.S001.i_103.rules
private def sentences := article43.reviewProjection.get.sentences
#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.map (·.source.quotation)).eraseDups == national.map (·.quote)
#guard (sentences.filter (·.source.provision.paragraph == "1")).length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 6

private def entitlement := rightToRest.entitlement
private def facilities := supportRest.developFacilities
private def regulation := supportRest.regulateTimeAndLeave

#guard national.map (·.kind) == entitlement.effect.positions.map (·.modality.value) ++ facilities.modality?.toList
#guard facilities.modality? == some .duty && regulation.modality? == some .duty
#guard entitlement.effect.positions.map (fun position => position.contents.map (·.predicate)) == [[some rightToRest.rest]]
-- The actual grammatical carrier, nominal modality and content have
-- separate source positions. The typed assertion is independent of the
-- mentioned modality; the root model is now generated from these sources.
#guard (rightToRest.syntax.predicateFrameFor? ``rightToRest.entitlement).any fun frame =>
  frame.head == some ``rightToRest.ascription && frame.predicate.isNone && frame.modality?.isNone &&
  (frame.argumentAt? .obj).any (fun argument => argument.bindings.any (fun member =>
    member.declaration == ``rightToRest.kind && member.meaning == some (.modality .right) &&
    (rightToRest.syntax.nominalMemberDependents? argument member .acl).any (fun contents =>
      contents.length == 1 && contents.all (fun path =>
        (rightToRest.syntax.predicateFrameAt? path).any (fun content =>
          content.predicate == some rightToRest.rest)))))
#guard facilities.subjectBinding?.bind (·.value) == some supportRest.state
#guard regulation.subjectBinding?.bind (·.value) == some supportRest.state
#guard facilities.qualifiedObject?.map (·.head) == some supportRest.facilities
#guard (supportRest.syntax.predicateFramesFor? ``supportRest.purposes).any fun rows =>
  rows.map (·.predicate) == [some rightToRest.rest, some supportRest.recuperation] &&
  rows.all (fun frame => frame.subjectBinding?.bind (·.value) == some rightToRest.worker)
#guard rightToRest.worker != supportRest.employee
#guard (regulation.argumentAt? .obj).any fun arg =>
  arg.nominalFrames.map (·.head) == [supportRest.workingTime, supportRest.leaveSystem] &&
  arg.nominalFrames.map (·.qualifiers) == [[supportRest.work, supportRest.employee], [supportRest.leave, supportRest.employee]]

#guard entitlement.activeStatus (.established, .established) == .established
#guard entitlement.activeStatus (.established, .undetermined) == .undetermined
#guard entitlement.activeStatus (.established, .negated) == .negated

-- One subject supplies both duties, but applicability and observations of
-- the individual source occurrences are separate.
#guard [FactStatus.established, .negated, .undetermined].all fun status =>
  let actor := fun id => if id == supportRest.state then status else FactStatus.established
  let applicability := fun frame : SourcePredicateFrame =>
    (frame.subjectBinding?.bind (·.value)).map actor |>.getD .undetermined
  let qualification := supportRest.developFacilities.query.evaluate
    (⟨fun frame _ => applicability frame, fun _ _ _ => .undetermined⟩ : PredicateQualificationCase)
  let members := supportRest.regulateTimeAndLeave.query.evaluate
    (⟨.dependency .obj, fun frame _ => applicability frame, fun _ _ _ => .undetermined⟩ : PredicateParticipationCase)
  qualification.toOption.any (fun rows => rows.flatMap (fun row => row.2.map (·.applicability)) == [status,status]) &&
  members.toOption.any (fun rows => rows.flatMap (fun row => row.2.map (·.applicability)) == [status,status])
#guard (supportRest.syntax.fieldOccurrence? ``supportRest.developFacilities).any fun (i, group) =>
  (supportRest.syntax.fieldOccurrence? ``supportRest.regulateTimeAndLeave).any fun (j, other) =>
    i != j && group.value.cat.dependency.isNone && other.value.cat.dependency == some .conj

#guard rightToRest.termEntries.get.any (fun t => t.spelling == "休息" && t.declaresTerm)
#guard supportRest.termEntries.get.any (fun t => t.spelling == "休息" && !t.declaresTerm)
#guard supportRest.termEntries.get.any (fun t => t.spelling == "工作时间" && t.declaresTerm)
#guard supportRest.termEntries.get.any (fun t => t.spelling == "休假制度" && t.declaresTerm)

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
  let query := fun who event => rightToRest.entitlement.query.evaluate (NormativeAscriptionCase.mk .established
    ⟨who, fun _ _ => .undetermined, fun p k country =>
      if p == person43 && actor43 country == .established &&
        k == EconomicDevelopment.developProductivity.workers then .established else .undetermined⟩
    (fun modality frame => if modality.value == .right && who == person43 && event == event43 && frame.predicate == some rightToRest.rest
      then actual else .undetermined))
  query person43 event43 == .ok (.established, [(.right, [actual])]) &&
    query person43 person43 == .ok (.established, [(.right, [.undetermined])]) &&
    query event43 event43 == .ok (.undetermined, [(.right, [.undetermined])])

-- 同一事件中，两项用途与两项制度的履行证据分别读，不能用其中一项补另一项。
#guard states43.all fun scope => states43.all fun first => states43.all fun second =>
  [event43,person43].all fun e =>
  let firstExpected := if e == event43 then first else .undetermined
  let secondExpected := if e == event43 then second else .undetermined
  let sites := supportRest.developFacilities.query.evaluate (⟨fun _ _ => scope,
    fun frame subject q =>
      if e != event43 || frame.modality? != some .duty || subject.value != some supportRest.state ||
          q.role != .acl || q.target.value != some supportRest.facilities ||
          q.predicate.subjectBinding?.bind (·.value) != some rightToRest.worker then .undetermined
      else if q.predicate.predicate == some rightToRest.rest then first
      else if q.predicate.predicate == some supportRest.recuperation then second else .undetermined⟩ : PredicateQualificationCase)
  let rules := supportRest.regulateTimeAndLeave.query.evaluate (⟨.dependency .obj, fun _ _ => scope,
    fun frame subject member =>
      if e != event43 || frame.modality? != some .duty || subject.value != some supportRest.state then .undetermined
      else match frame.argumentAt? .obj with
        | none => .undetermined
        | some arg =>
          match arg.nominalFrames.filter (fun n => n.headBinding.source == member.source && some n.head == member.value) with
          | [n] => if n.head == supportRest.workingTime && n.qualifiers == [supportRest.work, supportRest.employee] then first
                   else if n.head == supportRest.leaveSystem && n.qualifiers == [supportRest.leave, supportRest.employee] then second
                   else .undetermined
          | _ => .undetermined⟩ : PredicateParticipationCase)
  sites.toOption.any (fun rows => rows.flatMap (fun row => row.2.map fun q =>
    (q.qualification.predicate.predicate, q.applicability, q.participants.map (·.status))) ==
      [(some rightToRest.rest,scope,[firstExpected]),(some supportRest.recuperation,scope,[secondExpected])]) &&
  rules.toOption.any (fun rows => rows.flatMap (fun row => row.2.map fun q =>
    (q.member.value,q.applicability,q.participants.map (·.status))) ==
      [(some supportRest.workingTime,scope,[firstExpected]),(some supportRest.leaveSystem,scope,[secondExpected])])
-- A same-text wrong attachment is not a valid substitute for the source.
#guard
  let original := supportRest.syntax
  let changed : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := original.fold fun label children =>
    let node : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := RoseTree.node label children
    if label.cat.dependency == some .acl then node.withDependency .obj else node
  original.components.map (·.text) == changed.components.map (·.text) &&
    (({ supportRest.developFacilities.query with originCertificate := none, tree := changed }).evaluate
      (⟨fun _ _ => .established,fun _ _ _ => .established⟩ : PredicateQualificationCase)).toOption.isNone
CNLAW-END-TESTS -/
