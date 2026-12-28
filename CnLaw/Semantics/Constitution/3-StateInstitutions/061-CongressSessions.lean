import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«059-CongressComposition»
import CnLaw.Kernel.Quantitative.NumericBounds
import CnLaw.Kernel.Quantitative.VotingEvidence

/-!
# 全国人大会议的召集与主持

临时召集的两条路径按本次会议分别核证。达到条件表示可以召集；
实际召集、召开和选举本次主席团各有事实依据。
-/

namespace CnLaw.Semantics.Constitution.CongressSessions

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution.CongressComposition
open CnLaw.VotingThreshold

formalized_article article61
  retained_from .enacted1982
  where
  | S annual source 61 "1"  -- AI 层级原文：句子｜全国人民代表大会会议每年举行一次，由全国人民代表大会常务委员会召集。
    | NOUN  -- AI 层级原文：名词短语｜全国人民代表大会会议
      | PROPN "全国人民代表大会" => use_term powerOrgans.npcTerm as congress =>
          { explanation := "本条所称全国人民代表大会。" }
      | NOUN "会议" export_term meetingTerm =>
          model meeting : ObjectId := ⟨"cn.constitution.art61.meeting"⟩ =>
            { explanation := "全国人大会议，个案按会议标识查证。" }
    | VERB  -- AI 层级原文：动词短语｜每年举行一次
      | ADV "每年" =>
          model period : CnLaw.Semantics.ComparisonConditions.Unit := .calendarYear =>
            { explanation := "按年。" }
      | VERB "举行" => model hold : ObjectId := ⟨"cn.constitution.art61.hold"⟩ => { explanation := "举行会议。" }
      | NOUN  -- AI 层级原文：名词短语｜一次
        | NUM "一" => model count : Nat := 1 => { explanation := "每年一次。" }
        | NOUN "次", { explanation := "计数单位为次数。", value := .term annual.count }
    | PUNCT "，"
    | VERB  -- AI 层级原文：动词短语｜由全国人民代表大会常务委员会召集
      | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜由全国人民代表大会常务委员会
        | ADP "由", { explanation := "指明召集机关。", value := .term annual.committee }
        | PROPN "全国人民代表大会常务委员会" => use_term standing.npcscTerm as committee =>
            { explanation := "常委会承担召集或必要性认定。" }
      | VERB "召集" export_term conveneTerm =>
          model convene : ObjectId := ⟨"cn.constitution.art61.convene"⟩ =>
            { explanation := "与举行会议分开。" }
      , { formalization := fun node =>
          model arrangement :
            (CnLaw.Objects.ObjectRef × ObjectId × ObjectId × CnLaw.Semantics.ComparisonConditions.Unit × Nat × CnLaw.Objects.ObjectRef × ObjectId) :=
            (annual.congress, annual.meeting, annual.hold, annual.period, annual.count, annual.committee, annual.convene) => node }
    | PUNCT "。"
  | S extraordinary source 61 "1"
    -- AI 层级原文：句子｜如果全国人民代表大会常务委员会认为必要，或者有五分之一以上的全国人民代表大会代表提议，可以临时召集全国人民代表大会会议。
    | VERB
      | S .conditional
        -- AI 层级原文：动词短语·修饰｜如果全国人民代表大会常务委员会认为必要，或者有五分之一以上的全国人民代表大会代表提议
        | ADV "如果", { explanation := "引出两个可独立满足的条件。" }
        | S  -- AI 层级原文：从句｜全国人民代表大会常务委员会认为必要
          | PROPN "全国人民代表大会常务委员会" .nsubj => use_term standing.npcscTerm as committee =>
              { explanation := "常委会承担召集或必要性认定。" }
          | VERB  -- AI 层级原文：动词短语｜认为必要
            | VERB "认为" => model necessity : ObjectId := ⟨"cn.constitution.art61.necessity"⟩ => { explanation := "常委会的认定。" }
            | ADJ "必要" .xcomp, { explanation := "须认定本次临时会议必要。" }
        | PUNCT "，"
        | CCONJ "或者" .any, { explanation := "两条路径择一即可。" }
        | S .conj  -- AI 层级原文：从句｜有五分之一以上的全国人民代表大会代表提议
          | VERB "有" .compound, { explanation := "须有实际提议。" }
          | NOUN .nsubj  -- AI 层级原文：名词短语｜五分之一以上的全国人民代表大会代表
            | NOUN .nummod  -- AI 层级原文：名词短语·修饰｜五分之一以上的
              | NOUN  -- AI 层级原文：名词短语｜五分之一以上
                | NOUN .nmod
                  | NUM "五" => model ratioDenominator : Nat := 5 => { explanation := "法定分母的实际数词。" }
                  | PART "分之" .case => model ratioRole : RatioTokenRole := .division => { explanation := "真实分数关系。" }
                | NUM "一" => model ratio : Nat := 1 => { explanation := "以全体全国人大代表为比例基数。" }
                | ADV "以上" .advmod => model inclusive : ThresholdKind := .ge => { explanation := "包含恰好五分之一。" }
              | PART "的", { explanation := "比例限定提议代表。" }
            | NOUN  -- AI 层级原文：名词短语｜全国人民代表大会代表
              | PROPN "全国人民代表大会" .nmod => use_term powerOrgans.npcTerm as congress =>
                  { explanation := "本条所称全国人民代表大会。" }
              | NOUN "代表" => use_term composition.deputyTerm as deputy => { explanation := "全国人大代表。" }
          | VERB "提议" =>
              model proposal : ObjectId := ⟨"cn.constitution.art61.proposal"⟩ =>
                { explanation := "对象是本次临时会议。" }
      | PUNCT "，"
      | VERB as conveningFrame  -- AI 层级原文：动词短语｜可以临时召集全国人民代表大会会议
        | AUX "可以" => model permissionMode : NKind := .permission => { explanation := "许可召集。" }
        | ADV "临时" .advmod =>
            model special : ObjectId := ⟨"cn.constitution.art61.special"⟩ =>
              { explanation := "限定召集类型。" }
        | VERB "召集" => use_term annual.conveneTerm as convene => { explanation := "与通常召集行为同类。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜全国人民代表大会会议
          | PROPN "全国人民代表大会" .nmod => use_term powerOrgans.npcTerm as body => { explanation := "被召集会议所属机关。" }
          | NOUN "会议" =>
              use_term annual.meetingTerm as meeting =>
                { explanation := "全国人大会议，个案按会议标识查证。" }
    | PUNCT "。"
  | S chairing source 61 "2"  -- AI 层级原文：句子｜全国人民代表大会举行会议的时候，选举主席团主持会议。
    | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜全国人民代表大会举行会议的时候
      | VERB .adjunction  -- AI 层级原文：动词短语·修饰｜全国人民代表大会举行会议的
        | VERB  -- AI 层级原文：动词短语｜全国人民代表大会举行会议
          | PROPN "全国人民代表大会" => use_term powerOrgans.npcTerm as congress =>
              { explanation := "本条所称全国人民代表大会。" }
          | VERB "举行" => model hold := annual.hold => { explanation := "本次会议正在举行。" }
          | NOUN "会议" =>
              use_term annual.meetingTerm as meeting =>
                { explanation := "全国人大会议，个案按会议标识查证。" }
        | PART "的", { explanation := "时间限制。", value := .term chairing.hold }
      | NOUN "时候", { explanation := "在举行本次会议时。", value := .term chairing.hold }
    | PUNCT "，"
    | VERB  -- AI 层级原文：动词短语｜选举主席团主持会议
      | VERB "选举" =>
          model elect : ObjectId := ⟨"cn.constitution.art61.elect"⟩ =>
            { explanation := "须为本次会议选举。" }
      | NOUN "主席团" export_term presidiumTerm =>
          model presidium : CnLaw.Objects.ObjectRef := (.category ⟨"cn.classification.npc-session-body"⟩ ⟨"prc.npc.session_presidium"⟩) =>
            { explanation := "本次会议选出的主席团。" }
      | VERB  -- AI 层级原文：动词短语｜主持会议
        | VERB "主持" =>
            model chair : ObjectId := ⟨"cn.constitution.art61.chair"⟩ =>
              { explanation := "主持本次会议。" }
        | NOUN "会议" =>
            use_term annual.meetingTerm as chairedMeeting =>
              { explanation := "全国人大会议，个案按会议标识查证。" }
      , { formalization := fun node =>
          model procedure :
            (CnLaw.Objects.ObjectRef × ObjectId × ObjectId × CnLaw.Objects.ObjectRef × ObjectId × ObjectId × ObjectId) :=
            (chairing.congress, chairing.hold, chairing.elect, chairing.presidium,
              chairing.chair, chairing.meeting, chairing.chairedMeeting) =>
          model mayChairAt :=
            (fun (event candidate : ObjectId)
                (inSession : ObjectId → CnLaw.Objects.ObjectRef → ObjectId → ObjectId → FactStatus)
                (elected : ObjectId → ObjectId → CnLaw.Objects.ObjectRef → ObjectId → CnLaw.Objects.ObjectRef → ObjectId → ObjectId → FactStatus) =>
              let (body, hold, elect, group, chair, held, target) := procedure
              (inSession event body hold held).and (elected event candidate body elect group chair target)) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.CongressSessions

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Query.Quantifiers
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«061-CongressSessions»
import CnLawNational.N.Constitution.S001.Part001
import CnLawNational.N.Constitution.S001.Part002

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.CongressSessions
private def sentences := article61.reviewProjection.get.sentences
#guard sentences.length == 18
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
open CnLawNational.N.Constitution.S001
open CnLaw.VotingThreshold
open CnLaw.Semantics.Constitution.CongressComposition

#guard (sentences.map (·.source.quotation)).eraseDups == (i_132.rules ++ i_133.rules).map (·.quote)
#guard sentences.all fun row =>
  let q := row.tree.subtrees.map fun n => n.children.map (String.join ∘ Tree.tokens)
  if row.source.quotation.startsWith "如果" then
    q.contains ["如果","全国人民代表大会常务委员会认为必要","，","或者",
      "有五分之一以上的全国人民代表大会代表提议"] &&
    q.contains ["五分之","一","以上"] && q.contains ["五","分之"] &&
    q.contains ["可以","临时","召集","全国人民代表大会会议"]
  else if row.source.provision.paragraph == "1" then
    q.contains ["全国人民代表大会会议","每年举行一次","，","由全国人民代表大会常务委员会召集","。"] &&
    q.contains ["每年","举行","一次"]
  else
    q.contains ["全国人民代表大会举行会议的时候","，","选举主席团主持会议","。"] &&
    q.contains ["选举","主席团","主持会议"]
#guard annual.model.expected.arrangement ==
  (.object ⟨"cn-npc"⟩,⟨"cn.constitution.art61.meeting"⟩,⟨"cn.constitution.art61.hold"⟩,
    .calendarYear,1,.object ⟨"cn-npcsc"⟩,⟨"cn.constitution.art61.convene"⟩)

private def meeting61 : ObjectId := ⟨"meeting-a"⟩
private def otherMeeting61 : ObjectId := ⟨"meeting-b"⟩
private def amendment64 : ObjectId := ⟨"constitutional-amendment"⟩
private def target61 : ObjectId := ⟨"cn.constitution.art61.meeting"⟩
private def stages61 := [FactStatus.established,.negated,.undetermined]
private def expectedOr61 (a b : FactStatus) :=
  if a == .established || b == .established then FactStatus.established
  else if a == .negated && b == .negated then .negated else .undetermined
private def necessity61 (key : ObjectId) (known : FactStatus)
    (event : ObjectId) (actor : CnLaw.Objects.ObjectRef) (need action special target : ObjectId) :=
  if event == key && actor == .object ⟨"cn-npcsc"⟩ && need == ⟨"cn.constitution.art61.necessity"⟩ &&
    action == ⟨"cn.constitution.art61.convene"⟩ && special == ⟨"cn.constitution.art61.special"⟩ &&
    target == target61 then known else .undetermined
private def proposal61 (key : ObjectId) (record : Option (Nat × Nat))
    (event : ObjectId) (body : CnLaw.Objects.ObjectRef) (role proposal target : ObjectId) :=
  if event == key && body == .object ⟨"cn-npc"⟩ && role == composition.deputy &&
    proposal == ⟨"cn.constitution.art61.proposal"⟩ && target == target61 then record else none

-- Preserve each independent evidence callback and the source-scoped
-- disjunction. The existing condition compiler, not a hand-written author
-- function, computes the actual condition group.
private def mayConvene61 (event : ObjectId)
    (necessary : ObjectId → CnLaw.Objects.ObjectRef → ObjectId → ObjectId →
      ObjectId → ObjectId → FactStatus)
    (proposed : ObjectId → CnLaw.Objects.ObjectRef → ObjectId → ObjectId →
      ObjectId → Option (Nat × Nat))
    (edition : Edition := .amended2018) : NKind × FactStatus :=
  let result : Option FactStatus := do
    let some q := extraordinary.conveningFrame.queryAt edition | none
    let some occurrence := q.tree.fieldOccurrence? ``extraordinary.proposal | none
    let proposal ← q.tree.predicateFrameAt? ⟨occurrence.1.toList.dropLast⟩
    let facts : NativeRatioCountCase := {
      predicate := some extraordinary.proposal
      role := .nsubj
      domain := .object extraordinary.deputy
      caseKey := event.key
      observe := fun frame criterion => do
        let action ← frame.predicate
        let role ← criterion.domain.value
        let arg ← frame.argumentAt? .nsubj
        let [member] := arg.nominalStructure | none
        let owner ← member.ownerAlong? [.nmod]
        let owner ← owner.reference?
        let (count,total) ← proposed event owner role action extraordinary.meeting
        return { caseKey := event.key, count := count, total := total } }
    let signed : FactStatus ← NativeRatioCountCase.assess facts proposal
    let plan : CompiledCondition (ObjectId → FactStatus) ←
      (q.tree.compileBoundConditions (Facts := ObjectId → FactStatus)).toOption
    let operands ← List.mapM q.tree.conditionObjectAt? plan.inputs
    guard (List.map Prod.snd operands == [extraordinary.necessity, extraordinary.proposal])
    return plan.evaluate (fun object =>
      if object == extraordinary.necessity then
        necessary event extraordinary.committee extraordinary.necessity extraordinary.convene
          extraordinary.special extraordinary.meeting
      else if object == extraordinary.proposal then signed else .undetermined)
  (extraordinary.permissionMode, result.getD .undetermined)

#guard [Edition.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018].all fun edition =>
  mayConvene61 meeting61 (necessity61 meeting61 .negated)
    (proposal61 meeting61 (some (2,10))) edition == (.permission,.established) &&
  mayConvene61 meeting61 (necessity61 meeting61 .negated)
    (proposal61 meeting61 (some (1,10))) edition == (.permission,.negated) &&
  mayConvene61 meeting61 (necessity61 otherMeeting61 .established)
    (proposal61 meeting61 (some (1,10))) edition == (.permission,.undetermined)
#guard stages61.all fun need =>
  [(some (2,10),FactStatus.established),(some (1,10),.negated),(none,.undetermined),
    (some (0,0),.undetermined),(some (11,10),.undetermined)].all fun (record, known) =>
      mayConvene61 meeting61 (necessity61 meeting61 need) (proposal61 meeting61 record) ==
        (.permission,expectedOr61 need known)
#guard [otherMeeting61,amendment64].all fun unrelated =>
  mayConvene61 meeting61 (necessity61 meeting61 .negated) (proposal61 unrelated (some (2,10))) ==
    (.permission,.undetermined) &&
  mayConvene61 unrelated (necessity61 unrelated .negated) (proposal61 unrelated (some (2,10))) ==
    (.permission,.established) &&
  mayConvene61 meeting61 (necessity61 unrelated .established) (proposal61 meeting61 (some (1,10))) ==
    (.permission,.undetermined)

private def candidate61 : ObjectId := ⟨"presidium-a"⟩
#guard stages61.all fun session =>
  [meeting61,otherMeeting61].all fun electedFor =>
    chairing.mayChairAt meeting61 candidate61
      (fun ev body hold target =>
        if ev == meeting61 && body == .object ⟨"cn-npc"⟩ && hold == ⟨"cn.constitution.art61.hold"⟩ &&
          target == target61 then session else .undetermined)
      (fun ev candidate body elect group chair target =>
        if ev == electedFor && candidate == candidate61 && body == .object ⟨"cn-npc"⟩ &&
          elect == ⟨"cn.constitution.art61.elect"⟩ && group == .category ⟨"cn.classification.npc-session-body"⟩ ⟨"prc.npc.session_presidium"⟩ &&
          chair == ⟨"cn.constitution.art61.chair"⟩ && target == target61
        then .established else .undetermined) ==
    (if electedFor == meeting61 then session else session.and .undetermined)


-- Check the rule in the actual 1982 source window, independently of any vote.
#guard Id.run do
  let some binding := extraordinary.retainedBinding .enacted1982 | return false
  let relation := binding.asRelation article61.sourceWindow TemporalValidity.dateClock ObjectRef
  let rows := fun day => relation.history.attributesAt (fun _ _ => true) binding.view.key day
  let [_] := rows 19821204 | return false
  let some query := extraordinary.conveningFrame.queryAt .enacted1982 | return false
  let some occurrence := query.tree.fieldOccurrence? ``extraordinary.proposal | return false
  let some frame := query.tree.predicateFrameAt? ⟨occurrence.1.toList.dropLast⟩ | return false
  let some ratio := frame.ratioCriterionFor? .nsubj none | return false
  return query.hasSelectedProvision && query.reading.source == binding.model.reading.source &&
    ratio.operand.threshold == { num := 1, den := 5, kind := .ge } &&
    ratio.domain.value == some extraordinary.deputy && ratio.base.isNone &&
    ratio.operand.numerator.isSome && ratio.operand.denominator.isSome && ratio.operand.relation.isSome &&
    (rows 19821203).isEmpty && (rows 19880412).isEmpty

CNLAW-END-TESTS -/
