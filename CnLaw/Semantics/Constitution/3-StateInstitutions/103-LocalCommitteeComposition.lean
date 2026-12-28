import CnLaw.Semantics.Constitution.«3-StateInstitutions».«072-ProposalRights»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«095-LocalInstitutions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«096-LocalCongressStatus»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«065-StandingCommitteeComposition»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«069-StandingCommitteeAccountability»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«101-LocalPersonnel»

/-! # 地方人大常委会组成、负责与任职限制 -/
namespace CnLaw.Semantics.Constitution.LocalCommitteeComposition
open CnLaw CnLaw.Syntax CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.EthnicRelations
open CnLaw.Semantics.Constitution.StateInstitution
open CnLaw.Semantics.Constitution.LocalInstitutions
open CnLaw.Semantics.Constitution.LocalCongressStatus

open CnLaw.Semantics.Constitution.StandingCommitteeComposition
open CnLaw.Semantics.Constitution.StandingCommitteeAccountability
open CnLaw.Semantics.Constitution.LocalPersonnel

open CnLaw.Semantics.Constitution.ProposalRights

formalized_article article103
  retained_from .enacted1982
  source 103
  where

  | S localSeats source "1"
    -- AI 层级原文：句子｜县级以上的地方各级人民代表大会常务委员会由主任、副主任若干人和委员若干人组成，对本级人民代表大会负责并报告工作。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜县级以上的地方各级人民代表大会常务委员会
      | NOUN .nmod
        | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜县级以上的
          | NOUN "县级" => use_term localStanding.countyRankTerm as threshold => { explanation := "适用层级下限。" }
          | ADP "以上" .nmod => model inclusive := localStanding.inclusive => { explanation := "包含本级。" }
          | PART "的" .case, { explanation := "限制人大范围。", value := .term localStanding.threshold }
        | NOUN "地方各级人民代表大会" =>
            use_term powerOrgans.localCongressTerm as congress =>
              { explanation := "常委会所属的地方人大。" }
      | NOUN "常务委员会" =>
          use_term localStanding.localCommitteeTerm as committee =>
            { explanation := "非全国人大常委会。" }
    | VERB as committeePredicates
      | VERB  -- AI 层级原文：动词短语｜由主任、副主任若干人和委员若干人组成
        | ADP .adjunction .obl
          | ADP "由", { explanation := "引出组成。" }
          | NOUN .obl  -- AI 层级原文：名词短语｜主任、副主任若干人和委员若干人
            | NOUN "主任" =>
                model chair : ObjectId := ⟨"cn.office.localCommittee.chair"⟩ =>
                  { explanation := "不将若干人前移。" }
            | PUNCT "、"
            | NOUN .conj  -- AI 层级原文：名词短语｜副主任若干人
              | NOUN "副主任" =>
                  model vice : ObjectId := ⟨"cn.office.localCommittee.viceChair"⟩ =>
                    { explanation := "数量另有依据。" }
              | NOUN .nummod
                | NUM "若干" .nummod =>
                    model viceCount : CnLaw.Semantics.ComparisonConditions.IndefiniteCardinality := .unspecified =>
                      { explanation := "未明示副主任人数。" }
                | NOUN "人" =>
                    model viceUnit : CnLaw.Semantics.ComparisonConditions.Unit := .count =>
                      { explanation := "以人员计。" }
            | CCONJ "和", { explanation := "并列列出委员。" }
            | NOUN .conj  -- AI 层级原文：名词短语｜委员若干人
              | NOUN "委员" =>
                  model ordinary : ObjectId := ⟨"cn.office.localCommittee.member"⟩ =>
                    { explanation := "单列委员。" }
              | NOUN .nummod
                | NUM "若干" .nummod =>
                    model memberCount : CnLaw.Semantics.ComparisonConditions.IndefiniteCardinality := .unspecified =>
                      { explanation := "不推定与副主任人数相等。" }
                | NOUN "人" =>
                    model memberUnit : CnLaw.Semantics.ComparisonConditions.Unit := .count =>
                      { explanation := "以人员计。" }
        | VERB "组成" => model compose := offices.compose => { explanation := "只复用组成动作。" }
      | PUNCT "，"
      | VERB .conj as duties model dutyKind : NKind := .duty  -- AI 层级原文：动词短语｜对本级人民代表大会负责并报告工作
        | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜对本级人民代表大会
          , { description := "同一受领机关分配至两项义务。", adjunctDistribution := .distributive }
          | ADP "对", { explanation := "负责和报告共用接收机关。" }
          | NOUN .obl
            | NOUN "本级" .nmod => model same := executiveHeads.same => { explanation := "限本级人大。" }
            | NOUN "人民代表大会" => model recipient := ordinaryLocal.congress => { explanation := "接受工作报告。" }
        | VERB  -- AI 层级原文：动词短语｜负责并报告工作
          | VERB "负责" => model answerable := accountability.responsibility => { explanation := "与报告分别核对。" }
          | CCONJ "并"
          | VERB .conj
            | VERB "报告" => model report := accountability.report => { explanation := "报告本委员会工作。" }
            | NOUN "工作" .obj => model work := accountability.work => { explanation := "报告的内容；工作仍是两项职责的共同事项。" }
    | PUNCT "。"

  | S localCommitteeElection source "2"
    -- AI 层级原文：句子｜县级以上的地方各级人民代表大会选举并有权罢免本级人民代表大会常务委员会的组成人员。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜县级以上的地方各级人民代表大会
      | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜县级以上的
        | NOUN "县级" => use_term localStanding.countyRankTerm as threshold => { explanation := "适用层级下限。" }
        | ADP "以上" .nmod => model inclusive := localStanding.inclusive => { explanation := "包含本级。" }
        | PART "的", { explanation := "限制人大范围。", value := .term localStanding.threshold }
      | NOUN "地方各级人民代表大会" =>
          use_term powerOrgans.localCongressTerm as congress =>
            { explanation := "常委会所属的地方人大。" }
    | VERB as electionFrames  -- AI 层级原文：动词短语｜选举并有权罢免本级人民代表大会常务委员会的组成人员
      | VERB
        | VERB "选举" => model elect := executiveHeads.elect => { explanation := "本级人大选举。" }
        | CCONJ "并", { explanation := "并列罢免职权。" }
        | VERB .conj
          | AUX "有权" .aux => model mode := (.power : NKind) => { explanation := "有权不等于已行使。" }
          | VERB "罢免" => model remove := executiveHeads.remove => { explanation := "罢免本级常委会组成人员。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜本级人民代表大会常务委员会的组成人员
        | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜本级人民代表大会常务委员会的
          | NOUN .nmod
            | NOUN "本级" .nmod => model same := executiveHeads.same => { explanation := "不延及下一级。" }
            | NOUN "人民代表大会" => model owner := ordinaryLocal.congress => { explanation := "所属人大。" }
          | NOUN "常务委员会" =>
              use_term localStanding.localCommitteeTerm as committee =>
                { explanation := "所涉常委会。" }
          | PART "的", { explanation := "限定人员归属。" }
        | NOUN "组成人员" =>
            use_term proposal.committeeMemberTerm as members =>
              { explanation := "包括主任和副主任，不限于普通委员。" }
    | PUNCT "。"

  | S localIncompatibility source "3"
    -- AI 层级原文：句子｜县级以上的地方各级人民代表大会常务委员会的组成人员不得担任国家行政机关、审判机关和检察机关的职务。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜县级以上的地方各级人民代表大会常务委员会的组成人员
      | NOUN .adjunction .nmod
        | NOUN .nmod
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜县级以上的
            | NOUN "县级" => use_term localStanding.countyRankTerm as threshold => { explanation := "适用层级下限。" }
            | ADP "以上" .nmod => model inclusive := localStanding.inclusive => { explanation := "包含本级。" }
            | PART "的" .case, { explanation := "限制人大范围。" }
          | NOUN "地方各级人民代表大会" =>
              use_term powerOrgans.localCongressTerm as congress =>
                { explanation := "常委会所属的地方人大。" }
        | NOUN "常务委员会" =>
            use_term localStanding.localCommitteeTerm as committee =>
              { explanation := "非全国人大常委会。" }
        | PART "的" .case, { explanation := "限定组成人员。" }
      | NOUN "组成人员" => use_term proposal.committeeMemberTerm as members => { explanation := "所有组成人员。" }
    | VERB as prohibitionFrame  -- AI 层级原文：动词短语｜不得担任国家行政机关、审判机关和检察机关的职务
      | AUX "不得" .aux => model ban := (.prohibition : NKind) => { explanation := "不得兼任，不等于已发现兼任。" }
      | VERB "担任" =>
          model holding : ObjectId := ⟨"cn.action.holdOffice"⟩ =>
            { explanation := "需核同一人和同一时点。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜国家行政机关、审判机关和检察机关的职务
        | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜国家行政机关、审判机关和检察机关的
          | NOUN  -- AI 层级原文：名词短语｜国家行政机关、审判机关和检察机关
            | NOUN "国家行政机关" =>
                model administration := stateOrganAccountability.administration =>
                  { explanation := "行政机关。" }
            | PUNCT "、"
            | NOUN "监察机关" .conj retained_from .amended2018 =>
                model oversight := stateOrganAccountability.supervisionCommission =>
                  { explanation := "自二〇一八年列入。" }
            | PUNCT "、" retained_from .amended2018
            | NOUN "审判机关" .conj => model court := stateOrganAccountability.court => { explanation := "审判机关。" }
            | CCONJ "和", { explanation := "所列机关同受任职禁令约束。" }
            | NOUN "检察机关" .conj =>
                model prosecution := stateOrganAccountability.procuratorate =>
                  { explanation := "检察机关。" }
          | PART "的"
        | NOUN "职务" =>
            model office : ObjectId := ⟨"cn.role.office"⟩ =>
              { explanation := "不凭任职以外的联系认定兼任。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.LocalCommitteeComposition

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Query.SourceQueries.GroupedNominalCases
import CnLaw.Kernel.Syntax.Query.SourceQueries.Measures
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«103-LocalCommitteeComposition»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Syntax CnLaw.Objects
open CnLaw.Semantics.Constitution.LocalCommitteeComposition
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLawNational.N.Constitution.S001

#guard
  let rows := article103.reviewProjection.get.sentences
  rows.length == 18 && (rows.map (·.source.provision.edition)).eraseDups.length == 6 &&
    i_222.rules.map (·.kind) == [.other] && i_223.rules.map (·.kind) == [.power] &&
    i_224.rules.map (·.kind) == [.prohibition] &&
    [i_222,i_223,i_224].all fun item => rows.any fun r =>
      String.join (item.rules.map (·.quote)) == String.join r.tree.tokens
private def seatGeometry103? (edition : CnLaw.Semantics.Constitution.Edition) :
    Option (List SourceNominalMember) := do
  let [source] := (article103.nativeSourcesAt edition).filter
    (·.reading.source.provision.paragraph == "1") | none
  let frame ← source.nativeFrameFor? ``localSeats.compose
  let subject ← frame.argumentAt? .nsubj
  let [committee] := subject.nominalStructure | none
  guard (committee.headBinding.any (·.value == some localSeats.committee) &&
    (committee.ownerAlong? [.nmod]).bind SourceBinding.reference? == some localSeats.congress &&
    (committee.ownerAlong? [.nmod,.nmod]).bind (·.value) == some localSeats.threshold &&
    (committee.ownerAlong? [.nmod,.nmod,.nmod]).bind (·.value) == some localSeats.inclusive &&
    frame.predicate == some localSeats.compose && (frame.argumentAt? .obj).isNone)
  let argument ← frame.argumentAt? .obl
  return argument.nominalStructure

private def indefinite103 (member : SourceNominalMember) : Bool :=
  (member.indefiniteMeasures?).any fun measures =>
    match measures with
    | [measure] => measure.amount.value == .unspecified && measure.unit.value == .count &&
        measure.amount.source != measure.unit.source && member.exactMeasures?.isNone
    | _ => false
#guard [CnLaw.Semantics.Constitution.Edition.enacted1982,.amended1988,.amended1993,.amended1999,
    .amended2004,.amended2018].all fun edition =>
  (seatGeometry103? edition).any fun members =>
    match members with
    | [chair,vice,ordinary] =>
      members.map (fun m => m.headBinding.bind (·.value)) ==
        [some localSeats.chair,some localSeats.vice,some localSeats.ordinary] &&
      chair.exactMeasures? == some [] && chair.indefiniteMeasures? == some [] &&
      indefinite103 vice && indefinite103 ordinary && vice.headSource != ordinary.headSource
    | _ => false
private def duties103? (edition : CnLaw.Semantics.Constitution.Edition) :
    Option (ObjectId × ObjectRef × ObjectId × ObjectId × List ObjectId) := do
  let [source] := (article103.nativeSourcesAt edition).filter
    (·.reading.source.provision.paragraph == "1") | none
  let responsibility ← source.nativeFrameFor? ``localSeats.answerable
  let report ← source.nativeFrameFor? ``localSeats.report
  guard (responsibility.headSource != report.headSource &&
    (responsibility.scopedModalities.map (·.value)).eraseDups == [.duty] &&
    (report.scopedModalities.map (·.value)).eraseDups == [.duty])
  let subject ← responsibility.argumentAt? .nsubj
  let recipient ← responsibility.argumentAt? .obl
  let object ← report.argumentAt? .obj
  guard (report.argumentAt? .nsubj == some subject &&
    report.argumentAt? .obl == some recipient && (responsibility.argumentAt? .obj).isNone)
  let [actor] := subject.bindings | none
  let [nominal] := recipient.nominalStructure | none
  let [work] := object.bindings | none
  let receiver ← nominal.headBinding.bind SourceBinding.reference?
  let same ← (nominal.ownerAlong? [.nmod]).bind (·.value)
  return (← actor.value,receiver,same,← work.value,[← responsibility.predicate,← report.predicate])
#guard [CnLaw.Semantics.Constitution.Edition.enacted1982,.amended1988,.amended1993,.amended1999,
    .amended2004,.amended2018].all fun edition =>
  duties103? edition == some (localSeats.committee,localSeats.recipient,localSeats.same,localSeats.work,
    [⟨"cn.constitution.art69.responsibility"⟩, ⟨"cn.constitution.art69.report"⟩])
#guard localSeats.vice != localSeats.ordinary &&
  localCommitteeElection.remove == ⟨"cn.action.remove"⟩ && localCommitteeElection.elect == ⟨"cn.action.elect"⟩
private def performance103 (edition : CnLaw.Semantics.Constitution.Edition)
    (facts : RelationClaims.EvidenceAt CnLaw.TemporalValidity.Day)
    (committee congress matter action : ObjectId) : Option Bool := do
  let (actor,recipient,same,work,duties) ← duties103? edition
  let .category sys cat := recipient | none
  guard (duties.contains action)
  facts.answer action [(⟨"role.actor"⟩,committee),(⟨"role.actorKind"⟩,actor),
    (same,congress),(⟨"role.recipientSystem"⟩,sys),(⟨"role.recipientKind"⟩,cat),
    (⟨"role.matter"⟩,matter),(⟨"role.subject"⟩,work)]
#guard
  let facts : RelationClaims.EvidenceAt CnLaw.TemporalValidity.Day := ⟨20201201, [], [], fun _ _ => true⟩
  performance103 .amended2018 facts ⟨"committee"⟩ ⟨"congress"⟩ ⟨"matter"⟩ localSeats.report == none &&
  performance103 .amended2018 facts ⟨"committee"⟩ ⟨"congress"⟩ ⟨"matter"⟩ localSeats.compose == none

private def electionGeometry103 (edition : CnLaw.Semantics.Constitution.Edition) :
    Option (ObjectRef × ObjectId × ObjectId × ObjectId × NKind × ObjectId × ObjectId × ObjectRef × ObjectId × ObjectId) := do
  let [source] := (article103.nativeSourcesAt edition).filter
    (·.reading.source.provision.paragraph == "2") | none
  let election ← source.nativeFrameFor? ``localCommitteeElection.elect
  let removal ← source.nativeFrameFor? ``localCommitteeElection.remove
  guard (election.headSource != removal.headSource && election.modality?.isNone)
  let subject ← election.argumentAt? .nsubj
  let removalSubject ← removal.argumentAt? .nsubj
  let argument ← election.argumentAt? .obj
  let removalArgument ← removal.argumentAt? .obj
  guard (subject == removalSubject && argument == removalArgument)
  let [actor] := subject.nominalStructure | none
  let [target] := argument.nominalStructure | none
  let body ← actor.headBinding.bind SourceBinding.reference?
  let rank ← (actor.ownerAlong? [.nmod]).bind (·.value)
  let inclusive ← (actor.ownerAlong? [.nmod,.nmod]).bind (·.value)
  let committee ← (target.ownerAlong? [.nmod]).bind (·.value)
  let owner ← (target.ownerAlong? [.nmod,.nmod]).bind SourceBinding.reference?
  let same ← (target.ownerAlong? [.nmod,.nmod,.nmod]).bind (·.value)
  let member ← target.headBinding.bind (·.value)
  return (body,inclusive,rank,← election.predicate,← removal.modality?,← removal.predicate,same,owner,committee,member)

#guard [CnLaw.Semantics.Constitution.Edition.enacted1982,.amended1988,.amended1993,.amended1999,
    .amended2004,.amended2018].all fun edition =>
  electionGeometry103 edition == some
    (powerOrgans.localCongress,localCommitteeElection.inclusive,localCommitteeElection.threshold,
      localCommitteeElection.elect,.power,localCommitteeElection.remove,localCommitteeElection.same,
      localCommitteeElection.owner,localCommitteeElection.committee,localCommitteeElection.members)

private def incompatibilityGeometry103 (edition : CnLaw.Semantics.Constitution.Edition) :
    Option (ObjectRef × ObjectId × ObjectId × ObjectId × ObjectId × NKind × List ObjectRef × ObjectId × ObjectId) := do
  let [source] := (article103.nativeSourcesAt edition).filter
    (·.reading.source.provision.paragraph == "3") | none
  let some [frame] := source.predicateFrames? | none
  let modality ← frame.modality?
  let subject ← frame.argumentAt? .nsubj
  let [member] := subject.nominalStructure | none
  let members ← member.headBinding.bind (·.value)
  let committee ← (member.ownerAlong? [.nmod]).bind (·.value)
  let congress ← (member.ownerAlong? [.nmod,.nmod]).bind SourceBinding.reference?
  let rank ← (member.ownerAlong? [.nmod,.nmod,.nmod]).bind (·.value)
  let inclusive ← (member.ownerAlong? [.nmod,.nmod,.nmod,.nmod]).bind (·.value)
  let act ← frame.predicate
  let object ← frame.argumentAt? .obj
  let [position] := object.nominalStructure | none
  let head ← position.headBinding
  let office ← head.value
  let owners ← (position.ownersAtChecked head .nmod).toOption
  let categories ← owners.mapM SourceBinding.reference?
  return (congress,inclusive,rank,committee,members,modality,categories,act,office)

private def conflict103 (edition : CnLaw.Semantics.Constitution.Edition)
    (facts : RelationClaims.EvidenceAt CnLaw.TemporalValidity.Day)
    (person body : ObjectId) (kind : ObjectRef) (employer : ObjectId) :
    Option (Option Bool × Option Bool) := do
  let (_,_,_,committee,memberRole,mode,categories,holding,office) ← incompatibilityGeometry103 edition
  guard (mode == .prohibition && categories.contains kind)
  let .category system category := kind | none
  return (facts.answer memberRole [(⟨"role.person"⟩,person),(⟨"role.body"⟩,body),
      (⟨"role.bodyKind"⟩,committee)],
    facts.answer holding [(⟨"role.person"⟩,person),(⟨"role.organSystem"⟩,system),
      (⟨"role.organKind"⟩,category),(⟨"role.employer"⟩,employer),(⟨"role.position"⟩,office)])

#guard
  let dates := [CnLaw.Semantics.Constitution.Edition.enacted1982, .amended1988, .amended1993,
    .amended1999, .amended2004, .amended2018]
  dates.all fun e => (incompatibilityGeometry103 e).any fun (actor,inclusive,rank,committee,_,mode,categories,holding,office) =>
    let oversight := stateOrganAccountability.supervisionCommission
    let scope := ["prc.state_administrative_organ"] ++ (if e == .amended2018 then ["prc.supervision_organ"] else []) ++
      ["prc.people_court","prc.people_procuratorate"]
    let missing := conflict103 e ⟨20201201, [], [], fun _ _ => true⟩ ⟨"person"⟩ ⟨"body"⟩ oversight ⟨"employer"⟩
    actor == .category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_congress"⟩ &&
      inclusive == ⟨"relation.rank.atLeast"⟩ && rank == ⟨"cn.rank.local.county"⟩ &&
      committee == ⟨"cn.organ.localCongress.standingCommittee"⟩ &&
      mode == .prohibition && categories == scope.map (fun key => ObjectRef.category ⟨"cn.classification.state-organ"⟩ ⟨key⟩) &&
      holding == ⟨"cn.action.holdOffice"⟩ && office == ⟨"cn.role.office"⟩ &&
      missing == (if e == .amended2018 then some (none,none) else none)
#guard
  (localIncompatibility.retainedSource.readingAt .amended2018).any fun reading =>
    let query := conflict103 .amended2018
    let p : ObjectId := ⟨"test.member"⟩
    let committee : ObjectId := ⟨"test.body"⟩
    let employer : ObjectId := ⟨"test.employer"⟩
    let member : ObjectId := ⟨"cn.constitution.art72.committeeMember"⟩
    let hold : ObjectId := ⟨"cn.action.holdOffice"⟩
    let row := fun key (roles : List (ObjectId × ObjectId)) =>
      (⟨fun role => roles.lookup role,
        ⟨p, [], [⟨p, key, true, ⟨fun d => d == 20201201⟩, .recorded reading.source⟩]⟩⟩ :
         RelationClaims.DatedClaim Nat CnLaw.LawSource.SourceText)
    let records := fun system => [row member [(⟨"role.person"⟩, p), (⟨"role.body"⟩, committee),
      (⟨"role.bodyKind"⟩, ⟨"cn.organ.localCongress.standingCommittee"⟩)],
      row hold [(⟨"role.person"⟩, p), (⟨"role.organSystem"⟩, system), (⟨"role.organKind"⟩, ⟨"prc.people_court"⟩),
        (⟨"role.employer"⟩, employer), (⟨"role.position"⟩, ⟨"cn.role.office"⟩)]]
    let checkAt := fun system day => query ⟨day, [⟨member, [reading], []⟩, ⟨hold, [reading], []⟩], records system, fun _ _ => true⟩
    let check := checkAt ⟨"cn.classification.state-organ"⟩ 20201201
    checkAt ⟨"other.system"⟩ 20201201 p committee stateOrganAccountability.court employer == some (some true, none) &&
    checkAt ⟨"cn.classification.state-organ"⟩ 20201202 p committee stateOrganAccountability.court employer == some (none, none) &&
    check p committee (.category ⟨"other.system"⟩ ⟨"prc.people_court"⟩) employer == none &&
  check p committee stateOrganAccountability.court employer == some (some true,some true) &&
      check p employer stateOrganAccountability.court employer == some (none,some true) &&
      check p committee stateOrganAccountability.procuratorate employer == some (some true,none) &&
      check employer committee stateOrganAccountability.court employer == some (none,none)
CNLAW-END-TESTS -/
