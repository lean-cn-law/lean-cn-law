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

  -- AI 层级原文：句子｜县级以上的地方各级人民代表大会常务委员会由主任、副主任若干人和委员若干人组成，对本级人民代表大会负责并报告工作。
  | S localSeats source "1"
    -- AI 层级原文：名词短语｜县级以上的地方各级人民代表大会常务委员会
    | NOUN
      -- AI 层级原文：名词短语·修饰｜县级以上的
      | NOUN .adjunction
        | NOUN "县级" =>
            use_term localStanding.countyRankTerm as threshold =>
              { explanation := "适用层级下限。" }
        | ADP "以上" =>
            model inclusive := localStanding.inclusive =>
              { explanation := "包含本级。" }
        | PART "的", { explanation := "限制人大范围。", value := .term localStanding.threshold }
      | NOUN "地方各级人民代表大会" =>
          use_term powerOrgans.localCongressTerm =>
            model congress := ordinaryLocal.congress =>
              { explanation := "常委会所属的地方人大。" }
      | NOUN "常务委员会" =>
          use_term localStanding.localCommitteeTerm as committee =>
            { explanation := "非全国人大常委会。" }
    -- AI 层级原文：动词短语｜由主任、副主任若干人和委员若干人组成
    | VERB
      | ADP "由", { explanation := "引出组成。", value := .term localSeats.compose }
      -- AI 层级原文：名词短语｜主任、副主任若干人和委员若干人
      | NOUN
        | NOUN "主任" =>
            model chair : ObjectId := ⟨"cn.office.localCommittee.chair"⟩ =>
              { explanation := "不将若干人前移。" }
        | PUNCT "、"
        -- AI 层级原文：名词短语｜副主任若干人
        | NOUN .conj
          | NOUN "副主任" =>
              model vice : ObjectId := ⟨"cn.office.localCommittee.viceChair"⟩ =>
                { explanation := "数量另有依据。" }
          | NUM "若干人" =>
              model viceCount : Option Nat := none =>
                { explanation := "未明示副主任人数。" }
        | CCONJ "和", { explanation := "并列列出委员。", value := .term localSeats.compose }
        -- AI 层级原文：名词短语｜委员若干人
        | NOUN .conj
          | NOUN "委员" =>
              model ordinary : ObjectId := ⟨"cn.office.localCommittee.member"⟩ =>
                { explanation := "单列委员。" }
          | NUM "若干人" =>
              model memberCount : Option Nat := none =>
                { explanation := "不推定与副主任人数相等。" }
      | VERB "组成" =>
          model compose := offices.compose =>
            { explanation := "只复用组成动作。" }
      , { formalization := fun node =>
          model root_field seats :=
            (localSeats.inclusive, localSeats.threshold, localSeats.congress, localSeats.committee, localSeats.compose,
             localSeats.chair, (localSeats.vice, localSeats.viceCount), (localSeats.ordinary, localSeats.memberCount)) => node }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜对本级人民代表大会负责并报告工作
    | VERB .conj
      -- AI 层级原文：介词短语·修饰｜对本级人民代表大会
      | ADP .adjunction
        | ADP "对", { explanation := "负责和报告共用接收机关。", value := .term localSeats.recipient }
        | NOUN "本级" =>
            model same := executiveHeads.same =>
              { explanation := "限本级人大。" }
        | NOUN "人民代表大会" =>
            model recipient := ordinaryLocal.congress =>
              { explanation := "接受工作报告。" }
      -- AI 层级原文：动词短语｜负责并报告
      | VERB collect duties
        | VERB "负责" =>
            model answerable := accountability.responsibility =>
              { explanation := "与报告分别核对。" }
        | CCONJ "并"
        | VERB "报告" .conj =>
            model report := accountability.report =>
              { explanation := "报告本委员会工作。" }
      | NOUN "工作" =>
          model work := accountability.work =>
            { explanation := "报告对象。" }
      , { formalization := fun node =>
          model root_field performanceAt :=
            (fun (facts : RelationClaims.EvidenceAt CnLaw.TemporalValidity.Day) committee congress matter action =>
              if localSeats.duties.contains action then
                facts.answer action [(⟨"role.actor"⟩, committee), (⟨"role.actorKind"⟩, localSeats.committee),
                  (localSeats.same, congress), (⟨"role.recipientKind"⟩, ObjectId.ofString localSeats.recipient.key),
                  (⟨"role.matter"⟩, matter), (⟨"role.subject"⟩, localSeats.work)]
              else none) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜县级以上的地方各级人民代表大会选举并有权罢免本级人民代表大会常务委员会的组成人员。
  | S localCommitteeElection source "2"
    -- AI 层级原文：名词短语｜县级以上的地方各级人民代表大会
    | NOUN
      -- AI 层级原文：名词短语·修饰｜县级以上的
      | NOUN .adjunction
        | NOUN "县级" =>
            use_term localStanding.countyRankTerm as threshold =>
              { explanation := "适用层级下限。" }
        | ADP "以上" =>
            model inclusive := localStanding.inclusive =>
              { explanation := "包含本级。" }
        | PART "的", { explanation := "限制人大范围。", value := .term localStanding.threshold }
      | NOUN "地方各级人民代表大会" =>
          use_term powerOrgans.localCongressTerm =>
            model congress := ordinaryLocal.congress =>
              { explanation := "常委会所属的地方人大。" }
    -- AI 层级原文：动词短语｜选举并有权罢免本级人民代表大会常务委员会的组成人员
    | VERB
      | VERB "选举" =>
          model elect := executiveHeads.elect =>
            { explanation := "本级人大选举。" }
      | CCONJ "并", { explanation := "并列罢免职权。", value := .term localCommitteeElection.mode }
      | AUX "有权" =>
          model mode := (.power : NKind) =>
            { explanation := "有权不等于已行使。" }
      | VERB "罢免" =>
          model remove := executiveHeads.remove =>
            { explanation := "罢免本级常委会组成人员。" }
      -- AI 层级原文：名词短语｜本级人民代表大会常务委员会的组成人员
      | NOUN
        -- AI 层级原文：名词短语·修饰｜本级人民代表大会常务委员会的
        | NOUN .adjunction
          | NOUN "本级" =>
              model same := executiveHeads.same =>
                { explanation := "不延及下一级。" }
          | NOUN "人民代表大会" =>
              model owner := ordinaryLocal.congress =>
                { explanation := "所属人大。" }
          | NOUN "常务委员会" =>
              use_term localStanding.localCommitteeTerm as committee =>
                { explanation := "所涉常委会。" }
          | PART "的", { explanation := "限定人员归属。", value := .term localCommitteeElection.committee }
        | NOUN "组成人员" =>
            use_term proposal.committeeMemberTerm as members =>
              { explanation := "包括主任和副主任，不限于普通委员。" }
      , { formalization := fun node =>
          model root_field power :=
            (localCommitteeElection.congress, localCommitteeElection.inclusive, localCommitteeElection.threshold,
             localCommitteeElection.elect, localCommitteeElection.mode, localCommitteeElection.remove,
             localCommitteeElection.same, localCommitteeElection.owner, localCommitteeElection.committee,
             localCommitteeElection.members) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜县级以上的地方各级人民代表大会常务委员会的组成人员不得担任国家行政机关、监察机关、审判机关和检察机关的职务。
  | S localIncompatibility source "3"
      ({ conclusion := "本级常委会组成人员不得担任当版所列机关的职务。",
         scopeNote := "只核同一人在同一时点是否兼任，不推定处罚。",
         value := some (congress, inclusive, threshold, committee, members, ban, categories, conflict committee members) })
    -- AI 层级原文：名词短语｜县级以上的地方各级人民代表大会常务委员会的组成人员
    | NOUN
      -- AI 层级原文：名词短语·修饰｜县级以上的
      | NOUN .adjunction
        | NOUN "县级" =>
            use_term localStanding.countyRankTerm as threshold =>
              { explanation := "适用层级下限。" }
        | ADP "以上" =>
            model inclusive := localStanding.inclusive =>
              { explanation := "包含本级。" }
        | PART "的", { explanation := "限制人大范围。", value := .term localStanding.threshold }
      | NOUN "地方各级人民代表大会" =>
          use_term powerOrgans.localCongressTerm =>
            model congress := ordinaryLocal.congress =>
              { explanation := "常委会所属的地方人大。" }
      | NOUN "常务委员会" =>
          use_term localStanding.localCommitteeTerm as committee =>
            { explanation := "非全国人大常委会。" }
      | PART "的", { explanation := "限定组成人员。", value := .term localStanding.committee }
      | NOUN "组成人员" =>
          use_term proposal.committeeMemberTerm as members =>
            { explanation := "所有组成人员。" }
    -- AI 层级原文：动词短语｜不得担任国家行政机关、监察机关、审判机关和检察机关的职务
    | VERB model conflict :=
        (fun (committeeKind memberRole : ObjectId) (facts : RelationClaims.EvidenceAt CnLaw.TemporalValidity.Day) person body kind employer =>
          if categories.contains kind then
            some (facts.answer memberRole [(⟨"role.person"⟩, person), (⟨"role.body"⟩, body),
                (⟨"role.bodyKind"⟩, committeeKind)],
              facts.answer holding [(⟨"role.person"⟩, person),
              (⟨"role.organKind"⟩, ObjectId.ofString kind.key), (⟨"role.employer"⟩, employer),
              (⟨"role.position"⟩, office)])
          else none)
      | AUX "不得" =>
          model ban := (.prohibition : NKind) =>
            { explanation := "不得兼任，不等于已发现兼任。" }
      | VERB "担任" =>
          model holding : ObjectId := ⟨"cn.action.holdOffice"⟩ =>
            { explanation := "需核同一人和同一时点。" }
      -- AI 层级原文：名词短语｜国家行政机关、监察机关、审判机关和检察机关的职务
      | NOUN
        -- AI 层级原文：名词短语·修饰｜国家行政机关、监察机关、审判机关和检察机关的
        | NOUN .adjunction
          -- AI 层级原文：名词短语｜国家行政机关、监察机关、审判机关和检察机关
          | NOUN collect categories
            | NOUN "国家行政机关" =>
                model administration := stateOrganAccountability.administration =>
                  { explanation := "行政机关。" }
            | PUNCT "、"
            | NOUN "监察机关" .conj retained_from .amended2018 =>
                model oversight := stateOrganAccountability.supervisionCommission =>
                  { explanation := "自二〇一八年列入。" }
            | PUNCT "、" retained_from .amended2018
            | NOUN "审判机关" .conj =>
                model court := stateOrganAccountability.court =>
                  { explanation := "审判机关。" }
            | CCONJ "和", { explanation := "所列机关同受任职禁令约束。", value := .term localIncompatibility.holding }
            | NOUN "检察机关" .conj =>
                model prosecution := stateOrganAccountability.procuratorate =>
                  { explanation := "检察机关。" }
          | PART "的" []
        | NOUN "职务" =>
            model office : ObjectId := ⟨"cn.role.office"⟩ =>
              { explanation := "不凭任职以外的联系认定兼任。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.LocalCommitteeComposition

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«103-LocalCommitteeComposition»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Syntax CnLaw.Objects
open CnLaw.Semantics.Constitution.LocalCommitteeComposition
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLawNational.N.Constitution.S001

#guard
  let rows := article103.reviewProjection.sentences
  rows.length == 18 && (rows.map (·.source.provision.edition)).eraseDups.length == 6 &&
    i_222.rules.map (·.kind) == [.other] && i_223.rules.map (·.kind) == [.power] &&
    i_224.rules.map (·.kind) == [.prohibition] &&
    [i_222,i_223,i_224].all fun item => rows.any fun r =>
      String.join (item.rules.map (·.quote)) == String.join r.tree.tokens
#guard localSeats.viceCount.isNone && localSeats.memberCount.isNone &&
  localSeats.vice != localSeats.ordinary &&
  localSeats.duties == [⟨"cn.constitution.art69.responsibility"⟩, ⟨"cn.constitution.art69.report"⟩] &&
  localCommitteeElection.remove == ⟨"cn.action.remove"⟩ && localCommitteeElection.elect == ⟨"cn.action.elect"⟩
#guard
  let dates := [CnLaw.Semantics.Constitution.Edition.enacted1982, .amended1988, .amended1993,
    .amended1999, .amended2004, .amended2018]
  dates.all fun e => (localIncompatibility.modelAt e).any fun m =>
    let (actor, inclusive, rank, committee, _, mode, categories, query) := m.expected
    let oversight := stateOrganAccountability.supervisionCommission
    let scope := ["prc.state_administrative_organ"] ++ (if e == .amended2018 then ["prc.supervision_organ"] else []) ++
      ["prc.people_court","prc.people_procuratorate"]
    let missing := query ⟨20201201, [], [], fun _ _ => true⟩ ⟨"person"⟩ ⟨"body"⟩ oversight ⟨"employer"⟩
    actor.key == "prc.local_people_congress" && inclusive == ⟨"relation.rank.atLeast"⟩ &&
      rank == ⟨"cn.rank.local.county"⟩ && committee == ⟨"cn.organ.localCongress.standingCommittee"⟩ &&
      mode == .prohibition && (categories.map (·.key)) == scope &&
      missing == (if e == .amended2018 then some (none, none) else none)
#guard
  (localIncompatibility.modelAt .amended2018).any fun m =>
    let (_, _, _, _, _, _, _, query) := m.expected
    let p : ObjectId := ⟨"test.member"⟩
    let committee : ObjectId := ⟨"test.body"⟩
    let employer : ObjectId := ⟨"test.employer"⟩
    let member : ObjectId := ⟨"cn.constitution.art72.committeeMember"⟩
    let hold : ObjectId := ⟨"cn.action.holdOffice"⟩
    let row := fun key (roles : List (ObjectId × ObjectId)) =>
      (⟨fun role => roles.lookup role,
        ⟨p, [], [⟨p, key, true, ⟨fun d => d == 20201201⟩, .recorded m.reading.source⟩]⟩⟩ :
         RelationClaims.DatedClaim Nat CnLaw.LawSource.SourceText)
    let records := [row member [(⟨"role.person"⟩, p), (⟨"role.body"⟩, committee),
      (⟨"role.bodyKind"⟩, ⟨"cn.organ.localCongress.standingCommittee"⟩)],
      row hold [(⟨"role.person"⟩, p), (⟨"role.organKind"⟩, ⟨"prc.people_court"⟩),
        (⟨"role.employer"⟩, employer), (⟨"role.position"⟩, ⟨"cn.role.office"⟩)]]
    let check := query ⟨20201201, [⟨member, [m.reading], []⟩, ⟨hold, [m.reading], []⟩], records, fun _ _ => true⟩
    check p committee stateOrganAccountability.court employer == some (some true,some true) &&
      check p employer stateOrganAccountability.court employer == some (none,some true) &&
      check p committee stateOrganAccountability.procuratorate employer == some (some true,none) &&
      check employer committee stateOrganAccountability.court employer == some (none,none)
CNLAW-END-TESTS -/
