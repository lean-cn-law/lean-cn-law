import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-! # 地方人大常委会组成、负责与任职限制 -/
namespace CnLaw.Semantics.Constitution.LocalCommitteeComposition
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel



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
          | VERB "负责" => model answerable := CnLaw.Semantics.Constitution.StandingCommitteeAccountability.accountability.responsibility => { explanation := "与报告分别核对。" }
          | CCONJ "并"
          | VERB .conj
            | VERB "报告" => model report := CnLaw.Semantics.Constitution.StandingCommitteeAccountability.accountability.report => { explanation := "报告本委员会工作。" }
            | NOUN "工作" .obj => model work := CnLaw.Semantics.Constitution.StandingCommitteeAccountability.accountability.work => { explanation := "报告的内容；工作仍是两项职责的共同事项。" }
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
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«063-CongressRemoval»
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«103-LocalCommitteeComposition»
import CnLawNational.N.Constitution.S001.Part002
import CnLaw.Semantics.Constitution.Tests.Semantics.InstitutionEvidence
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«065-StandingCommitteeComposition»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«068-StandingCommitteeLeadership»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«069-StandingCommitteeAccountability»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«072-ProposalRights»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«095-LocalInstitutions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«096-LocalCongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«101-LocalPersonnel»

namespace CheckOrg103
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.Semantics.Constitution
open Tests.InstitutionEvidence LocalCommitteeComposition
open CnLawNational.N.Constitution.S001
private def registry103 := (History.registryFor [StateInstitution.article62,StateInstitution.article63,GeneralPrinciple.article2,GeneralPrinciple.article3,StandingCommitteeComposition.article65,StandingCommitteeLeadership.article68,StandingCommitteeAccountability.article69,ProposalRights.article72,LocalInstitutions.article95,LocalCongressStatus.article96,LocalPersonnel.article101,LocalCommitteeComposition.article103]).toOption
#guard Id.run do
  let some rows := CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article103] article103 | return false
  return rows.length == 18 && (rows.map (·.source.provision.edition)).eraseDups.length == 6 &&
    i_222.rules.map (·.kind) == [.other] && i_223.rules.map (·.kind) == [.power] &&
    i_224.rules.map (·.kind) == [.prohibition] &&
    [i_222,i_223,i_224].all fun item => rows.any fun r =>
      String.join (item.rules.map (·.quote)) == r.source.quotation

private def seats103 (e : Edition) : Option Bool := do
  let db ← registry103
  let s ← (db.atEdition (article103.key `localSeats) e).toOption
  let compose ← loc s `localSeats.compose
  let subject ← compose.conditionSubject.toOption
  let owner ← qualifier subject .nmod
  let rank ← qualifier owner .nmod
  let host ← compose.parent?
  let (_,group) ← (← host.role .obl).adposition .obl
  let [chair,vice,ordinary] := pieces group | none
  return idAt subject == some ⟨"cn.organ.localCongress.standingCommittee"⟩ &&
    refAt owner == some (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_congress"⟩ : ObjectRef) && idAt rank == some ⟨"cn.rank.local.county"⟩ &&
    idAt (← qualifier rank .nmod) == some ⟨"relation.rank.atLeast"⟩ &&
    idAt compose == some ⟨"cn.constitution.art65.compose"⟩ && (host.role .obj).isNone &&
    (pieces group).mapM idAt == some [⟨"cn.office.localCommittee.chair"⟩,
      ⟨"cn.office.localCommittee.viceChair"⟩,⟨"cn.office.localCommittee.member"⟩] &&
    (chair.role .nummod).isNone && several vice && several ordinary && vice.id != ordinary.id

#guard History.supportedEditions.all fun e => seats103 e == some true
private def duties103? (edition : CnLaw.Semantics.Constitution.Edition) :
    Option (ObjectId × ObjectRef × ObjectId × ObjectId × List ObjectId) := do

  let db ← registry103
  let s ← (db.atEdition (article103.key `localSeats) edition).toOption
  let a ← (← loc s `localSeats.answerable).activity.toOption
  let p ← (← loc s `localSeats.report).predication.toOption
  let [shared] := a.distributed | none
  let (_,recipient) ← shared.adposition .obl
  guard (a.predicate.id != p.predicate.id && a.modal.modality == some .duty &&
    p.modality == some .duty && a.subject.id == p.subject.id &&
    p.distributed.map (·.id) == [shared.id] && ((← a.predicate.parent?).role .obj).isNone)
  return (← idAt a.subject,← refAt recipient,← idAt (← qualifier recipient .nmod),
    ← idAt p.object,[← idAt a.predicate,← idAt p.predicate])
#guard History.supportedEditions.all fun e =>
  duties103? e == some (⟨"cn.organ.localCongress.standingCommittee"⟩,(.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_congress"⟩ : ObjectRef),⟨"cn.relation.sameLevel"⟩,
    ⟨"cn.constitution.art68.committeeWork"⟩,[⟨"cn.constitution.art69.responsibility"⟩,⟨"cn.constitution.art69.report"⟩])
#guard seats103 .amended2018 == some true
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
  performance103 .amended2018 facts ⟨"committee"⟩ ⟨"congress"⟩ ⟨"matter"⟩ ⟨"cn.constitution.art69.report"⟩ == none &&
  performance103 .amended2018 facts ⟨"committee"⟩ ⟨"congress"⟩ ⟨"matter"⟩ ⟨"cn.constitution.art65.compose"⟩ == none

private def electionGeometry103 (edition : CnLaw.Semantics.Constitution.Edition) :
    Option (ObjectRef × ObjectId × ObjectId × ObjectId × NKind × ObjectId × ObjectId × ObjectRef × ObjectId × ObjectId) := do

  let db ← registry103
  let s ← (db.atEdition (article103.key `localCommitteeElection) edition).toOption
  let election ← (← loc s `localCommitteeElection.elect).predication.toOption
  let removal ← (← loc s `localCommitteeElection.remove).predication.toOption
  guard (election.predicate.id != removal.predicate.id && election.modality.isNone &&
    election.subject.id == removal.subject.id && election.object.id == removal.object.id)
  let rank ← qualifier election.subject .nmod
  let committee ← qualifier election.object .nmod
  let owner ← qualifier committee .nmod
  return (← refAt election.subject,← idAt (← qualifier rank .nmod),← idAt rank,
    ← idAt election.predicate,← removal.modality,← idAt removal.predicate,← idAt (← qualifier owner .nmod),
    ← refAt owner,← idAt committee,← idAt election.object)

#guard History.supportedEditions.all fun e =>
  electionGeometry103 e == some ((.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_congress"⟩ : ObjectRef),⟨"relation.rank.atLeast"⟩,⟨"cn.rank.local.county"⟩,
    ⟨"cn.action.elect"⟩,.power,⟨"cn.action.remove"⟩,⟨"cn.relation.sameLevel"⟩,(.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_congress"⟩ : ObjectRef),
    ⟨"cn.organ.localCongress.standingCommittee"⟩,⟨"cn.constitution.art72.committeeMember"⟩)
private def incompatibilityGeometry103 (edition : CnLaw.Semantics.Constitution.Edition) :
    Option (ObjectRef × ObjectId × ObjectId × ObjectId × ObjectId × NKind × List ObjectRef × ObjectId × ObjectId) := do

  let db ← registry103
  let s ← (db.atEdition (article103.key `localIncompatibility) edition).toOption
  let f ← (← loc s `localIncompatibility.holding).predication.toOption
  let body ← qualifier f.subject .nmod
  let owner ← qualifier body .nmod
  let rank ← qualifier owner .nmod
  let [listed,particle] ← (← qualifier f.object .nmod).children | none
  guard (particle.node.row.grammar.category == .lex .PART)
  let categories ← (← listed.coordination).members.mapM refAt
  return (← refAt owner,← idAt (← qualifier rank .nmod),← idAt rank,← idAt body,
    ← idAt f.subject,← f.modality,categories,← idAt f.predicate,← idAt f.object)

private def at103 : Option LegalModel.ConceptReading := do
  let db ← registry103
  return stated (← (db.atEdition (article103.key `localIncompatibility) .amended2018).toOption)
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
    let oversight := (ObjectRef.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.supervision_organ"⟩)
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
  at103.any fun reading =>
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
    checkAt ⟨"other.system"⟩ 20201201 p committee (ObjectRef.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.people_court"⟩) employer == some (some true, none) &&
    checkAt ⟨"cn.classification.state-organ"⟩ 20201202 p committee (ObjectRef.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.people_court"⟩) employer == some (none, none) &&
    check p committee (.category ⟨"other.system"⟩ ⟨"prc.people_court"⟩) employer == none &&
  check p committee (ObjectRef.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.people_court"⟩) employer == some (some true,some true) &&
      check p employer (ObjectRef.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.people_court"⟩) employer == some (none,some true) &&
      check p committee (ObjectRef.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.people_procuratorate"⟩) employer == some (some true,none) &&
      check employer committee (ObjectRef.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.people_court"⟩) employer == some (none,none)
end CheckOrg103
CNLAW-END-TESTS -/
