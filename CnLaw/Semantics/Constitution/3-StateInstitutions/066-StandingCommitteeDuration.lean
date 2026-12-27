import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«065-StandingCommitteeComposition»

/-!
# 全国人大常委会任期与连续任职限制

任期等长、履职延续、个人连续任职届数须分别核对。届期届满本身不能作为
下届全国人大已经选出新常委会的证据。
-/
namespace CnLaw.Semantics.Constitution.StandingCommitteeDuration

open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution.StandingCommitteeComposition (offices)

formalized_article article66
  retained_from .enacted1982
  where
  | S duration source 66 "1"
    -- AI 层级原文：句子｜全国人民代表大会常务委员会每届任期同全国人民代表大会每届任期相同，它行使职权到下届全国人民代表大会选出新的常务委员会为止。
    | VERB  -- AI 层级原文：动词短语｜全国人民代表大会常务委员会每届任期同全国人民代表大会每届任期相同
      | NOUN  -- AI 层级原文：名词短语｜全国人民代表大会常务委员会每届任期
        | PROPN "全国人民代表大会常务委员会" => use_term standing.npcscTerm as committee =>
            { explanation := "第五十七条所指常委会。" }
        | DET "每届", { explanation := "逐届配对比较。", value := .term duration.equalDuration }
        | NOUN "任期", { explanation := "常委会当届的任期长度。", value := .term duration.equalDuration }
      | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜同全国人民代表大会每届任期
        | ADP "同"
        | NOUN  -- AI 层级原文：名词短语｜全国人民代表大会每届任期
          | PROPN "全国人民代表大会" => use_term powerOrgans.npcTerm as congress =>
              { explanation := "对应的同届全国人大。" }
          | DET "每届", { explanation := "与常委会同一届次比较。", value := .term duration.equalDuration }
          | NOUN "任期", { explanation := "全国人大对应届次的任期长度。", value := .term duration.equalDuration }
      | ADJ "相同" =>
          model equalDuration := NumericComparison.eq.test =>
            { explanation := "用同一口径核对两届任期长度的相等关系。" }
    | PUNCT "，"
    | VERB  -- AI 层级原文：动词短语｜它行使职权到下届全国人民代表大会选出新的常务委员会为止
      | PRON "它" .nsubj => model outgoingCommittee := duration.committee =>
          { explanation := "回指本届常委会，不回指后文新一届常委会。" }
      | VERB "行使", { explanation := "本届常委会继续履职，截止条件另核。", value := .term duration.continuesAt }
      | NOUN "职权", { explanation := "延续的是现有职权范围。", value := .term duration.continuesAt }
      | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜到下届全国人民代表大会选出新的常务委员会为止
        | ADP "到"
        | VERB  -- AI 层级原文：动词短语｜下届全国人民代表大会选出新的常务委员会
          | NOUN  -- AI 层级原文：名词短语｜下届全国人民代表大会
            | ADJ "下届",
              { explanation := "选举机关是下届全国人大，须核对应届次。", value := .term duration.continuesAt }
            | PROPN "全国人民代表大会" => use_term powerOrgans.npcTerm as successorElector =>
                { explanation := "选出新常委会的机关。" }
          | VERB "选出" =>
              model completion := FactStatus.not =>
                { explanation := "选出新常委会时原常委会的履职延续结束；缺证时继续待定。" }
          | NOUN  -- AI 层级原文：名词短语｜新的常务委员会
            | ADJ .adjunction  -- AI 层级原文：形容词短语·修饰｜新的
              | ADJ "新",
                { explanation := "新、旧常委会属同一制度机关的不同届次。", value := .term duration.continuesAt }
              | PART "的"
            | NOUN "常务委员会" => use_term standing.npcscTerm as electedBody =>
                { explanation := "这一选举的目标是新一届全国人大常委会。" }
        | PART "为止"
      , { formalization := fun node =>
          model continuesAt :
              (ObjectId → ObjectId → ObjectId → ObjectId →
                (ObjectId → ObjectId → ObjectId → CnLaw.Objects.ObjectRef → ObjectId → CnLaw.Objects.ObjectRef → FactStatus) →
                FactStatus) :=
            (fun event outgoing incomingCongress incomingCommittee observed =>
              if outgoing == incomingCommittee then .undetermined
              else duration.completion
                (observed event outgoing incomingCongress duration.successorElector
                  incomingCommittee duration.electedBody)) => node }
    | PUNCT "。"
  | S consecutiveTenure source 66 "2"  -- AI 层级原文：句子｜委员长、副委员长连续任职不得超过两届。
    | NOUN as chairOffices  -- AI 层级原文：名词短语｜委员长、副委员长
      | NOUN "委员长" => use_term offices.chairTerm as chair => { explanation := "常委会委员长适用连续任职限制。" }
      | PUNCT "、"
      | NOUN "副委员长" .conj =>
          use_term offices.viceChairTerm as viceChair =>
            { explanation := "同一连续任职限制也适用于常委会副委员长。" }
    | VERB  -- AI 层级原文：动词短语｜连续任职不得超过两届
      | VERB .adjunction  -- AI 层级原文：动词短语·修饰｜连续任职
        | ADJ "连续",
          { explanation := "须统计连续届数；累计但不连续的届数不能代入。", value := .term consecutiveTenure.withinLimitAt }
        | VERB "任职",
          { explanation := "核查实际任职，并限定到被查询的人和职务。", value := .term consecutiveTenure.withinLimitAt }
      | AUX "不得" =>
          model prohibition : NKind := .prohibition =>
            { explanation := "有超过法定届数的禁止。" }
      | VERB "超过" =>
          model exceeds : (Nat → Nat → Bool) := (NumericComparison.gt (upper := true) (equality := true)).test =>
            { explanation := "恰为两届不超过上限。" }
      | NUM "两" => model limit : Nat := 2 => { explanation := "连续任职上限为两届。" }
      | NOUN "届", { explanation := "计量的是连续任职届数。", value := .term consecutiveTenure.limit }
      , { formalization := fun node =>
          model withinLimitAt :
              (ObjectId → ObjectId → (ObjectId → ObjectId → Option Nat) → Option FactStatus) :=
            (fun person office known =>
              if consecutiveTenure.chairOffices.contains office then
                some ((known person office).elim .undetermined
                  (fun count => FactStatus.ofBool
                    (!consecutiveTenure.exceeds count consecutiveTenure.limit)))
              else none) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StandingCommitteeDuration

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«066-StandingCommitteeDuration»
import CnLawNational.N.Constitution.S001.Part002

open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Semantics.Constitution CnLaw.Syntax
open CnLaw.Semantics.Constitution.StandingCommitteeComposition (offices)
open CnLaw.Semantics.Constitution.StandingCommitteeDuration
open CnLawNational.N.Constitution.S001

private def rows := article66.reviewProjection.sentences
example : duration.congress = GeneralPrinciple.powerOrgans.npcTerm.exportedModel.value := rfl
example : duration.successorElector = GeneralPrinciple.powerOrgans.npcTerm.exportedModel.value := rfl

#guard rows.length == 12
#guard (rows.map (·.source.provision.edition)).eraseDups.length == 6

-- The independent extraction combines term equality and transition in one record.
-- It supplies each paragraph's quotation and the second paragraph's explicit cap.
#guard (rows.filter (·.source.provision.edition == "2018-03-11")).all fun row =>
  let item := if row.source.provision.paragraph == "1" then i_146 else i_147
  match item.rules with
  | [rule] => rule.quote == row.source.quotation && item.loc.valid &&
    item.loc.sec.articleId == .ordinary 66 && item.loc.path == row.source.provision.paragraph
  | _ => false
#guard i_147.rules.any (·.kind == .prohibition) &&
  consecutiveTenure.prohibition == .prohibition && consecutiveTenure.limit == 2

#guard duration.equalDuration 6 6 && !duration.equalDuration 5 6

-- The pronoun and the successor institution have the same legal identity,
-- but distinct source positions. The compiler's ordinary direct reference
-- must resolve to the outgoing occurrence, not the later lexical occurrence.
#guard [Edition.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018].all fun edition =>
  (duration.outgoingCommittee.queryAt edition).any fun pronoun =>
    (duration.committee.queryAt edition).any fun outgoing =>
      (duration.electedBody.queryAt edition).any fun successor =>
        pronoun.value == successor.value && pronoun.value == outgoing.value &&
        pronoun.referencesExactly outgoing && !pronoun.referencesExactly successor &&
        (let redirected := pronoun.withReference successor
         redirected.tree.components.map (·.text) == pronoun.tree.components.map (·.text) &&
         redirected.value == pronoun.value && !redirected.referencesExactly outgoing)


private def election : ObjectId := ⟨"successor election"⟩
private def outgoing : ObjectId := ⟨"outgoing standing committee"⟩
private def incomingCongress : ObjectId := ⟨"next congress"⟩
private def incomingCommittee : ObjectId := ⟨"new standing committee"⟩

#guard [FactStatus.established, .negated, .undetermined].all fun evidence =>
  let observed := fun (event old congress : ObjectId) (actor : CnLaw.Objects.ObjectRef)
      (committee : ObjectId) (target : CnLaw.Objects.ObjectRef) =>
    if event == election && old == outgoing && congress == incomingCongress &&
       committee == incomingCommittee &&
       actor == CnLaw.Semantics.Constitution.GeneralPrinciple.powerOrgans.npc &&
       target == CnLaw.Semantics.Constitution.CongressStatus.standing.committee
    then evidence else .undetermined
  let run := duration.continuesAt
  run election outgoing incomingCongress incomingCommittee observed == evidence.not &&
  run outgoing election incomingCongress incomingCommittee observed == .undetermined &&
  run election outgoing incomingCommittee incomingCongress observed == .undetermined &&
  run election outgoing incomingCongress outgoing observed == .undetermined

#guard [offices.chair, offices.viceChair].all fun office =>
  let person : ObjectId := ⟨"person with consecutive terms"⟩
  let run := consecutiveTenure.withinLimitAt
  let witnessed := fun count subject role =>
    if subject == person && role == office then some count else none
  run person office (witnessed 2) == some .established &&
  run person office (witnessed 3) == some .negated &&
  run person office (fun _ _ => none) == some .undetermined &&
  run incomingCommittee office (witnessed 3) == some .undetermined &&
  run person offices.ordinaryMember (fun _ _ => some 3) == none

CNLAW-END-TESTS -/
