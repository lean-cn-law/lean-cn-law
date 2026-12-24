import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.Organization

/-!
# 《全国人民代表大会议事规则》第三十二条代表建议答复期限与再办理答复

2021 年 3 月 12 日施行的现行文本（`cn_02_014`），官方来源国家法律法规数据库
https://flk.npc.gov.cn/ （核对日期 2026-12-15）。
第三十二条仅有一款，本模块按同款前句、后句分别核验：前句规定首次交办答复的
三个月通常期限与六个月至迟上限，后句规定对代表不满意后再次交办、研究办理并
负责答复的义务。期限按月计整数，不折算为固定天数；“交办之日”起算、实际答复日
及是否在途由外部核定。后句未明定再答复期限，其是否类推适用首次期限仅以并列
候选解释记录，全部标为 `unverified`，不进入现行规则集，不擅自定性为立法瑕疵、
解释空白或有意留白。
-/
namespace CnLaw.Semantics.RulesReplyDeadline

open CnLaw CnLaw.Organization

/-- 纯三值布尔映射判据：`ofBool (decide p)` 成立恰对应 `p`。 -/
@[legal_auxiliary "三值逻辑与可判定命题转换的辅助引理"]
private theorem ofBool_decide_established_iff (p : Prop) [Decidable p] :
    FactStatus.ofBool (decide p) = .established ↔ p := by
  by_cases h : p <;> simp [FactStatus.ofBool, h]

/-- 第三十二条办理与答复的事实输入。`elapsedMonths` 自首次交办之日起计算的
完整月数，用于首次答复的整数期限比较；`secondElapsedMonths` 自第二次交办之日起
独立计算，用于再答复期限候选，不复用首次经过月数。“提出意见”与“交办”分别核定。 -/
@[legal_model] structure ReplyFacts where
  elapsedMonths : Nat
  replied : FactStatus
  dissatisfied : FactStatus
  representativeOpinion : FactStatus
  handedOver : FactStatus
  /-- 第二次交办后的独立经过完整月数；未涉及再办理时保留默认值。 -/
  secondElapsedMonths : Nat := 0
  /-- 第二次答复的到达状态；未涉及再办理时保留默认未定。 -/
  secondReplied : FactStatus := .undetermined

/-- 第三十二条前句的三值期限状态：`established` 表示已完成按期答复；
`negated` 表示期限届满仍未答复（逾期）；`undetermined` 表示尚未答复但仍在期限内，
或答复状态不明。 -/
@[legal_model] structure FirstReplyResult where
  withinNormal : FactStatus
  withinOuterCap : FactStatus

@[legal_model] def firstReplyRules (f : ReplyFacts) : FirstReplyResult where
  withinNormal :=
    match f.replied with
    | .established => .ofBool (decide (f.elapsedMonths ≤ 3))
    | .negated => if f.elapsedMonths ≤ 3 then .undetermined else .negated
    | .undetermined => .undetermined
  withinOuterCap :=
    match f.replied with
    | .established => .ofBool (decide (f.elapsedMonths ≤ 6))
    | .negated => if f.elapsedMonths ≤ 6 then .undetermined else .negated
    | .undetermined => .undetermined

/-- 第三十二条完整原文（仅一款，前句规定首次答复期限，后句规定再办理答复义务）。 -/
@[legal_source] def article32p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_014", "2021-03-12", ArticleId.ordinary 32, "1"⟩
  quotation := "全国人民代表大会代表向全国人民代表大会提出的对各方面工作的建议、批评和意见，由全国人民代表大会常务委员会办事机构交由有关机关、组织研究办理，并负责在交办之日起三个月内，至迟不超过六个月，予以答复。代表对答复不满意的，可以提出意见，由全国人民代表大会常务委员会办事机构交由有关机关、组织或者其上级机关、组织再作研究办理，并负责答复。"

@[legal_model] def firstReplyModel : LegalModel (ReplyFacts → FirstReplyResult) :=
  ⟨{ source := article32p1
     methods := [.literal]
     conclusion := "首次答复以交办之日起三个月为通常期限，至迟不超过六个月；模型同时输出通常期限与至迟上限两个三值状态：已完成按期答复为成立，期限届满仍未答复为否定，尚未答复但仍在期限内保留未定；六个月为绝对上限。"
     scopeNote := "不判断三至六个月之间超出通常期限是否需要说明正当理由，也不将月数换算为固定天数；实际起算日、答复日及在途时间另行核定。`elapsedMonths` 按完整月数向下取整：如“三个月零一天”记为三个月，仍落在通常期限内，是否严格逾期由外部按实际日期核定。"
     assumptions := ["以完整日历月计数，向下取整；六个月为至迟上限。", "未答复但仍在时限内时输出未定，不等同于逾期否定。"]
     externalFacts := ["交办之日、实际答复日、是否已答复以及是否存在正当延期理由。"] },
   firstReplyRules⟩

/-- 防误报；不作为缺陷入库；待法学复核。已答复时，三个月通常期限在完整月数范围内恰好成立。 -/
theorem firstReply_normal_iff (f : ReplyFacts) :
    (firstReplyModel.expected f).withinNormal = .established ↔
      f.replied = .established ∧ f.elapsedMonths ≤ 3 := by
  unfold firstReplyModel firstReplyRules
  dsimp only
  cases hr : f.replied <;> simp [ofBool_decide_established_iff]
  split <;> simp

/-- 防误报；不作为缺陷入库；待法学复核。已答复时，六个月至迟上限在完整月数范围内恰好成立。 -/
theorem firstReply_outerCap_iff (f : ReplyFacts) :
    (firstReplyModel.expected f).withinOuterCap = .established ↔
      f.replied = .established ∧ f.elapsedMonths ≤ 6 := by
  unfold firstReplyModel firstReplyRules
  dsimp only
  cases hr : f.replied <;> simp [ofBool_decide_established_iff]
  split <;> simp

/-- 防误报；不作为缺陷入库；待法学复核。通常期限的否定（逾期）恰在答复状态已知
（已答或明确未答）且完整月数超过三个月时成立；答复状态不明始终保留未定。 -/
theorem firstReply_normal_negated_iff (f : ReplyFacts) :
    (firstReplyModel.expected f).withinNormal = .negated ↔
      f.replied ≠ .undetermined ∧ ¬ f.elapsedMonths ≤ 3 := by
  unfold firstReplyModel firstReplyRules
  dsimp only
  cases f.replied <;> by_cases hm : f.elapsedMonths ≤ 3 <;>
    simp [hm, FactStatus.ofBool]

/-- 防误报；不作为缺陷入库；待法学复核。至迟上限的否定恰在答复状态已知
（已答或明确未答）且完整月数超过六个月时成立；答复状态不明始终保留未定。 -/
theorem firstReply_outerCap_negated_iff (f : ReplyFacts) :
    (firstReplyModel.expected f).withinOuterCap = .negated ↔
      f.replied ≠ .undetermined ∧ ¬ f.elapsedMonths ≤ 6 := by
  unfold firstReplyModel firstReplyRules
  dsimp only
  cases f.replied <;> by_cases hm : f.elapsedMonths ≤ 6 <;>
    simp [hm, FactStatus.ofBool]

/-- 防误报；不作为缺陷入库；待法学复核。核验零点、三个月、四个月、六个月、七个月与
未答复分支的边界行为：未答复但仍在期限内保留未定，期限届满后才否定。 -/
theorem firstReply_boundaries :
    let base : ReplyFacts :=
      { elapsedMonths := 0, replied := .established, dissatisfied := .negated
        representativeOpinion := .negated, handedOver := .established }
    (firstReplyModel.expected { base with elapsedMonths := 3 }).withinNormal = .established ∧
    (firstReplyModel.expected { base with elapsedMonths := 4 }).withinNormal = .negated ∧
    (firstReplyModel.expected { base with elapsedMonths := 6 }).withinOuterCap = .established ∧
    (firstReplyModel.expected { base with elapsedMonths := 7 }).withinOuterCap = .negated ∧
    (firstReplyModel.expected { base with replied := .undetermined }).withinNormal = .undetermined ∧
    (firstReplyModel.expected { base with elapsedMonths := 1, replied := .negated }).withinNormal =
      .undetermined ∧
    (firstReplyModel.expected { base with elapsedMonths := 1, replied := .negated }).withinOuterCap =
      .undetermined ∧
    (firstReplyModel.expected { base with elapsedMonths := 4, replied := .negated }).withinNormal =
      .negated ∧
    (firstReplyModel.expected { base with elapsedMonths := 4, replied := .negated }).withinOuterCap =
      .undetermined ∧
    (firstReplyModel.expected { base with elapsedMonths := 7, replied := .negated }).withinOuterCap =
      .negated := by
  decide

/-! ## 第三十二条后句：再作研究办理并答复的义务 -/

/-- 代表对答复不满意并提出意见，由常务委员会办事机构交由有关机关、组织或者其
上级机关、组织再作研究办理的触发状态。 -/
@[legal_model] def secondReplyDuty (f : ReplyFacts) : FactStatus :=
  (f.dissatisfied.and f.representativeOpinion).and f.handedOver

@[legal_model] def secondReplyDutyModel : LegalModel (ReplyFacts → FactStatus) :=
  ⟨{ source := article32p1
     methods := [.literal, .systematic]
     conclusion := "代表不满意并提出意见后，经办事机构交办，有关机关、组织或者其上级机关、组织负有再作研究办理并负责答复的义务；本条后句没有规定起算点和答复期限。"
     scopeNote := "仅判断再次办理答复义务的触发条件，不把首次答复的三个月或六个月期限自动移用于再次答复。"
     externalFacts := ["代表是否对答复不满意、是否提出意见以及办事机构是否已交办。"] },
   secondReplyDuty⟩

/-- 防误报；不作为缺陷入库；待法学复核。再次办理答复义务须同时具备不满意、提出意见
与交办三个触发事实。 -/
theorem secondReplyDuty_iff (f : ReplyFacts) :
    secondReplyDutyModel.expected f = .established ↔
      f.dissatisfied = .established ∧ f.representativeOpinion = .established ∧
        f.handedOver = .established := by
  simp [secondReplyDutyModel, secondReplyDuty, FactStatus.and_eq_established_iff, and_assoc]

/-- 防误报；不作为缺陷入库；待法学复核。再办理答复义务的否定恰在三项触发事实中
至少一项明确为否时成立；任一项未定且无明确为否时保留未定，不把交办未知转否。 -/
theorem secondReplyDuty_negated_iff (f : ReplyFacts) :
    secondReplyDutyModel.expected f = .negated ↔
      f.dissatisfied = .negated ∨ f.representativeOpinion = .negated ∨
        f.handedOver = .negated := by
  cases hd : f.dissatisfied <;> cases ho : f.representativeOpinion <;>
    cases hh : f.handedOver <;>
    simp [secondReplyDutyModel, secondReplyDuty, FactStatus.and, hd, ho, hh]

/-! ## 再次答复期限：并列候选解释，均未核验且不入现行规则集 -/

/-- 后句再答复期限的候选解释。`some n` 表示类推适用 n 个月期限；
`none` 表示后句仅设定答复义务、不设明定期限。两者均标 `unverified`。
适用域限定为再办理答复义务成立的场景，期限比较使用第二次交办的独立经过月数。 -/
@[legal_auxiliary "第二次交办答复期限缺位的未核验候选解释"]
def secondReplyCandidate (deadline : Option Nat) : Interpretation.Candidate ReplyFacts where
  id := match deadline with
    | some n => "npcRules.reply.analogy" ++ toString n
    | none => "npcRules.reply.noDeadline"
  provisionId := "cn_02_014:32"
  methods := match deadline with
    | some _ => [.literal, .systematic]
    | none => [.literal]
  basis := {
    kind := .statutoryText
    sourceTitle := "《全国人民代表大会议事规则》第三十二条"
    scopeNote := "比较再次答复是否类推适用首次答复期限；条文后句未明文规定期限。再次答复自第二次交办独立起算，经过月数单独核定，不复用首次答复的经过月数。" }
  status := .unverified
  applies := fun (f : ReplyFacts) => secondReplyDutyModel.expected f = .established
  holds := fun (f : ReplyFacts) => match deadline with
    | some n => f.secondReplied = .established ∧ f.secondElapsedMonths ≤ n
    | none => f.secondReplied = .established

/-- 防误报；不作为缺陷入库；待法学复核。三种候选（类推三个月、类推六个月、不设
明定期限）对任意事实记录的履行谓词分别恰为：第二次答复已作且第二次交办完整月数不超过
相应限值；不设明定期限仅要求第二次答复已作。 -/
theorem secondReply_candidates_hold_iff (f : ReplyFacts) :
    ((secondReplyCandidate (some 3)).holds f ↔
      f.secondReplied = .established ∧ f.secondElapsedMonths ≤ 3) ∧
    ((secondReplyCandidate (some 6)).holds f ↔
      f.secondReplied = .established ∧ f.secondElapsedMonths ≤ 6) ∧
    ((secondReplyCandidate none).holds f ↔ f.secondReplied = .established) := by
  simp [secondReplyCandidate]

/-- 防误报；不作为缺陷入库；待法学复核。三种候选的状态均为 `unverified`，
按内核不入集定理均不进入现行规则集。 -/
theorem secondReply_candidates_unverified :
    (secondReplyCandidate (some 3)).status = .unverified ∧
    (secondReplyCandidate (some 6)).status = .unverified ∧
    (secondReplyCandidate none).status = .unverified ∧
    (secondReplyCandidate (some 3)).isCurrent = false ∧
    (secondReplyCandidate (some 6)).isCurrent = false ∧
    (secondReplyCandidate none).isCurrent = false := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  · exact Interpretation.unverified_not_in_current _ rfl
  · exact Interpretation.unverified_not_in_current _ rfl
  · exact Interpretation.unverified_not_in_current _ rfl

/-- 防误报；不作为缺陷入库；待法学复核。三种候选的适用域对任意事实记录均恰为
再办理答复义务的三项触发事实同时成立，不把域外记录纳入适用。 -/
theorem secondReplyCandidate_applies_iff (deadline : Option Nat) (f : ReplyFacts) :
    (secondReplyCandidate deadline).applies f ↔
      f.dissatisfied = .established ∧ f.representativeOpinion = .established ∧
        f.handedOver = .established := by
  simp [secondReplyCandidate, secondReplyDutyModel, secondReplyDuty,
    FactStatus.and_eq_established_iff, and_assoc]

/-- 防误报；不作为缺陷入库；待法学复核。类推六个月与不设明定期限两个候选均未核验，
并在再办理义务成立、第二次答复已经发生但超过六个月时产生分歧；本定理不以任一候选
为现行规则，分歧的适用域与判定均直接引用候选自身的 `applies` 与 `holds`。 -/
theorem secondReply_candidates_unverified_and_disagree :
    (secondReplyCandidate (some 6)).isCurrent = false ∧
    (secondReplyCandidate none).isCurrent = false ∧
    secondReplyDutyModel.expected
      ({ elapsedMonths := 7, replied := .established, dissatisfied := .established
         representativeOpinion := .established, handedOver := .established,
         secondElapsedMonths := 7, secondReplied := .established } : ReplyFacts) =
      .established ∧
    Interpretation.DisagreeOn (secondReplyCandidate (some 6)).applies
      (secondReplyCandidate (some 6)).holds
      (secondReplyCandidate none).holds := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp [secondReplyDutyModel, secondReplyDuty, FactStatus.and_eq_established_iff]
  · refine ⟨({ elapsedMonths := 7, replied := .established,
               dissatisfied := .established, representativeOpinion := .established,
               handedOver := .established, secondElapsedMonths := 7,
               secondReplied := .established } : ReplyFacts), ?_, Or.inr ⟨?_, ?_⟩⟩
    · simp [secondReplyCandidate, secondReplyDutyModel, secondReplyDuty,
        FactStatus.and_eq_established_iff]
    · exact rfl
    · intro h
      have : 7 ≤ 6 := h.2
      exact absurd this (by decide)

/-- 防误报；不作为缺陷入库；待法学复核。类推三个月与六个月两个候选在再办理义务成立、
第二次答复于第 4 个月到达时产生分歧，分歧同样直接引用候选自身的 `applies` 与 `holds`。 -/
theorem secondReply_analogy_periods_diverge :
    secondReplyDutyModel.expected
      ({ elapsedMonths := 4, replied := .established,
         dissatisfied := .established, representativeOpinion := .established,
         handedOver := .established, secondElapsedMonths := 4,
         secondReplied := .established } : ReplyFacts) = .established ∧
    Interpretation.DisagreeOn (secondReplyCandidate (some 3)).applies
      (secondReplyCandidate (some 3)).holds
      (secondReplyCandidate (some 6)).holds := by
  constructor
  · simp [secondReplyDutyModel, secondReplyDuty, FactStatus.and_eq_established_iff]
  · refine ⟨({ elapsedMonths := 4, replied := .established,
               dissatisfied := .established, representativeOpinion := .established,
               handedOver := .established, secondElapsedMonths := 4,
               secondReplied := .established } : ReplyFacts), ?_, Or.inr ⟨?_, ?_⟩⟩
    · simp [secondReplyCandidate, secondReplyDutyModel, secondReplyDuty,
        FactStatus.and_eq_established_iff]
    · exact ⟨rfl, by decide⟩
    · intro h
      have : 4 ≤ 3 := h.2
      exact absurd this (by decide)

end CnLaw.Semantics.RulesReplyDeadline
