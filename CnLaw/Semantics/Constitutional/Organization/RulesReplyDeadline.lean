import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.Organization

/-!
# 《全国人民代表大会议事规则》第三十二条代表建议答复期限与再办理答复

2021 年 3 月 12 日施行的现行文本（`cn_02_014`），官方来源国家法律法规数据库
https://flk.npc.gov.cn/ （核对日期 2026-12-15）。
本模块核验第三十二条第一款首次交办答复的三个月通常期限与六个月至迟上限，
以及第二款对代表不满意后再次交办、研究办理并负责答复的义务。期限按月计整数，
不折算为固定天数；“交办之日”起算、实际答复日及是否在途由外部核定。
第二款未明定再答复期限，其是否类推适用首次期限仅以并列候选解释记录，全部标为
`unverified`，不进入现行规则集，不擅自定性为立法瑕疵、解释空白或有意留白。
-/
namespace CnLaw.Semantics.RulesReplyDeadline

open CnLaw CnLaw.Organization

/-- 纯三值布尔映射判据：`ofBool (decide p)` 成立恰对应 `p`。 -/
@[legal_auxiliary "三值逻辑与可判定命题转换的辅助引理"]
private theorem ofBool_decide_established_iff (p : Prop) [Decidable p] :
    FactStatus.ofBool (decide p) = .established ↔ p := by
  by_cases h : p <;> simp [FactStatus.ofBool, h]

/-- 第三十二条办理与答复的共同事实输入。`elapsedMonths` 自交办之日起计算的
完整月数，用于整数期限比较；“提出意见”与“交办”分别核定。 -/
@[legal_model] structure ReplyFacts where
  elapsedMonths : Nat
  replied : FactStatus
  dissatisfied : FactStatus
  representativeOpinion : FactStatus
  handedOver : FactStatus

/-- 第三十二条第一款：三个月内为通常期限，至迟不超过六个月为上限。
`replied` 未定时保留未定；已答复时按完整月数比较，逾期则否定。 -/
@[legal_model] structure FirstReplyResult where
  withinNormal : FactStatus
  withinOuterCap : FactStatus

@[legal_model] def firstReplyRules (f : ReplyFacts) : FirstReplyResult where
  withinNormal :=
    match f.replied with
    | .established => .ofBool (decide (f.elapsedMonths ≤ 3))
    | .negated => .negated
    | .undetermined => .undetermined
  withinOuterCap :=
    match f.replied with
    | .established => .ofBool (decide (f.elapsedMonths ≤ 6))
    | .negated => .negated
    | .undetermined => .undetermined

@[legal_source] def article32p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_014", "2021-03-12", ArticleId.ordinary 32, "1"⟩
  quotation := "全国人民代表大会代表向全国人民代表大会提出的对各方面工作的建议、批评和意见，由全国人民代表大会常务委员会办事机构交由有关机关、组织研究办理，并负责在交办之日起三个月内，至迟不超过六个月，予以答复。"

@[legal_model] def firstReplyModel : LegalModel (ReplyFacts → FirstReplyResult) :=
  ⟨{ source := article32p1
     methods := [.literal]
     conclusion := "首次答复以交办之日起三个月为通常期限，至迟不超过六个月；模型同时输出通常期限与至迟上限两个状态，六个月为绝对上限，超过六个月即不符合期限要求。"
     scopeNote := "不判断三至六个月之间超出通常期限是否需要说明正当理由，也不将月数换算为固定天数；实际起算日、答复日及在途时间另行核定。"
     assumptions := ["以完整日历月计数；六个月为至迟上限。"]
     externalFacts := ["交办之日、实际答复日、是否已答复以及是否存在正当延期理由。"] },
   firstReplyRules⟩

/-- 防误报；不作为缺陷入库；待法学复核。已答复时，三个月通常期限在完整月数范围内恰好成立。 -/
theorem firstReply_normal_iff (f : ReplyFacts) :
    (firstReplyModel.expected f).withinNormal = .established ↔
      f.replied = .established ∧ f.elapsedMonths ≤ 3 := by
  unfold firstReplyModel firstReplyRules
  dsimp only
  cases hr : f.replied <;> simp [ofBool_decide_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。已答复时，六个月至迟上限在完整月数范围内恰好成立。 -/
theorem firstReply_outerCap_iff (f : ReplyFacts) :
    (firstReplyModel.expected f).withinOuterCap = .established ↔
      f.replied = .established ∧ f.elapsedMonths ≤ 6 := by
  unfold firstReplyModel firstReplyRules
  dsimp only
  cases hr : f.replied <;> simp [ofBool_decide_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。核验零点、三个月、四个月、六个月、七个月与
未答复分支的边界行为。 -/
theorem firstReply_boundaries :
    let base : ReplyFacts :=
      { elapsedMonths := 0, replied := .established, dissatisfied := .negated
        representativeOpinion := .negated, handedOver := .established }
    (firstReplyModel.expected { base with elapsedMonths := 3 }).withinNormal = .established ∧
    (firstReplyModel.expected { base with elapsedMonths := 4 }).withinNormal = .negated ∧
    (firstReplyModel.expected { base with elapsedMonths := 6 }).withinOuterCap = .established ∧
    (firstReplyModel.expected { base with elapsedMonths := 7 }).withinOuterCap = .negated ∧
    (firstReplyModel.expected { base with replied := .undetermined }).withinNormal = .undetermined ∧
    (firstReplyModel.expected { base with replied := .negated }).withinOuterCap = .negated := by
  decide

/-! ## 第三十二条第二款：再作研究办理并答复的义务 -/

/-- 代表对答复不满意并提出意见，由常务委员会办事机构交由有关机关、组织或者其
上级机关、组织再作研究办理的触发状态。 -/
@[legal_model] def secondReplyDuty (f : ReplyFacts) : FactStatus :=
  (f.dissatisfied.and f.representativeOpinion).and f.handedOver

@[legal_source] def article32p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_014", "2021-03-12", ArticleId.ordinary 32, "2"⟩
  quotation := "代表对答复不满意的，可以提出意见，由全国人民代表大会常务委员会办事机构交由有关机关、组织或者其上级机关、组织再作研究办理，并负责答复。"

@[legal_model] def secondReplyDutyModel : LegalModel (ReplyFacts → FactStatus) :=
  ⟨{ source := article32p2
     methods := [.literal, .systematic]
     supporting := [⟨article32p1, .relatedProvision, "首次答复期限见同条第一款；第二款未重复规定期限。"⟩]
     conclusion := "代表不满意并提出意见后，经办事机构交办，有关机关、组织或者其上级机关、组织负有再作研究办理并负责答复的义务；本条第二款没有规定起算点和答复期限。"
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

/-! ## 再次答复期限：并列候选解释，均未核验且不入现行规则集 -/

/-- 第二款再答复期限的候选解释。`some n` 表示类推适用 n 个月期限；
`none` 表示第二款仅设定答复义务、不设明定期限。两者均标 `unverified`。 -/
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
    scopeNote := "比较再次答复是否类推适用首次答复期限；条文第二款未明文规定期限。" }
  status := .unverified
  applies := fun (_ : ReplyFacts) => True
  holds := fun (f : ReplyFacts) => match deadline with
    | some n => f.replied = .established ∧ f.elapsedMonths ≤ n
    | none => f.replied = .established

/-- 防误报；不作为缺陷入库；待法学复核。类推六个月与不设明定期限两个候选均未核验，
并在已答复但超过六个月时产生分歧；本定理不以任一候选为现行规则。 -/
theorem secondReply_candidates_unverified_and_disagree :
    (secondReplyCandidate (some 6)).isCurrent = false ∧
    (secondReplyCandidate none).isCurrent = false ∧
    secondReplyDutyModel.expected
      ({ elapsedMonths := 7, replied := .established, dissatisfied := .established
         representativeOpinion := .established, handedOver := .established } : ReplyFacts) =
      .established ∧
    Interpretation.DisagreeOn (fun (_ : ReplyFacts) => True)
      (fun (f : ReplyFacts) => f.replied = .established ∧ f.elapsedMonths ≤ 6)
      (fun (f : ReplyFacts) => f.replied = .established) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp [secondReplyDutyModel, secondReplyDuty, FactStatus.and_eq_established_iff]
  · refine ⟨({ elapsedMonths := 7, replied := .established,
               dissatisfied := .established, representativeOpinion := .established,
               handedOver := .established } : ReplyFacts),
      trivial, Or.inr ⟨rfl, ?_⟩⟩
    intro h
    have : 7 ≤ 6 := h.2
    exact absurd this (by decide)

/-- 防误报；不作为缺陷入库；待法学复核。类推三个月与六个月两个候选在四个月时也有分歧。 -/
theorem secondReply_analogy_periods_diverge :
    secondReplyDutyModel.expected
      ({ elapsedMonths := 4, replied := .established,
         dissatisfied := .established, representativeOpinion := .established,
         handedOver := .established } : ReplyFacts) = .established ∧
    Interpretation.DisagreeOn (fun (_ : ReplyFacts) => True)
      (fun (f : ReplyFacts) => f.replied = .established ∧ f.elapsedMonths ≤ 3)
      (fun (f : ReplyFacts) => f.replied = .established ∧ f.elapsedMonths ≤ 6) := by
  constructor
  · simp [secondReplyDutyModel, secondReplyDuty, FactStatus.and_eq_established_iff]
  · refine ⟨({ elapsedMonths := 4, replied := .established,
               dissatisfied := .established, representativeOpinion := .established,
               handedOver := .established } : ReplyFacts), trivial, Or.inr ⟨?_, ?_⟩⟩
    · exact ⟨rfl, by decide⟩
    · intro h
      exact absurd h.2 (by decide)

end CnLaw.Semantics.RulesReplyDeadline
