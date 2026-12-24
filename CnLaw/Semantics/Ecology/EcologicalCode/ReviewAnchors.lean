import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国生态环境法典》建设项目生态环境影响评价：重新审核与开工锚点

全国骨架现行文本（`cn_07_001`，2026-08-15 施行，核对日期 2026-12-15）。
公开官方来源：国家法律法规数据库 https://flk.npc.gov.cn/

本模块核对统一缺陷线索 `fb68589a9788` 所涉第 106 条第 2 款与第 107 条衔接，
并建模紧邻的第 102 条第 2 款审批期限及第 106 条第 1 款重大变动重新报批：
- 第 102 条第 2 款：报告书六十日、报告表三十日内作出审批决定并书面通知。
- 第 106 条第 1 款：性质、规模、地点、工艺或防治措施重大变动应重新报批。
- 第 106 条第 2 款：批准超过五年方开工的应报原审批部门重新审核，原审批部门
  应自收到之日起十日内书面通知审核意见；条文未明定逾期未通知的法律后果。
- 第 107 条：未经审查、审查未批准或未经原审批部门重新审核同意的不得开工。

共用口径：日数用自然数日序号，起止端点按原文“之日起十日内”作闭区间比较；
“超过五年”属于日历年度判断，保留为外部核定事实，不换算固定天数。
所有候选解释均为待法学复核的未定性线索，不进入现行规则集。
-/

namespace CnLaw.Semantics.EcologicalCode
open CnLaw CnLaw.Organization CnLaw.Interpretation

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem ofBool_est (b : Bool) :
    FactStatus.ofBool b = .established ↔ b = true := by
  cases b <;> simp [FactStatus.ofBool]

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem decide_true_of (p : Prop) [Decidable p] (h : p) : decide p = true := by
  simpa using h

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem decide_false_of (p : Prop) [Decidable p] (h : ¬ p) : decide p = false := by
  simpa using h

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem not_est_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-! ## 第 102 条第 2 款：报告书/报告表审批期限 -/

@[legal_source] def art102p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 102, "2"⟩
  quotation := "生态环境主管部门应当自收到生态环境影响报告书之日起六十日内，收到生态环境影响报告表之日起三十日内，分别作出审批决定并书面通知建设单位。"

/-- 报告书六十日、报告表三十日；缺少收到日或决定日均保留未定。 -/
@[legal_model] def approvalDecisionWithin (isReportBook : Bool)
    (received decided : Option Nat) : FactStatus :=
  match received, decided with
  | some r, some d =>
      .ofBool (decide (r ≤ d ∧ d ≤ r + (if isReportBook then 60 else 30)))
  | _, _ => .undetermined

@[legal_model] def approvalTimingModel : LegalModel (Bool → Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := art102p2
     methods := [.literal]
     conclusion := "报告书适用六十日、报告表适用三十日，自收到之日起至作出审批决定之日止；书面通知是随决定发生的义务。"
     scopeNote := "仅核对作出审批决定的期限端点，不判断书面通知是否实际送达或批准实体条件。"
     assumptions := ["收到日与作出决定日以自然数日序号表示，起止端点均计入。"]
     externalFacts := ["申请类别属报告书或报告表、实际收到日与决定日。"] },
   approvalDecisionWithin⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem approvalDecisionWithin_iff (book : Bool) (r d : Option Nat) :
    (approvalDecisionWithin book r d = .established ↔
      ∃ rv dv, r = some rv ∧ d = some dv ∧
        rv ≤ dv ∧ dv ≤ rv + (if book then 60 else 30)) ∧
    (approvalDecisionWithin book r d = .negated ↔
      ∃ rv dv, r = some rv ∧ d = some dv ∧
        ¬ (rv ≤ dv ∧ dv ≤ rv + (if book then 60 else 30))) ∧
    (approvalDecisionWithin book r d = .undetermined ↔
      r = none ∨ d = none) := by
  rcases r with _ | r <;> rcases d with _ | d
  · simp [approvalDecisionWithin]
  · simp [approvalDecisionWithin]
  · simp [approvalDecisionWithin]
  · simp only [approvalDecisionWithin]
    by_cases h : r ≤ d ∧ d ≤ r + (if book then 60 else 30)
    · rw [decide_true_of _ h]
      simp [FactStatus.ofBool, h]
    · rw [decide_false_of _ h]
      have hlt : r ≤ d → r + (if book then 60 else 30) < d := by
        intro hr
        have hnd : ¬ d ≤ r + (if book then 60 else 30) := fun hd => h ⟨hr, hd⟩
        omega
      simp [FactStatus.ofBool, h]
      exact hlt

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem approvalDeadline_iff (book : Bool) (r d : Nat) :
    approvalDecisionWithin book (some r) (some d) = .established ↔
      r ≤ d ∧ d ≤ r + (if book then 60 else 30) := by
  simp only [approvalDecisionWithin]
  by_cases h : r ≤ d ∧ d ≤ r + (if book then 60 else 30)
  · rw [decide_true_of _ h]
    simp [FactStatus.ofBool, h]
  · rw [decide_false_of _ h]
    simp [FactStatus.ofBool, h]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem approvalDeadline_unknown (book : Bool) (r : Option Nat) :
    approvalDecisionWithin book r none = .undetermined ∧
    approvalDecisionWithin book none r = .undetermined := by
  cases r <;> simp [approvalDecisionWithin]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem approvalDeadline_boundary :
    approvalDecisionWithin true (some 10) (some 70) = .established ∧
    approvalDecisionWithin true (some 10) (some 71) = .negated ∧
    approvalDecisionWithin false (some 10) (some 40) = .established ∧
    approvalDecisionWithin false (some 10) (some 41) = .negated := by
  decide

/-! ## 第 106 条第 1 款：重大变动的重新报批 -/

@[legal_source] def art106p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 106, "1"⟩
  quotation := "建设项目的生态环境影响报告书、生态环境影响报告表经批准后，建设项目的性质、规模、地点、采用的生产工艺或者防治污染、防止生态破坏的措施发生重大变动的，建设单位应当重新报批建设项目的生态环境影响报告书、生态环境影响报告表。"

/-- 重大变动发生且未重新报批时，审批链条不满足；无重大变动则不触发。 -/
@[legal_model] def changeApprovalChain (materialChange resubmitted : FactStatus) : FactStatus :=
  materialChange.not.or resubmitted

@[legal_model] def changeApprovalModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art106p1
     methods := [.literal]
     conclusion := "已批准项目发生重大变动须重新报批；重大变动与重新报批均需核实。"
     scopeNote := "仅核对第 106 条第 1 款重新报批义务链，不判断变动是否重大及实体批准结果。"
     externalFacts := ["项目已获批准、是否发生法定重大变动、是否重新报批。"] },
   changeApprovalChain⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem changeApprovalChain_iff (m r : FactStatus) :
    (changeApprovalChain m r = .established ↔
      m = .negated ∨ r = .established) ∧
    (changeApprovalChain m r = .negated ↔
      m = .established ∧ r = .negated) ∧
    (changeApprovalChain m r = .undetermined ↔
      ¬ (m = .negated ∨ r = .established) ∧
      ¬ (m = .established ∧ r = .negated)) := by
  cases m <;> cases r <;>
    simp [changeApprovalChain, FactStatus.or, FactStatus.not]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem changeApprovalChain_unknown :
    changeApprovalChain .established .undetermined = .undetermined := by
  rfl

/-! ## 第 106 条第 2 款：十日内书面通知审核意见 -/

@[legal_source] def art106p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 106, "2"⟩
  quotation := "建设项目的生态环境影响报告书、生态环境影响报告表自批准之日起超过五年，该项目方开工建设的，其生态环境影响报告书、生态环境影响报告表应当报原审批部门重新审核；原审批部门应当自收到建设项目生态环境影响报告书、生态环境影响报告表之日起十日内，将审核意见书面通知建设单位。"

/-- 收到日与通知日均已知时，是否在十日内（含第十日）通知；缺日期保留未定。 -/
@[legal_model] def noticeWithinTen (received notice : Option Nat) : FactStatus :=
  match received, notice with
  | some r, some n => .ofBool (decide (r ≤ n ∧ n ≤ r + 10))
  | _, _ => .undetermined

/-- 观察日已知时，截至观察日是否已逾期未通知或逾期才通知。 -/
@[legal_model] def noticeOverdue (received observed notice : Option Nat) : FactStatus :=
  match received, observed, notice with
  | some r, some o, some n =>
      if r ≤ n ∧ n ≤ o then .ofBool (decide (r + 10 < n)) else .undetermined
  | some r, some o, none =>
      if r ≤ o then .ofBool (decide (r + 10 < o)) else .undetermined
  | _, _, _ => .undetermined

@[legal_model] def noticeTimingModel :
    LegalModel ((Option Nat → Option Nat → FactStatus) ×
      (Option Nat → Option Nat → Option Nat → FactStatus)) :=
  ⟨{ source := art106p2
     methods := [.literal]
     conclusion := "原审批部门自收到报告之日起十日内书面通知审核意见；第十日为最后一日，次日仍未通知或通知即逾期。"
     scopeNote := "仅核对通知期限及逾期事实，不把逾期事实直接等同于同意、不同意或开工许可。"
     assumptions := ["收到日、通知日、观察日按自然数日序号并以事件先后一致为外部核定前提。"]
     externalFacts := ["批准之日起是否超过五年、提交与收到事实、实际收到日、通知日和观察日。"] },
   (noticeWithinTen, noticeOverdue)⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem noticeWithinTen_option_iff (r n : Option Nat) :
    (noticeWithinTen r n = .established ↔
      ∃ rv nv, r = some rv ∧ n = some nv ∧ rv ≤ nv ∧ nv ≤ rv + 10) ∧
    (noticeWithinTen r n = .negated ↔
      ∃ rv nv, r = some rv ∧ n = some nv ∧ ¬ (rv ≤ nv ∧ nv ≤ rv + 10)) ∧
    (noticeWithinTen r n = .undetermined ↔
      r = none ∨ n = none) := by
  rcases r with _ | r <;> rcases n with _ | n
  · simp [noticeWithinTen]
  · simp [noticeWithinTen]
  · simp [noticeWithinTen]
  · simp only [noticeWithinTen]
    by_cases h : r ≤ n ∧ n ≤ r + 10
    · rw [decide_true_of _ h]
      simp [FactStatus.ofBool, h]
    · rw [decide_false_of _ h]
      have hlt : r ≤ n → r + 10 < n := by
        intro hr
        have hnd : ¬ n ≤ r + 10 := fun hn => h ⟨hr, hn⟩
        omega
      simp [FactStatus.ofBool, h]
      exact hlt

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem noticeWithinTen_iff (r n : Nat) :
    noticeWithinTen (some r) (some n) = .established ↔
      r ≤ n ∧ n ≤ r + 10 := by
  simp only [noticeWithinTen]
  by_cases h : r ≤ n ∧ n ≤ r + 10
  · rw [decide_true_of _ h]
    simp [FactStatus.ofBool, h]
  · rw [decide_false_of _ h]
    simp [FactStatus.ofBool, h]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem noticeTiming_boundary :
    noticeWithinTen (some 100) (some 110) = .established ∧
    noticeWithinTen (some 100) (some 111) = .negated ∧
    noticeOverdue (some 100) (some 110) none = .negated ∧
    noticeOverdue (some 100) (some 111) none = .established := by
  decide

/-- 防误报；不作为缺陷入库；待法学复核。观察日早于收到日的时序倒置输入不静默
得出逾期结论，无论是否已有通知日（任意通知日）均保留未定。 -/
theorem noticeOverdue_time_order (r o n : Nat) (h : o < r) :
    noticeOverdue (some r) (some o) none = .undetermined ∧
    noticeOverdue (some r) (some o) (some n) = .undetermined := by
  have hro : ¬ r ≤ o := by omega
  have hnot : ¬ (r ≤ n ∧ n ≤ o) := by omega
  simp [noticeOverdue, hro, hnot]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem noticeOverdue_iff_known (r o n : Nat) :
    (noticeOverdue (some r) (some o) (some n) = .established ↔
      r ≤ n ∧ n ≤ o ∧ r + 10 < n) ∧
    (noticeOverdue (some r) (some o) (some n) = .negated ↔
      r ≤ n ∧ n ≤ o ∧ ¬ (r + 10 < n)) ∧
    (noticeOverdue (some r) (some o) (some n) = .undetermined ↔
      ¬ (r ≤ n ∧ n ≤ o)) := by
  dsimp only [noticeOverdue]
  by_cases h : r ≤ n ∧ n ≤ o
  · rw [ite_eq_left h]
    by_cases h2 : r + 10 < n
    · rw [decide_true_of _ h2]
      simp [FactStatus.ofBool, h, h2]
    · rw [decide_false_of _ h2]
      simp [FactStatus.ofBool, h, h2]
  · rw [ite_eq_right h]
    have hA : ¬ (r ≤ n ∧ n ≤ o ∧ r + 10 < n) := by
      intro h3
      exact h ⟨h3.1, h3.2.1⟩
    have hB : ¬ (r ≤ n ∧ n ≤ o ∧ ¬ (r + 10 < n)) := by
      intro h3
      exact h ⟨h3.1, h3.2.1⟩
    simp [h, hA]
    intro hr hn
    exact absurd ⟨hr, hn⟩ h

/-- 无通知分支对任意收到日与观察日的三态充要：顺序合法且超过十日才逾期，
顺序合法而未超过十日未逾期，倒序保留未定。防误报；不作为缺陷入库；待法学复核。 -/
theorem noticeOverdue_noNotice_iff (r o : Nat) :
    (noticeOverdue (some r) (some o) none = .established ↔
      r ≤ o ∧ r + 10 < o) ∧
    (noticeOverdue (some r) (some o) none = .negated ↔
      r ≤ o ∧ ¬ (r + 10 < o)) ∧
    (noticeOverdue (some r) (some o) none = .undetermined ↔
      ¬ (r ≤ o)) := by
  dsimp only [noticeOverdue]
  by_cases h : r ≤ o
  · rw [ite_eq_left h]
    by_cases h2 : r + 10 < o
    · rw [decide_true_of _ h2]
      simp [FactStatus.ofBool, h, h2]
    · rw [decide_false_of _ h2]
      simp [FactStatus.ofBool, h, h2]
  · rw [ite_eq_right h]
    have hA : ¬ (r ≤ o ∧ r + 10 < o) := by
      intro h3
      exact h h3.1
    have hB : ¬ (r ≤ o ∧ ¬ (r + 10 < o)) := by
      intro h3
      exact h h3.1
    simp [h]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem noticeTiming_unknown (r o n : Option Nat) :
    noticeWithinTen r none = .undetermined ∧
    noticeWithinTen none r = .undetermined ∧
    noticeOverdue none o n = .undetermined ∧
    noticeOverdue r none n = .undetermined := by
  cases r <;> cases o <;> cases n <;> simp [noticeWithinTen, noticeOverdue]

/-! ## 第 107 条与重新审核同意的并列候选解释 -/

@[legal_source] def art107 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 107, "1"⟩
  quotation := "建设项目的生态环境影响报告书、生态环境影响报告表未依法经审批部门审查或者审查后未予批准的，或者未经原审批部门重新审核同意的，建设单位不得开工建设。"

/-- 重新审核与开工相关事实：超过五年事实与日期均由外部核定。 -/
@[legal_model] structure ReReviewFacts where
  /-- 自批准之日起超过五年方开工建设（按日历外部核定）。 -/
  overFiveYears : FactStatus
  /-- 已依法报原审批部门重新审核。 -/
  submitted : FactStatus
  /-- 原审批部门已收到报告。 -/
  receivedByOriginal : FactStatus
  /-- 实际收到日、观察日、书面通知日。 -/
  receivedDay : Option Nat
  observedDay : Option Nat
  noticeDay : Option Nat
  /-- 原审批部门重新审核同意。 -/
  reReviewConsented : FactStatus
  /-- 未超过五年路径下依法经审批部门审查并获批准。 -/
  lawfullyApproved : FactStatus
  /-- 建设单位已实际开工建设。 -/
  startsConstruction : FactStatus

/-- 第 107 条两条路径：未超过五年须依法审查批准；超过五年以原报告书、报告表
已依法获批为前提，并须经原审批部门重新审核同意。未获批却“超过五年”的矛盾输入
不能单独满足开工条件。 -/
@[legal_model] def mayStart107 (f : ReReviewFacts) : FactStatus :=
  (f.lawfullyApproved.and f.overFiveYears.not).or
    (f.reReviewConsented.and (f.overFiveYears.and f.lawfullyApproved))

/-- 开工禁止违反的判定：已开工且未满足对应许可路径。 -/
@[legal_model] def unlawfulStart107 (f : ReReviewFacts) : FactStatus :=
  f.startsConstruction.and (mayStart107 f).not

/-- 逾期未通知情形下，字面文义只承认明示重新审核同意。 -/
@[legal_model] def mayStartLiteral (f : ReReviewFacts) : FactStatus :=
  f.reReviewConsented

/-- 原审批部门在法定期限内未通知时视为同意（缺明文依据的候选读法）。 -/
@[legal_model] def mayStartDeemed (f : ReReviewFacts) : FactStatus :=
  f.reReviewConsented.or (FactStatus.all
    [f.overFiveYears, f.submitted, f.receivedByOriginal,
      noticeOverdue f.receivedDay f.observedDay f.noticeDay])

/-- 对逾期未通知不赋予确定许可或不许可后果，保留未定状态。 -/
@[legal_model] def mayStartOpen (f : ReReviewFacts) : FactStatus :=
  let overdue := FactStatus.all
    [f.overFiveYears, f.submitted, f.receivedByOriginal,
      noticeOverdue f.receivedDay f.observedDay f.noticeDay]
  if (overdue.and f.reReviewConsented.not) = .established then
    .undetermined
  else f.reReviewConsented

@[legal_model] def article107Model :
    LegalModel ((ReReviewFacts → FactStatus) × (ReReviewFacts → FactStatus)) :=
  ⟨{ source := art107
     methods := [.literal, .systematic]
     supporting := [⟨art106p2, .relatedProvision, "第 106 条第 2 款限定超过五年的重新审核及十日内书面通知。"⟩]
     conclusion := "超过五年的项目须经原审批部门重新审核同意；其他项目须经依法审查批准。已开工且不满足路径时触发第 107 条禁止。"
     scopeNote := "仅判断第 107 条开工条件是否满足，不判断逾期未通知视为同意或不同意，亦不判断行政处罚。"
     externalFacts := ["超过五年事实、提交与收到事实、审核同意、依法批准及是否实际开工。"] },
   (mayStart107, unlawfulStart107)⟩

/-! 三项候选解释：均标记为 `unverified`，仅作线索复核对照。 -/

/-- 严格文义：须明示重新审核同意，逾期未通知不等于同意。 -/
@[legal_model] def strictCandidate : Interpretation.Candidate ReReviewFacts where
  id := "ecology-106-107-strict-explicit-consent"
  provisionId := "cn_07_001#art106p2-art107"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "中华人民共和国生态环境法典第 106 条第 2 款、第 107 条"
             effectiveDate := some 20260815
             scopeNote := "仅比较逾期未通知时是否仍以明示同意为开工条件。" }
  status := .unverified
  applies := fun f => f.overFiveYears = .established
  holds := fun f => mayStartLiteral f = .established

/-- 拟制同意：十日内未通知即视为重新审核同意（无明文依据）。 -/
@[legal_model] def deemedCandidate : Interpretation.Candidate ReReviewFacts where
  id := "ecology-106-107-deemed-consent"
  provisionId := "cn_07_001#art106p2-art107"
  methods := [.systematic, .purposive]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "第 106 条第 2 款未规定逾期后果的拟制同意假设"
             effectiveDate := some 20260815
             scopeNote := "以程序效率为理由的待复核假设，条文并无视为同意的字样。" }
  status := .unverified
  applies := fun f => f.overFiveYears = .established
  holds := fun f => mayStartDeemed f = .established

/-- 效果未定：条文对逾期未通知的许可效果保持未定，不自动放行也不永久禁止。 -/
@[legal_model] def openCandidate : Interpretation.Candidate ReReviewFacts where
  id := "ecology-106-107-open-effect"
  provisionId := "cn_07_001#art106p2-art107"
  methods := [.literal, .systematic]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "第 106 条第 2 款、第 107 条衔接处的效果未定候选"
             effectiveDate := some 20260815
             scopeNote := "将逾期未通知保留为未定状态，等待补充规则或个案审查。" }
  status := .unverified
  applies := fun f => f.overFiveYears = .established
  holds := fun f => mayStartOpen f = .established

@[legal_model] def readingCandidates (_ : Unit) : List (Interpretation.Candidate ReReviewFacts) :=
  [strictCandidate, deemedCandidate, openCandidate]

@[legal_model] def readingCandidatesModel :
    LegalModel (Unit → List (Interpretation.Candidate ReReviewFacts)) :=
  ⟨{ source := art107
     methods := [.literal, .systematic, .purposive]
     supporting := [⟨art106p2, .relatedProvision, "第 106 条第 2 款未规定逾期未通知的法律后果。"⟩]
     conclusion := "就十日内未书面通知的后果并列三项待复核解释：不视为同意、视为同意、效果未定。"
     scopeNote := "候选解释均不进入现行可接受规则集，不擅自定性为立法瑕疵、解释空白或有意留白。"
     externalFacts := ["实际收到日、观察日、通知日及是否已明示同意。"] },
   readingCandidates⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem mayStart107_iff (f : ReReviewFacts) :
    (mayStart107 f = .established ↔
      (f.overFiveYears = .negated ∧ f.lawfullyApproved = .established) ∨
      (f.overFiveYears = .established ∧ f.lawfullyApproved = .established ∧
        f.reReviewConsented = .established)) ∧
    (mayStart107 f = .negated ↔
      f.lawfullyApproved = .negated ∨
      (f.overFiveYears = .established ∧ f.reReviewConsented = .negated)) ∧
    (mayStart107 f = .undetermined ↔
      ¬ ((f.overFiveYears = .negated ∧ f.lawfullyApproved = .established) ∨
         (f.overFiveYears = .established ∧ f.lawfullyApproved = .established ∧
           f.reReviewConsented = .established)) ∧
      ¬ (f.lawfullyApproved = .negated ∨
         (f.overFiveYears = .established ∧ f.reReviewConsented = .negated))) := by
  cases ho : f.overFiveYears <;> cases hl : f.lawfullyApproved <;>
    cases hr : f.reReviewConsented <;>
      simp [mayStart107, ho, hl, hr, FactStatus.or, FactStatus.and, FactStatus.not]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem unlawfulStart107_iff (f : ReReviewFacts) :
    (unlawfulStart107 f = .established ↔
      f.startsConstruction = .established ∧
        (f.lawfullyApproved = .negated ∨
         (f.overFiveYears = .established ∧ f.reReviewConsented = .negated))) ∧
    (unlawfulStart107 f = .negated ↔
      f.startsConstruction = .negated ∨
        ((f.overFiveYears = .negated ∧ f.lawfullyApproved = .established) ∨
         (f.overFiveYears = .established ∧ f.lawfullyApproved = .established ∧
           f.reReviewConsented = .established))) ∧
    (unlawfulStart107 f = .undetermined ↔
      ¬ (f.startsConstruction = .established ∧
          (f.lawfullyApproved = .negated ∨
           (f.overFiveYears = .established ∧ f.reReviewConsented = .negated))) ∧
      ¬ (f.startsConstruction = .negated ∨
          ((f.overFiveYears = .negated ∧ f.lawfullyApproved = .established) ∨
           (f.overFiveYears = .established ∧ f.lawfullyApproved = .established ∧
             f.reReviewConsented = .established)))) := by
  cases hs : f.startsConstruction <;> cases ho : f.overFiveYears <;>
    cases hl : f.lawfullyApproved <;> cases hr : f.reReviewConsented <;>
      simp [unlawfulStart107, mayStart107, hs, ho, hl, hr,
        FactStatus.and, FactStatus.or, FactStatus.not]

/-- 三项候选均不进入现行规则集。防误报；不作为缺陷入库；待法学复核。 -/
theorem readingCandidates_pending :
    (readingCandidatesModel.expected ()).all (fun c => c.status = .unverified) = true ∧
    strictCandidate.isCurrent = false ∧ deemedCandidate.isCurrent = false ∧
    openCandidate.isCurrent = false := by
  simp [readingCandidatesModel, readingCandidates, strictCandidate, deemedCandidate, openCandidate,
    Interpretation.Candidate.isCurrent, Interpretation.CandidateStatus.inCurrentRuleSet]

/-- 合成逾期未通知样本，仅用于对照计算。 -/
@[legal_auxiliary "合成对照样本，不是独立法律规则"]
def overdueWitness : ReReviewFacts :=
  { overFiveYears := .established, submitted := .established,
    receivedByOriginal := .established, receivedDay := some 100,
    observedDay := some 111, noticeDay := none, reReviewConsented := .negated,
    lawfullyApproved := .established, startsConstruction := .negated }

private theorem overdueWitness_notice :
    noticeOverdue (some 100) (some 111) none = .established := by
  decide

private theorem overdueWitness_domain :
    overdueWitness.overFiveYears = .established ∧
    overdueWitness.submitted = .established ∧
    overdueWitness.receivedByOriginal = .established ∧
    overdueWitness.reReviewConsented = .negated ∧
    noticeOverdue overdueWitness.receivedDay overdueWitness.observedDay
      overdueWitness.noticeDay = .established := by
  decide

/-- 逾期未通知场景：字面、拟制与未定三种读法分别给出不同许可状态。
防误报；不作为缺陷入库；待法学复核。 -/
theorem overdue_notice_reading_contrast :
    mayStartLiteral overdueWitness = .negated ∧
    mayStartDeemed overdueWitness = .established ∧
    mayStartOpen overdueWitness = .undetermined ∧
    mayStart107 overdueWitness = .negated := by
  simp [mayStartLiteral, mayStartDeemed, mayStartOpen, mayStart107,
    overdueWitness, noticeOverdue, FactStatus.or, FactStatus.and,
    FactStatus.not, FactStatus.all, FactStatus.ofBool]

/-- 在逾期未通知域上，字面读法与拟制读法对是否可开工给出相反判定。
防误报；不作为缺陷入库；待法学复核。 -/
theorem overdue_readings_disagree :
    DisagreeOn
      (fun f : ReReviewFacts =>
        f.overFiveYears = .established ∧ f.submitted = .established ∧
        f.receivedByOriginal = .established ∧ f.reReviewConsented = .negated ∧
        noticeOverdue f.receivedDay f.observedDay f.noticeDay = .established)
      strictCandidate.holds deemedCandidate.holds := by
  refine ⟨overdueWitness, overdueWitness_domain, Or.inr ⟨?_, ?_⟩⟩
  · simp [deemedCandidate, mayStartDeemed, overdueWitness, overdueWitness_notice,
      FactStatus.or, FactStatus.and, FactStatus.all]
  · intro h
    simp [strictCandidate, mayStartLiteral, overdueWitness] at h

/-- 在逾期未通知域上，拟制读法与效果未定读法亦不一致：两者都回答
“是否允许开工”这一相同问题，拟制读法成立而效果未定读法不成立。
防误报；不作为缺陷入库；待法学复核。 -/
theorem open_readings_disagree :
    DisagreeOn
      (fun f : ReReviewFacts =>
        f.overFiveYears = .established ∧ f.submitted = .established ∧
        f.receivedByOriginal = .established ∧ f.reReviewConsented = .negated ∧
        noticeOverdue f.receivedDay f.observedDay f.noticeDay = .established)
      deemedCandidate.holds openCandidate.holds := by
  refine ⟨overdueWitness, overdueWitness_domain, Or.inl ⟨?_, ?_⟩⟩
  · simp [deemedCandidate, mayStartDeemed, overdueWitness, noticeOverdue,
      FactStatus.or, FactStatus.and, FactStatus.all, FactStatus.ofBool]
  · intro h
    simp [openCandidate, mayStartOpen, overdueWitness, noticeOverdue,
      FactStatus.and, FactStatus.not, FactStatus.all, FactStatus.ofBool] at h

end CnLaw.Semantics.EcologicalCode
