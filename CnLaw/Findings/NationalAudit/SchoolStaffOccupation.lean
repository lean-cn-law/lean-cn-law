import CnLaw.Semantics.Criminal.GeneralProvisions.SentencingBridgesAndSpecialStatutes
import CnLaw.Semantics.Criminal.Sentencing.OccupationalBan
import CnLaw.Semantics.Social.MinorsProtection.Safeguards
import CnLaw.Semantics.Social.MinorsProtectionLaw.GeneralProvisions

/-!
复核 7787f7ed5987。两高、教育部《关于落实从业禁止制度的意见》第三、九条。
固定为已认定教职员工犯罪，只查密切接触未成年人的工作。其他岗位另核。
区分本案犯罪、招聘时发现的违法犯罪记录和在职时发现的行为。三者的证据分别输入。
-/
namespace CnLaw.Findings.NationalAudit.SchoolStaffOccupation

open CnLaw.Organization
open CnLaw.Semantics.Criminal.GeneralProvisions.SentencingBridgesAndSpecialStatutes
open CnLaw.Semantics.Criminal.Sentencing.OccupationalBan
open CnLaw.Semantics.MinorsProtection.Safeguards
open CnLaw.Semantics.Social.MinorsProtectionLaw.GeneralProvisions

/-- 输入为本案经核实的犯罪类别，最后一类须另作同类性判断。
    返回第三条第一款应当判决禁止从事密切接触未成年人工作的条件是否具备。 -/
def special (crime : Conduct → FactStatus) : FactStatus :=
  FactStatus.any (conducts.expected.map crime)

/-- 一般职业禁止仍须查其他特别规定。不能用本案分类覆盖原先查明的限制。 -/
def general (crime : Conduct → FactStatus) (f : OccupationalBanFacts) : OccupationalBanFacts :=
  { f with otherLawOrAdminRegOverrides := (special crime).or f.otherLawOrAdminRegOverrides }

theorem special_iff (c : Conduct → FactStatus) :
    special c = .established ↔
      c .sexual = .established ∨ c .abuse = .established ∨ c .trafficking = .established ∨
      c .violence = .established ∨ c .comparable = .established := by
  simp [special, conducts, FactStatus.any, FactStatus.or_eq_established_iff]

theorem other_crime_iff (c : Conduct → FactStatus) :
    special c = .negated ↔
      c .sexual = .negated ∧ c .abuse = .negated ∧ c .trafficking = .negated ∧
      c .violence = .negated ∧ c .comparable = .negated := by
  simp [special, conducts, FactStatus.any, FactStatus.or_eq_negated_iff]

private theorem apply_override (a b d : FactStatus) :
    (a.or b).not.and d = a.not.and (b.not.and d) := by
  cases a <;> cases b <;> cases d <;> rfl

theorem general_status (c : Conduct → FactStatus) (f : OccupationalBanFacts) :
    art37_1OrderApplicable.expected (general c f) =
      (special c).not.and (art37_1OrderApplicable.expected f) := by
  simp [art37_1OrderApplicable, general, FactStatus.all, apply_override]

theorem general_iff (c : Conduct → FactStatus) (f : OccupationalBanFacts) :
    art37_1OrderApplicable.expected (general c f) = .established ↔
      special c = .negated ∧ art37_1OrderApplicable.expected f = .established := by
  rw [general_status, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem incomplete_classification (c : Conduct → FactStatus) (f : OccupationalBanFacts)
    (hc : special c = .undetermined) :
    art37_1OrderApplicable.expected (general c f) =
      if art37_1OrderApplicable.expected f = .negated then .negated else .undetermined := by
  rw [general_status, hc]
  cases art37_1OrderApplicable.expected f <;> rfl

/-- 特别规定命中时，一般职业禁止的三种算法一概不给窗口。 -/
theorem special_excludes_all_dates (c : Conduct → FactStatus) (f : OccupationalBanFacts)
    (hc : special c = .established) :
    art37_1OrderApplicable.expected (general c f) = .negated ∧
    art37_1LiteralStartWindow.expected (general c f) = none ∧
    ∀ b, art37_1ProbationBridgedWindow.expected b (general c f) = none := by
  have h : art37_1OrderApplicable.expected (general c f) = .negated := by
    rw [general_status, hc]; rfl
  simp [h, art37_1LiteralStartWindow, art37_1ProbationBridgedWindow]

/-- 文义无起算点且两种补正都有起算点，恰在哪些材料上出现？
    这里只比较现有窗口函数的返回值。日期标号和第 76、77 条结案事实均由外部核实。 -/
theorem gap_iff (c : Conduct → FactStatus) (f : OccupationalBanFacts) :
    (art37_1LiteralStartWindow.expected (general c f) = none ∧
      (art37_1ProbationBridgedWindow.expected true (general c f)).isSome = true ∧
      (art37_1ProbationBridgedWindow.expected false (general c f)).isSome = true) ↔
    special c = .negated ∧ art37_1OrderApplicable.expected f = .established ∧
      f.anchorOutcome = some .probationCompletedNoExecution ∧
      f.probationEffectiveDay.isSome = true ∧ f.probationExpiryDay.isSome = true := by
  conv =>
    rhs
    rw [← and_assoc, ← general_iff]
  by_cases h : art37_1OrderApplicable.expected (general c f) = .established
  · obtain ⟨m, hm, _⟩ := ((art37_1Order_and_violation_iff (general c f)).2.1.mp h).2.2.2.2.2
    simp only [art37_1LiteralStartWindow, art37_1ProbationBridgedWindow, h, hm]
    change f.proposedBanMonths = some m at hm
    cases hk : f.anchorOutcome with
    | none => simp [general, hk, hm]
    | some kind =>
      cases kind <;> cases hd : f.executionOrParoleDay <;> simp [general, hk, hd, hm]
  · simp [art37_1LiteralStartWindow, art37_1ProbationBridgedWindow, h]

/-- 比较整年拟定的期限。未把一般职业禁止的上限用于特别规定。 -/
theorem years_match_months (n : Nat) :
    occupationalBanTermModel.expected n = art37_1DurationMonthsValid (12 * n) := by
  rw [occupationalBanTerm_exact]
  unfold art37_1DurationMonthsValid
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

/-- 招聘和在职两个阶段分别输入。第 130 条第 1 项查单位，第 62 条查记录或行为。 -/
def hiring (u : CloseContactUnitInput) (record : Conduct → FactStatus) :=
  recruitment.expected (isCloseContactUnit.expected u) record

def employed (u : CloseContactUnitInput) (query other : FactStatus) :=
  staff.expected (isCloseContactUnit.expected u) query other

/-- 招聘查的是发现的违法犯罪记录。输入虽与法庭分类同形，但要求的证据不同。 -/
theorem hiring_evidence (u : CloseContactUnitInput) (record : Conduct → FactStatus)
    (hu : isCloseContactUnit.expected u = .established) :
    hiring u record = (.established, FactStatus.any (conducts.expected.map record)) := by
  unfold hiring
  rw [hu]
  rfl

theorem hiring_bar_iff (u : CloseContactUnitInput) (record : Conduct → FactStatus) :
    hiring u record = (.established, .established) ↔
      isCloseContactUnit.expected u = .established ∧
      (record .sexual = .established ∨ record .abuse = .established ∨
       record .trafficking = .established ∨ record .violence = .established ∨
       record .comparable = .established) := by
  unfold hiring
  cases isCloseContactUnit.expected u with
  | established => simpa using hiring_bar record
  | negated | undetermined => exact iff_of_false (by intro h; cases h) (by simp)

theorem annual_and_dismissal_iff (u : CloseContactUnitInput) (query other : FactStatus) :
    employed u query other = (.established, .established) ↔
      isCloseContactUnit.expected u = .established ∧
      (query = .established ∨ other = .established) := by
  unfold employed
  rw [staff_status]
  cases isCloseContactUnit.expected u <;> cases query <;> cases other <;> decide

/-- 针对招聘单位已经查到的记录区分违法和犯罪。两者均限第 62 条所指行为。 -/
def records (administrative criminal : Conduct → FactStatus) (kind : Conduct) : FactStatus :=
  (administrative kind).or (criminal kind)

theorem either_record_suffices (u : CloseContactUnitInput)
    (a b : Conduct → FactStatus) :
    hiring u (records a b) = (.established, .established) ↔
      isCloseContactUnit.expected u = .established ∧
      ∃ kind, a kind = .established ∨ b kind = .established := by
  rw [hiring_bar_iff]
  simp only [records, FactStatus.or_eq_established_iff]
  apply and_congr_right
  intro _
  constructor
  · rintro (h | h | h | h | h)
    · exact ⟨.sexual, h⟩
    · exact ⟨.abuse, h⟩
    · exact ⟨.trafficking, h⟩
    · exact ⟨.violence, h⟩
    · exact ⟨.comparable, h⟩
  · rintro ⟨k, h⟩
    cases k <;> simp [h]

/-- 密切接触单位有年度查询义务。查询没有发现，另有途径查明行为时仍应及时解聘。 -/
theorem independent_discovery (u : CloseContactUnitInput)
    (h : isCloseContactUnit.expected u = .established) :
    employed u .negated .established = (.established, .established) ∧
    employed u .negated .undetermined = (.established, .undetermined) := by
  unfold employed
  rw [h]
  exact ⟨rfl, rfl⟩

/-- 学校行政人员属于《意见》第九条的教职员工。这里以普通中学作为招聘单位。 -/
def school : CloseContactUnitInput :=
  ⟨.established, .negated, .negated, .negated, .negated, .negated, .negated, .negated⟩

def violenceOnly (found : FactStatus) : Conduct → FactStatus
  | .violence => found
  | _ => .negated

/-- 另无特别限制，拟核对三年一般职业禁止。假定第 76 条所需的结案事实均已查明。
    数字是判决确定日和期满日的外部标号。 -/
def recordOfCompletion : OccupationalBanFacts := {
  nexus := fun | .usedOccupationalConvenience => .established
               | .breachedSpecificOccupationalDuty => .negated
  exemptedUnderArt37 := .negated
  sentencedToCriminalPenalty := .established
  preventionNeed := .established
  otherLawOrAdminRegOverrides := .negated
  proposedBanMonths := some 36
  anchorOutcome := some .probationCompletedNoExecution
  executionOrParoleDay := none
  probationEffectiveDay := some 12
  probationExpiryDay := some 742
  violatedCourtBanDecision := .negated
  violationCircumstancesSerious := .negated }

/-- 两次都没有明列起算日。一案由特别规定处理，另一案才有两种补正候选。 -/
theorem no_window_two_reasons :
    let a := general (violenceOnly .established) recordOfCompletion
    let b := general (violenceOnly .negated) recordOfCompletion
    art37_1OrderApplicable.expected a = .negated ∧
    art37_1OrderApplicable.expected b = .established ∧
    art37_1LiteralStartWindow.expected a = none ∧
    art37_1LiteralStartWindow.expected b = none ∧
    art37_1ProbationBridgedWindow.expected false a = none ∧
    art37_1ProbationBridgedWindow.expected true a = none ∧
    art37_1ProbationBridgedWindow.expected false b = some (742, 36) ∧
    art37_1ProbationBridgedWindow.expected true b = some (12, 36) := by
  decide +kernel

/-- 只改变暴力伤害违法记录，五类犯罪记录均已排除。查询义务不随发现结果改变。 -/
theorem hiring_without_criminal_judgment :
    let check := fun v => hiring school (records (violenceOnly v) (fun _ => .negated))
    check .established = (.established, .established) ∧
    check .undetermined = (.established, .undetermined) ∧
    check .negated = (.established, .negated) := by
  decide +kernel

end CnLaw.Findings.NationalAudit.SchoolStaffOccupation
