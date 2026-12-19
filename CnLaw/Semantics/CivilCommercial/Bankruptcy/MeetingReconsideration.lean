import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国企业破产法》第64条第2、3款、第65条、第66条

2006年8月27日通过，2007年6月1日起施行（全国骨架
`CnLawNational.S.CivilCommercial.S020`，`cn_03_020`，版本 `2007-06-01`）。
公开官方文本：
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_d60b9e67b65240e4a739143cca5b57a6.html

第64条第1款的表决门槛已由既有 `Basic.lean` 建模，本模块不重复其结论；
既有 `Meeting.lean` 覆盖第62、63条会议召集与通知排期，与本模块互补。本模块
核验第64条第2、3款的决议撤销请求期间与约束力、第65条法院裁定事项与通知方式，
以及第66条复议申请人门槛和十五日起算。对应待复核线索 `0e2d72cafb75`。

日期均以同一日序表示；十五日窗口按“自起算日起十五日内”作末日含本的整数日序
比较（`start ≤ applied ≤ start + 15`），不处理届满日节假日顺延，也不推断实际
送达、是否知悉或复议结果。申请人门槛用非负整数“分”精确比较，无财产担保债权
总额为零或低于本人债权额时保留未定，不静默视为满足或否定。各候选起算解释并列
保存为待法学复核的开放假设，不认定立法瑕疵或有权解释。
-/

namespace CnLaw.Semantics.Bankruptcy.MeetingReconsideration

open CnLaw CnLaw.Organization

/-! ## 第64条第2、3款：撤销决议请求与决议约束力 -/

@[legal_source] def art64p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_020", "2007-06-01", 64, "2"⟩
  quotation := "债权人认为债权人会议的决议违反法律规定，损害其利益的，可以自债权人会议作出决议之日起十五日内，请求人民法院裁定撤销该决议，责令债权人会议依法重新作出决议。"

@[legal_source] def art64p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_020", "2007-06-01", 64, "3"⟩
  quotation := "债权人会议的决议，对于全体债权人均有约束力。"

/-- 第64条第2款请求撤销决议的实体条件与十五日期间输入。 -/
@[legal_model] structure ResolutionChallenge where
  /-- 请求人为债权人。 -/
  creditor : FactStatus
  /-- 认为决议违反法律规定。 -/
  violation : FactStatus
  /-- 认为决议损害其利益。 -/
  harm : FactStatus
  /-- 债权人会议作出决议之日；未知为 none。 -/
  resolutionDay : Option Nat
  /-- 请求人民法院裁定撤销之日；尚未提出为 none。 -/
  requestDay : Option Nat

/-- 第64条第2款的三项实体前提，任一被否定即不成立。 -/
@[legal_model] def resolutionChallengeGrounds (f : ResolutionChallenge) : FactStatus :=
  FactStatus.all [f.creditor, f.violation, f.harm]

/-- 第64条第2款的十五日请求期间；起算日或请求日缺失保留未定。 -/
@[legal_model] def timelyChallenge (f : ResolutionChallenge) : FactStatus :=
  match f.resolutionDay, f.requestDay with
  | some r, some q =>
      if q < r then .undetermined
      else FactStatus.ofBool (decide (q ≤ r + 15))
  | _, _ => .undetermined

@[legal_model] def resolutionChallengeBinding :
    LegalModel ((ResolutionChallenge → FactStatus) × (ResolutionChallenge → FactStatus)) :=
  ⟨{ source := art64p2, methods := [.literal, .systematic]
     supporting := [⟨art64p3, .relatedProvision, "决议对全体债权人有约束力，故撤销请求须受法定期间约束。"⟩]
     conclusion := "请求人须为债权人，且主张决议违法并损害其利益；期间自会议作出决议之日起十五日。"
     scopeNote := "仅核验第2款撤销请求的实体前提与期间，不判断法院是否撤销或重新决议；第1款表决门槛见 Basic.lean。"
     assumptions := ["日期以同一日序表示；十五日末日含本，不计节假日顺延。"]
     externalFacts := ["债权人身份、决议违法及损害事实、决议作出日与实际请求日。"] },
   (resolutionChallengeGrounds, timelyChallenge)⟩

theorem resolutionChallengeGrounds_iff (f : ResolutionChallenge) :
    resolutionChallengeGrounds f = .established ↔
      f.creditor = .established ∧ f.violation = .established ∧ f.harm = .established := by
  simp [resolutionChallengeGrounds, FactStatus.all_eq_established_iff]

theorem timelyChallenge_iff (f : ResolutionChallenge) (r q : Nat)
    (hr : f.resolutionDay = some r) (hq : f.requestDay = some q) (hqr : r ≤ q) :
    timelyChallenge f = .established ↔ q ≤ r + 15 := by
  by_cases h : q ≤ r + 15
  · simp [timelyChallenge, hr, hq, Nat.not_lt.mpr hqr, h, FactStatus.ofBool]
  · simp [timelyChallenge, hr, hq, Nat.not_lt.mpr hqr, h, FactStatus.ofBool]

theorem resolution_challenge_boundaries :
    let base : ResolutionChallenge :=
      { creditor := .established, violation := .established, harm := .established,
        resolutionDay := some 1, requestDay := some 16 }
    timelyChallenge base = .established ∧
    timelyChallenge { base with requestDay := some 17 } = .negated ∧
    timelyChallenge { base with requestDay := some 0 } = .undetermined := by
  decide

/-! ## 第65条：法院裁定事项与宣布/另行通知方式 -/

@[legal_source] def art65p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_020", "2007-06-01", 65, "1"⟩
  quotation := "本法第六十一条第一款第八项、第九项所列事项，经债权人会议表决未通过的，由人民法院裁定。"

@[legal_source] def art65p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_020", "2007-06-01", 65, "2"⟩
  quotation := "本法第六十一条第一款第十项所列事项，经债权人会议二次表决仍未通过的，由人民法院裁定。"

@[legal_source] def art65p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_020", "2007-06-01", 65, "3"⟩
  quotation := "对前两款规定的裁定，人民法院可以在债权人会议上宣布或者另行通知债权人。"

/-- 第65条两条法院裁定路径的已查事实；未查清的表决事实保留未定。 -/
@[legal_model] structure RulingTrigger where
  /-- 第61条第1款第8、9项事项经表决未通过。 -/
  item8Or9VoteFailed : FactStatus
  /-- 第61条第1款第10项事项经二次表决仍未通过。 -/
  item10SecondVoteFailed : FactStatus

/-- 两条路径择一满足即触发法院裁定；不额外要求二次表决适用于第8、9项。 -/
@[legal_model] def courtRulingTriggered (r : RulingTrigger) : FactStatus :=
  r.item8Or9VoteFailed.or r.item10SecondVoteFailed

@[legal_model] def rulingTriggerBinding : LegalModel (RulingTrigger → FactStatus) :=
  ⟨{ source := art65p1, methods := [.literal, .systematic]
     supporting := [⟨art65p2, .relatedProvision, "第10项须经二次表决仍未通过，另由法院裁定。"⟩]
     conclusion := "第8、9项表决未通过，或第10项二次表决仍未通过，任一情形由法院裁定。"
     scopeNote := "仅判断法院裁定触发条件，不判断具体事项归属、表决程序合法性或裁定内容。"
     externalFacts := ["事项是否属于第61条第1款第8、9、10项，表决次数与结果。"] },
   courtRulingTriggered⟩

theorem courtRulingTriggered_iff (r : RulingTrigger) :
    courtRulingTriggered r = .established ↔
      r.item8Or9VoteFailed = .established ∨ r.item10SecondVoteFailed = .established := by
  rcases r with ⟨a, b⟩
  cases a <;> cases b <;> simp [courtRulingTriggered, FactStatus.or]

/-! ## 第66条：复议申请人门槛与两种起算候选 -/

@[legal_source] def art66 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_020", "2007-06-01", 66, "1"⟩
  quotation := "债权人对人民法院依照本法第六十五条第一款作出的裁定不服的，债权额占无财产担保债权总额二分之一以上的债权人对人民法院依照本法第六十五条第二款作出的裁定不服的，可以自裁定宣布之日或者收到通知之日起十五日内向该人民法院申请复议。复议期间不停止裁定的执行。"

/-- 第66条复议资格与起算事实。 -/
@[legal_model] structure ReconsiderationFacts where
  /-- 裁定依第65条第2款作出（第61条第1款第10项二次表决仍未通过）；false 为第1款。 -/
  secondParagraph : Bool
  /-- 申请人为第66条所称债权人。 -/
  creditor : FactStatus
  /-- 对裁定不服。 -/
  dissatisfied : FactStatus
  /-- 法院在债权人会议上宣布裁定的日期；未宣布为 none。 -/
  announcedAtMeetingDay : Option Nat
  /-- 债权人实际出席该次债权人会议。 -/
  attendedMeeting : FactStatus
  /-- 债权人另行收到法院通知的日期；未收到为 none。 -/
  receivedNoticeDay : Option Nat
  /-- 债权人实际知悉裁定的日期；未知为 none。 -/
  knewDay : Option Nat
  /-- 向法院申请复议的日期；尚未申请为 none。 -/
  appliedDay : Option Nat
  /-- 该债权人的无财产担保债权额（分）。 -/
  claimFen : Nat
  /-- 无财产担保债权总额（分）；用于第2款裁定申请门槛。 -/
  totalUnsecuredFen : Nat

/-- 第65条第2款裁定的复议门槛：债权额占无财产担保债权总额二分之一以上。
总额为零或低于本人债权额时保留未定；恰好二分之一含本。 -/
@[legal_model] def secondParagraphThreshold (claimFen totalUnsecuredFen : Nat) : FactStatus :=
  if totalUnsecuredFen = 0 ∨ totalUnsecuredFen < claimFen then .undetermined
  else FactStatus.ofBool (decide (totalUnsecuredFen ≤ 2 * claimFen))

/-- 第66条申请人资格：第1款裁定不设债权额门槛；第2款裁定须达到二分之一门槛。 -/
@[legal_model] def applicantEligible (f : ReconsiderationFacts) : FactStatus :=
  let threshold : FactStatus :=
    if f.secondParagraph then
      secondParagraphThreshold f.claimFen f.totalUnsecuredFen
    else
      .established
  FactStatus.all [f.creditor, f.dissatisfied, threshold]

/-- 字面起算：只要法院在会议上宣布裁定，即从宣布日起算，不区分是否出席或另行通知；
未在会议宣布时才从另行通知收到日起算。 -/
@[legal_model] def literalStartDay (f : ReconsiderationFacts) : Option Nat :=
  match f.announcedAtMeetingDay with
  | some d => some d
  | none => f.receivedNoticeDay

/-- 保护性起算候选：出席者从会议宣布或收到通知起算；缺席且未获另行通知者从
实际收到通知或知悉日起算。知悉日必须依附于已宣布的裁定且不得早于宣布日；
出席状态未查明时，只有宣布日与通知日一致（或未宣布）才确定起算日，否则保留未定，
以保证三值信息单调。 -/
@[legal_model] def protectiveStartDay (f : ReconsiderationFacts) : Option Nat :=
  match f.attendedMeeting with
  | .established =>
      match f.announcedAtMeetingDay with
      | some d => some d
      | none => f.receivedNoticeDay
  | .negated =>
      match f.receivedNoticeDay with
      | some d => some d
      | none =>
          match f.announcedAtMeetingDay, f.knewDay with
          | some a, some k => if a ≤ k then some k else none
          | _, _ => none
  | .undetermined =>
      match f.announcedAtMeetingDay with
      | none => f.receivedNoticeDay
      | some a =>
          match f.receivedNoticeDay with
          | some d => if d = a then some d else none
          | none => none

/-- 把起算日、申请日与给定日数窗口转换为三值判断；任何日期未核定为 none 时保留未定。
纯日期比较辅助，不含法定期间常量。 -/
@[legal_auxiliary "通用日数窗口的纯日期比较，不是独立法律规则。"]
def timelyFrom (windowDays : Nat) (start applied : Option Nat) : FactStatus :=
  match start, applied with
  | some s, some q =>
      if q < s then .undetermined
      else FactStatus.ofBool (decide (q ≤ s + windowDays))
  | _, _ => .undetermined

/-- 字面起算下的复议期间判断。 -/
@[legal_model] def timelyLiteral (f : ReconsiderationFacts) : FactStatus :=
  timelyFrom 15 (literalStartDay f) f.appliedDay

/-- 保护性起算候选下的复议期间判断。 -/
@[legal_model] def timelyProtective (f : ReconsiderationFacts) : FactStatus :=
  timelyFrom 15 (protectiveStartDay f) f.appliedDay

/-- 第65条第3款途径之一：法院在会议上宣布裁定时，字面起算从会议宣布日起算；
是否另行通知不影响该字面路径。 -/
theorem announcement_without_separate_notice (f : ReconsiderationFacts) (a : Nat)
    (hAnn : f.announcedAtMeetingDay = some a) :
    literalStartDay f = some a := by
  simp [literalStartDay, hAnn]

/-- 第65条第3款途径之二：未在会议宣布而另行通知时，字面起算从收到通知日起算。 -/
theorem separate_notice_without_announcement (f : ReconsiderationFacts) (n : Nat)
    (hAnn : f.announcedAtMeetingDay = none)
    (hRecv : f.receivedNoticeDay = some n) :
    literalStartDay f = some n := by
  simp [literalStartDay, hAnn, hRecv]

@[legal_model] def reconsiderationEvaluation (f : ReconsiderationFacts) :
    FactStatus × FactStatus × FactStatus :=
  (applicantEligible f, timelyLiteral f, timelyProtective f)

@[legal_model] def reconsiderationBinding :
    LegalModel (ReconsiderationFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := art66, methods := [.literal, .systematic]
     supporting :=
       [⟨art65p1, .relatedProvision, "第1款裁定对应第66条前段：债权人对裁定不服即可申请复议。"⟩,
        ⟨art65p2, .relatedProvision, "第2款裁定对应第66条中段：须达到无财产担保债权总额二分之一以上。"⟩,
        ⟨art65p3, .relatedProvision, "法院可在会议上宣布或另行通知，形成缺席且未受通知者的起算争议。"⟩]
     conclusion := "第1款裁定复议申请人不设债权额门槛；第2款裁定须债权额占无财产担保债权总额二分之一以上。期间自裁定宣布之日或收到通知之日起十五日；缺席未受通知者的起算并列为字面与保护候选。"
     scopeNote := "仅核验申请人资格与日期窗口，不判断送达推定、逾期后果、复议期间停止执行或复议结果；不认定立法缺陷。"
     assumptions := ["日期以同一日序表示；十五日末日含本，不计节假日顺延。"]
     externalFacts := ["裁定依据第65条第1或2款、债权人身份与不服事实、会议宣布日、实际出席、另行收到通知日、知悉日、申请日、债权额与无担保债权总额。"] },
   reconsiderationEvaluation⟩

theorem secondParagraphThreshold_iff (claimFen totalUnsecuredFen : Nat) :
    secondParagraphThreshold claimFen totalUnsecuredFen = .established ↔
      0 < totalUnsecuredFen ∧ claimFen ≤ totalUnsecuredFen ∧
        totalUnsecuredFen ≤ 2 * claimFen := by
  unfold secondParagraphThreshold
  by_cases hbad : totalUnsecuredFen = 0 ∨ totalUnsecuredFen < claimFen
  · have hrhs : ¬ (0 < totalUnsecuredFen ∧ claimFen ≤ totalUnsecuredFen ∧
        totalUnsecuredFen ≤ 2 * claimFen) := by
      rcases hbad with h0 | hlt <;> omega
    simp [hbad, hrhs]
  · have hle : claimFen ≤ totalUnsecuredFen := by omega
    by_cases hhalf : totalUnsecuredFen ≤ 2 * claimFen
    · constructor
      · intro _; exact ⟨by omega, hle, hhalf⟩
      · intro _; simp [hbad, hhalf, FactStatus.ofBool]
    · have hrhs : ¬ (0 < totalUnsecuredFen ∧ claimFen ≤ totalUnsecuredFen ∧
          totalUnsecuredFen ≤ 2 * claimFen) := by omega
      constructor
      · intro h
        simp [hbad, hhalf, FactStatus.ofBool] at h
      · intro h; exact absurd h hrhs

theorem applicantEligible_iff (f : ReconsiderationFacts) :
    applicantEligible f = .established ↔
      f.creditor = .established ∧ f.dissatisfied = .established ∧
      (f.secondParagraph = false ∨
        (0 < f.totalUnsecuredFen ∧ f.claimFen ≤ f.totalUnsecuredFen ∧
          f.totalUnsecuredFen ≤ 2 * f.claimFen)) := by
  unfold applicantEligible
  rw [FactStatus.all_eq_established_iff]
  by_cases h : f.secondParagraph = true
  · simp [h, secondParagraphThreshold_iff]
  · have hfalse : f.secondParagraph = false := by
      cases hb : f.secondParagraph <;> simp_all
    simp [hfalse]

theorem first_paragraph_eligibility (f : ReconsiderationFacts)
    (h : f.secondParagraph = false) :
    applicantEligible f = .established ↔
      f.creditor = .established ∧ f.dissatisfied = .established := by
  rw [applicantEligible_iff]
  simp [h]

theorem second_paragraph_eligibility (f : ReconsiderationFacts)
    (h : f.secondParagraph = true) :
    applicantEligible f = .established ↔
      f.creditor = .established ∧ f.dissatisfied = .established ∧
        0 < f.totalUnsecuredFen ∧ f.claimFen ≤ f.totalUnsecuredFen ∧
        f.totalUnsecuredFen ≤ 2 * f.claimFen := by
  rw [applicantEligible_iff]
  simp [h]

theorem half_threshold_boundary (claimFen : Nat) (hclaim : 0 < claimFen) :
    secondParagraphThreshold claimFen (2 * claimFen) = .established ∧
    secondParagraphThreshold claimFen (2 * claimFen + 1) = .negated := by
  constructor
  · exact (secondParagraphThreshold_iff claimFen (2 * claimFen)).2
      ⟨by omega, by omega, by omega⟩
  · unfold secondParagraphThreshold
    have hfalse : decide (2 * claimFen + 1 ≤ 2 * claimFen) = false := by
      apply decide_eq_false
      omega
    split
    · rename_i h
      exact absurd h (by omega)
    · rw [hfalse]
      rfl

theorem threshold_examples :
    secondParagraphThreshold 50 100 = .established ∧
    secondParagraphThreshold 49 100 = .negated ∧
    secondParagraphThreshold 40 100 = .negated ∧
    secondParagraphThreshold 0 0 = .undetermined := by
  decide

/-- 缺席且未收到另行通知的债权人：若会议宣布后十五日已过其才知悉并在知悉日申请，
字面起算已经逾期，保护性起算仍在十五日内。 -/
theorem unnotified_absent_literal_vs_protective (f : ReconsiderationFacts)
    (a k q : Nat)
    (hAbsent : f.attendedMeeting = .negated)
    (hNoNotice : f.receivedNoticeDay = none)
    (hAnn : f.announcedAtMeetingDay = some a)
    (hKnew : f.knewDay = some k)
    (hApplied : f.appliedDay = some q)
    (hLater : a + 15 < k)
    (hkq : k ≤ q) (hqk : q ≤ k + 15) :
    timelyLiteral f = .negated ∧ timelyProtective f = .established := by
  have hgt : a + 15 < q := by omega
  have hlit_not : ¬ q ≤ a + 15 := Nat.not_le.mpr hgt
  have hlit_nlt : ¬ q < a := by omega
  have hprot_nlt : ¬ q < k := Nat.not_lt.mpr hkq
  constructor
  · simp [timelyLiteral, timelyFrom, literalStartDay, hAnn, hApplied, hlit_nlt,
      hlit_not, FactStatus.ofBool]
  · have hak : a ≤ k := by omega
    simp [timelyProtective, timelyFrom, protectiveStartDay, hAbsent, hNoNotice,
      hAnn, hKnew, hApplied, hprot_nlt, hqk, hak, FactStatus.ofBool]

/-- 合成算例：假设第65条第2款裁定于第1日（6月1日）会议宣布，债权人缺席且未收
另行通知，第20日（6月20日）知悉并申请；其债权60分占无担保总额100分之二分之一
以上。仅改变第2款/第1款路径门槛即影响申请人资格判断。 -/
theorem meeting_reconsideration_scenario :
    let f : ReconsiderationFacts :=
      { secondParagraph := true, creditor := .established, dissatisfied := .established,
        announcedAtMeetingDay := some 1, attendedMeeting := .negated,
        receivedNoticeDay := none, knewDay := some 20, appliedDay := some 20,
        claimFen := 60, totalUnsecuredFen := 100 }
    applicantEligible f = .established ∧
    timelyLiteral f = .negated ∧
    timelyProtective f = .established ∧
    applicantEligible { f with claimFen := 40 } = .negated := by
  decide

/-- 保护性起算的失序输入回归：既未宣布也未通知时不得凭知悉日单独起算；
知悉日早于宣布日的输入同样保留未定，避免非法日期返回肯定结论。 -/
theorem protective_start_fail_closed :
    let unknownNotice : ReconsiderationFacts :=
      { secondParagraph := false, creditor := .established, dissatisfied := .established,
        announcedAtMeetingDay := none, attendedMeeting := .negated,
        receivedNoticeDay := none, knewDay := some 20, appliedDay := some 20,
        claimFen := 100, totalUnsecuredFen := 200 }
    let beforeAnnouncement : ReconsiderationFacts :=
      { secondParagraph := false, creditor := .established, dissatisfied := .established,
        announcedAtMeetingDay := some 25, attendedMeeting := .negated,
        receivedNoticeDay := none, knewDay := some 10, appliedDay := some 15,
        claimFen := 100, totalUnsecuredFen := 200 }
    timelyProtective unknownNotice = .undetermined ∧
    timelyProtective beforeAnnouncement = .undetermined := by
  decide

@[legal_auxiliary "第66条文义起算的开放解释候选元数据，待法学复核，不认定为现行规则。"]
def literalReading : Interpretation.Candidate ReconsiderationFacts where
  id := "enterprise-bankruptcy-66-announcement-literal"
  provisionId := "cn_03_020#art66"
  methods := [.literal]
  basis :=
    { kind := .doctrinalOpinion
      sourceTitle := "《企业破产法》第66条“裁定宣布之日”文义候选"
      effectiveDate := some 20070601
      scopeNote := "按会议宣布日起算，未区分缺席且未收到通知的债权人；待法学复核。" }
  status := .unverified
  applies := fun f => applicantEligible f = .established
  holds := fun f => timelyLiteral f = .established

@[legal_auxiliary "第66条缺席且未获通知者的开放解释候选元数据，待法学复核，不认定为现行规则。"]
def protectiveReading : Interpretation.Candidate ReconsiderationFacts where
  id := "enterprise-bankruptcy-66-notice-or-knowledge"
  provisionId := "cn_03_020#art66"
  methods := [.systematic, .purposive]
  basis :=
    { kind := .doctrinalOpinion
      sourceTitle := "《企业破产法》第65条第3款、第66条通知与救济衔接候选"
      effectiveDate := some 20070601
      scopeNote := "主张缺席且未获另行通知者自收到通知或实际知悉日起算；待法学复核。" }
  status := .unverified
  applies := fun f => applicantEligible f = .established
  holds := fun f => timelyProtective f = .established

theorem candidate_status_and_holds (f : ReconsiderationFacts) :
    literalReading.isCurrent = false ∧ protectiveReading.isCurrent = false ∧
    (literalReading.holds f ↔ timelyLiteral f = .established) ∧
    (protectiveReading.holds f ↔ timelyProtective f = .established) := by
  simp [literalReading, protectiveReading, Interpretation.Candidate.isCurrent,
    Interpretation.CandidateStatus.inCurrentRuleSet, timelyLiteral, timelyProtective]

theorem candidate_readings_disagree :
    Interpretation.DisagreeOn
      literalReading.applies literalReading.holds protectiveReading.holds := by
  let witness : ReconsiderationFacts :=
    { secondParagraph := false, creditor := .established, dissatisfied := .established,
      announcedAtMeetingDay := some 1, attendedMeeting := .negated,
      receivedNoticeDay := none, knewDay := some 20, appliedDay := some 20,
      claimFen := 100, totalUnsecuredFen := 200 }
  refine ⟨witness, ?_, ?_⟩
  · simp [literalReading, applicantEligible, witness]
  right
  constructor
  · simp [literalReading, timelyLiteral, timelyFrom, literalStartDay, witness]
  · simp [protectiveReading, timelyProtective, timelyFrom, protectiveStartDay, witness]

end CnLaw.Semantics.Bankruptcy.MeetingReconsideration
