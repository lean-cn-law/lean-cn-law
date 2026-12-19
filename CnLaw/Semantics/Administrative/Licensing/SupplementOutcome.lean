import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国行政许可法》第 32 条：补正逾期或补正后仍不齐的受理处理

全国骨架现行文本（`cn_04_043`，2019-04-23 施行，核对日期 2026-12-15）。
公开官方来源：国家法律法规数据库 https://flk.npc.gov.cn/

本模块核对统一缺陷线索 `a7ae4c60bb87` 所涉第 32 条补正逾期或补正后仍不齐的
受理处理空白，并建模紧邻的第 82 条期限计算规则以及第 32 条第 2 款书面凭证义务。
第 32 条五项及末款引文逐字核对国家法律法规数据库官方现行文本：
- 第（一）项：申请事项依法不需要取得行政许可的，应当即时告知申请人不受理；
- 第（二）项：申请事项依法不属于本行政机关职权范围的，应当即时作出不予受理决定并告知向有关行政机关申请；
- 第（三）项：申请材料存在可以当场更正的错误的，应当允许申请人当场更正；
- 第（四）项：材料不齐全或者不符合法定形式的，应当当场或者在五日内一次告知需要补正的全部内容，逾期不告知的，自收到申请材料之日起即为受理；
- 第（五）项：属于本行政机关职权范围，申请材料齐全、符合法定形式，或者申请人按照要求提交全部补正申请材料的，应当受理行政许可申请；
- 第 32 条第 2 款：受理或不予受理应出具加盖专用印章和注明日期的书面凭证。
- 第 82 条：本法规定的行政机关实施行政许可的期限以工作日计算，不含法定节假日。

共用口径：工作日以自然数工作日序号表示，不含法定节假日；收到日与观察日按闭区间
比较，五日期限末日为收件日加五，观察日超过该日为逾期。缺失日期或事实保留未定。
既有 `Licensing/Intake.lean` 为旧式模块，本模块不修改该文件，聚焦补正后的受理处理出口。
候选解释均为待法学复核的未定性线索，不进入现行规则集。
-/

namespace CnLaw.Semantics.Licensing.SupplementOutcome
open CnLaw CnLaw.Organization CnLaw.Interpretation

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem ofBool_decide_est (p : Prop) [Decidable p] :
    FactStatus.ofBool (decide p) = .established ↔ p := by
  by_cases h : p <;> simp [FactStatus.ofBool, h]

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem ofBool_est (b : Bool) :
    FactStatus.ofBool b = .established ↔ b = true := by
  cases b <;> simp [FactStatus.ofBool]

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem or_est_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem not_est_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-! ## 第 82 条：工作日期限计算 -/

@[legal_source] def art82 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_043", "2019-04-23", ArticleId.ordinary 82, "1"⟩
  quotation := "本法规定的行政机关实施行政许可的期限以工作日计算，不含法定节假日。"

/-- 以工作日序号比较期限：start 与 finish 均已换算为不含法定节假日的工作日序号。 -/
@[legal_model] def withinWorkingDays (limit : Nat)
    (start finish : Option Nat) : FactStatus :=
  match start, finish with
  | some s, some f =>
      .ofBool (decide (s ≤ f ∧ f ≤ s + limit))
  | _, _ => .undetermined

@[legal_model] def workdayModel :
    LegalModel (Nat → Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := art82
     methods := [.literal]
     conclusion := "行政许可期限以工作日计算，不含法定节假日；输入的工作日序号已排除节假日。"
     scopeNote := "仅核对工作日序号下的期限端点，不判断具体节假日日历及期限起算规则。"
     assumptions := ["start 与 finish 为按工作日折算后的自然数序号，起止端点均计入。"]
     externalFacts := ["起算工作日、届满工作日及实际事件日。"] },
   withinWorkingDays⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem withinWorkingDays_iff (limit s f : Nat) :
    withinWorkingDays limit (some s) (some f) = .established ↔
      s ≤ f ∧ f ≤ s + limit := by
  simp only [withinWorkingDays]
  exact ofBool_decide_est _

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem withinWorkingDays_unknown (limit : Nat) (s f : Option Nat) :
    withinWorkingDays limit s none = .undetermined ∧
    withinWorkingDays limit none f = .undetermined := by
  cases s <;> cases f <;> simp [withinWorkingDays]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem withinWorkingDays_boundary :
    withinWorkingDays 5 (some 10) (some 15) = .established ∧
    withinWorkingDays 5 (some 10) (some 16) = .negated := by
  decide

/-! ## 第 32 条第 2 款：受理或不予受理的书面凭证 -/

@[legal_source] def art32p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_043", "2019-04-23", ArticleId.ordinary 32, "2"⟩
  quotation := "行政机关受理或者不予受理行政许可申请，应当出具加盖本行政机关专用印章和注明日期的书面凭证。"

/-- 作出受理或不予受理处理时应出具书面凭证；未作决定时不由此款直接触发。 -/
@[legal_model] def receiptChain (decisionMade receiptIssued : FactStatus) : FactStatus :=
  decisionMade.not.or receiptIssued

@[legal_model] def receiptModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art32p2
     methods := [.literal]
     conclusion := "受理或者不予受理均应出具加盖专用印章并注明日期的书面凭证；处理尚未作出时不直接触发。"
     scopeNote := "仅核对书面凭证义务触发，不判断凭证形式瑕疵的具体后果。"
     externalFacts := ["是否已作出受理或不予受理处理、是否已出具书面凭证。"] },
   receiptChain⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem receiptChain_iff (d r : FactStatus) :
    receiptChain d r = .established ↔
      d = .negated ∨ r = .established := by
  unfold receiptChain
  rw [or_est_iff, not_est_iff]

/-! ## 第 32 条引言：补正逾期或补正后仍不齐的处理出口 -/

@[legal_source] def art32p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_043", "2019-04-23", ArticleId.ordinary 32, "1"⟩
  quotation := "行政机关对申请人提出的行政许可申请，应当根据下列情况分别作出处理："

@[legal_source] def art32p1_1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_043", "2019-04-23", ArticleId.ordinary 32, "1.1"⟩
  quotation := "（一）申请事项依法不需要取得行政许可的，应当即时告知申请人不受理；"

@[legal_source] def art32p1_2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_043", "2019-04-23", ArticleId.ordinary 32, "1.2"⟩
  quotation := "（二）申请事项依法不属于本行政机关职权范围的，应当即时作出不予受理的决定，并告知申请人向有关行政机关申请；"

@[legal_source] def art32p1_3 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_043", "2019-04-23", ArticleId.ordinary 32, "1.3"⟩
  quotation := "（三）申请材料存在可以当场更正的错误的，应当允许申请人当场更正；"

@[legal_source] def art32p1_4 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_043", "2019-04-23", ArticleId.ordinary 32, "1.4"⟩
  quotation := "（四）申请材料不齐全或者不符合法定形式的，应当当场或者在五日内一次告知申请人需要补正的全部内容，逾期不告知的，自收到申请材料之日起即为受理；"

@[legal_source] def art32p1_5 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_043", "2019-04-23", ArticleId.ordinary 32, "1.5"⟩
  quotation := "（五）申请事项属于本行政机关职权范围，申请材料齐全、符合法定形式，或者申请人按照本行政机关的要求提交全部补正申请材料的，应当受理行政许可申请。"

@[legal_model] structure IntakePreliminaryFacts where
  /-- 申请事项依法需要取得行政许可。 -/
  requiresLicense : FactStatus
  /-- 申请事项属于本行政机关职权范围。 -/
  withinAuthority : FactStatus
  /-- 行政机关已告知申请人向有关行政机关申请。 -/
  referralInformed : FactStatus
  /-- 申请材料存在可以当场更正的错误。 -/
  onSiteCorrectable : FactStatus
  /-- 行政机关允许申请人当场更正。 -/
  onSiteCorrectionPermitted : FactStatus

/-- 第（一）项：依法不需要取得行政许可时即时告知不受理的触发条件。 -/
@[legal_model] def noLicenseNoticeDue (f : IntakePreliminaryFacts) : FactStatus :=
  f.requiresLicense.not

/-- 第（二）项：属于职权范围则不触发告知另申请；不属于职权时应告知向有关行政机关申请。
本谓词只核对职权归属与是否转告，不检验原文“即时作出不予受理决定”的即时性。 -/
@[legal_model] def referralNoticeChain (f : IntakePreliminaryFacts) : FactStatus :=
  f.withinAuthority.or f.referralInformed

/-- 第（三）项：材料有可当场更正错误时应允许当场更正；无该错误时不由此项约束。 -/
@[legal_model] def onSiteCorrectionChain (f : IntakePreliminaryFacts) : FactStatus :=
  f.onSiteCorrectable.not.or f.onSiteCorrectionPermitted

@[legal_model] structure IntakePreliminaryOutcome where
  noLicenseNoticeDue : FactStatus
  referralCompliant : FactStatus
  onSiteCorrectionCompliant : FactStatus

@[legal_model] def intakePreliminaryStatus (f : IntakePreliminaryFacts) :
    IntakePreliminaryOutcome :=
  { noLicenseNoticeDue := noLicenseNoticeDue f
    referralCompliant := referralNoticeChain f
    onSiteCorrectionCompliant := onSiteCorrectionChain f }

@[legal_model] def intakePreliminaryModel :
    LegalModel (IntakePreliminaryFacts → IntakePreliminaryOutcome) :=
  ⟨{ source := art32p1
     supporting := [⟨art32p1_1, .relatedProvision, "第（一）项：依法不需要取得行政许可的即时告知不受理。"⟩,
       ⟨art32p1_2, .relatedProvision, "第（二）项：不属于职权范围的即时不予受理并告知向有关机关申请。"⟩,
       ⟨art32p1_3, .relatedProvision, "第（三）项：可以当场更正的错误应允许当场更正。"⟩,
       ⟨art32p1_4, .relatedProvision, "第（四）项：补正告知期限及逾期不告知的拟制受理。"⟩,
       ⟨art32p1_5, .relatedProvision, "第（五）项：职权范围内材料齐全或补正齐全应受理。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第 32 条五项分别规定不需要许可的即时告知、不属于职权的即时不予受理并告知另申请、可当场更正错误应允许当场更正、五工作日内一次告知补正及逾期拟制受理、以及符合条件的受理义务。"
     scopeNote := "仅核对第（一）至（三）项的前期处理分支，其中第（二）项只核职权归属与是否转告，不检验“即时”作出不予受理决定的时限；第（四）（五）项与补正失败出口另由 SupplementCase 模型核对，均不认定缺陷。"
     assumptions := ["以工作日序号表示第（四）项五日期限，且收件、告知、观察日顺序由外部核定。"]
     externalFacts := ["是否需要许可、是否属于职权范围、是否告知另申请、材料是否可当场更正及是否允许当场更正。"] },
   intakePreliminaryStatus⟩

/-- 防误报；不作为缺陷入库；待法学复核。三项前期处理分支分别列出触发与合规条件。 -/
theorem intakePreliminaryStatus_spec (f : IntakePreliminaryFacts) :
    ((intakePreliminaryStatus f).noLicenseNoticeDue = .established ↔
      f.requiresLicense = .negated) ∧
    ((intakePreliminaryStatus f).referralCompliant = .established ↔
      f.withinAuthority = .established ∨ f.referralInformed = .established) ∧
    ((intakePreliminaryStatus f).onSiteCorrectionCompliant = .established ↔
      f.onSiteCorrectable = .negated ∨ f.onSiteCorrectionPermitted = .established) := by
  have h1 : (intakePreliminaryStatus f).noLicenseNoticeDue = .established ↔
      f.requiresLicense = .negated := by
    change noLicenseNoticeDue f = .established ↔ _
    unfold noLicenseNoticeDue
    exact not_est_iff _
  have h2 : (intakePreliminaryStatus f).referralCompliant = .established ↔
      f.withinAuthority = .established ∨ f.referralInformed = .established := by
    change referralNoticeChain f = .established ↔ _
    unfold referralNoticeChain
    exact or_est_iff _ _
  have h3 : (intakePreliminaryStatus f).onSiteCorrectionCompliant = .established ↔
      f.onSiteCorrectable = .negated ∨ f.onSiteCorrectionPermitted = .established := by
    change onSiteCorrectionChain f = .established ↔ _
    unfold onSiteCorrectionChain
    rw [or_est_iff, not_est_iff]
  exact ⟨h1, h2, h3⟩

/-- 申请人、收件与补正事实；noticeGiven 表示是否已一次告知全部补正内容。 -/
@[legal_model] structure SupplementCase where
  /-- 申请事项属于本行政机关职权范围。 -/
  withinAuthority : FactStatus
  /-- 申请材料齐全、符合法定形式。 -/
  completeOnFiling : FactStatus
  /-- 是否已当场或五日内一次告知需要补正的全部内容。 -/
  noticeGiven : FactStatus
  /-- 收件日、观察日、补正告知日的工作日序号。 -/
  receivedDay : Option Nat
  observedDay : Option Nat
  noticeDay : Option Nat
  /-- 行政机关指定的补正期限已经届满。 -/
  supplementWindowClosed : FactStatus
  /-- 已按照要求提交全部补正申请材料（含补正后仍不齐的情形否）。 -/
  supplementComplete : FactStatus

/-- 是否在五工作日内告知全部补正内容；未告知为否定，日期缺失保留未定。 -/
@[legal_model] def noticeTimely (c : SupplementCase) : FactStatus :=
  match c.noticeGiven with
  | .established => withinWorkingDays 5 c.receivedDay c.noticeDay
  | .negated => .negated
  | .undetermined => .undetermined

/-- 截至观察日是否已逾期未告知或逾期才告知；未告知时以收到日后第五工作日届满为界。 -/
@[legal_model] def noticeMissed (c : SupplementCase) : FactStatus :=
  match c.noticeGiven, c.receivedDay, c.observedDay, c.noticeDay with
  | .negated, some r, some o, _ => .ofBool (decide (r + 5 < o))
  | .established, some r, some o, some n =>
      if r ≤ n ∧ n ≤ o then .ofBool (decide (r + 5 < n)) else .undetermined
  | _, _, _, _ => .undetermined

/-- 材料齐全或已按要求补齐且属于职权范围时的受理义务。第（五）项以申请人按要求提交
全部补正材料为独立触发条件，不以机关另行证明第（四）项的按期告知为前提；迟延告知与
逾期拟制受理分别由 `noticeTimely`、`noticeMissed`、`deemedAcceptance` 判断。 -/
@[legal_model] def acceptDuty (c : SupplementCase) : FactStatus :=
  c.withinAuthority.and (c.completeOnFiling.or c.supplementComplete)

/-- 逾期不告知时自收到申请材料之日起即为受理的拟制受理。 -/
@[legal_model] def deemedAcceptance (c : SupplementCase) : FactStatus :=
  FactStatus.all [c.withinAuthority, c.completeOnFiling.not, noticeMissed c]

/-- 不属于本行政机关职权范围时的不予受理处理。 -/
@[legal_model] def refusalDuty (c : SupplementCase) : FactStatus :=
  c.withinAuthority.not

/-- 属于职权、初交材料不齐、补正期限届满且补正材料仍不齐或逾期未补正，
同时不构成逾期不告知拟制受理的状态；不以机关已按期告知为必要条件。 -/
@[legal_model] def gapPosition (c : SupplementCase) : FactStatus :=
  FactStatus.all [c.withinAuthority, c.completeOnFiling.not,
    c.supplementWindowClosed, c.supplementComplete.not, (noticeMissed c).not]

/-- 字面读法的法定处理出口：以第 32 条明文列举的受理、拟制受理与不予受理为限。 -/
@[legal_model] def expressOutcome (c : SupplementCase) : FactStatus :=
  (acceptDuty c).or ((deemedAcceptance c).or (refusalDuty c))

/-- 体系完整读法下的补充出口：补正失败位置按体系解释作不予受理或退回处理。 -/
@[legal_model] def impliedRefusal (c : SupplementCase) : FactStatus :=
  gapPosition c

/-- 体系完整读法的法定处理出口：明文出口之外并入补正失败的隐含不予受理出口。 -/
@[legal_model] def systematicOutcome (c : SupplementCase) : FactStatus :=
  (expressOutcome c).or (impliedRefusal c)

/-- 单次申请在本条各种处理路径下的输出；告知是否及时作为独立判断列出，
不与受理义务或拟制受理合并。 -/
@[legal_model] structure SupplementOutcome where
  accept : FactStatus
  deemedAccept : FactStatus
  refuse : FactStatus
  gap : FactStatus
  noticeTimely : FactStatus

@[legal_model] def outcomeOf (c : SupplementCase) : SupplementOutcome :=
  { accept := acceptDuty c
    deemedAccept := deemedAcceptance c
    refuse := refusalDuty c
    gap := gapPosition c
    noticeTimely := noticeTimely c }

@[legal_model] def supplementOutcomeModel :
    LegalModel (SupplementCase → SupplementOutcome) :=
  ⟨{ source := art32p1
     methods := [.literal, .systematic]
     supporting := [⟨art32p1_1, .relatedProvision, "第（一）项：不需要许可的即时告知不受理。"⟩,
       ⟨art32p1_2, .relatedProvision, "第（二）项：不属于职权的不予受理并告知另申请。"⟩,
       ⟨art32p1_3, .relatedProvision, "第（三）项：可当场更正错误允许当场更正。"⟩,
       ⟨art32p1_4, .relatedProvision, "第（四）项：五工作日内一次告知补正及逾期拟制受理。"⟩,
       ⟨art32p1_5, .relatedProvision, "第（五）项：职权范围内材料齐全或补正齐全应受理。"⟩,
       ⟨art82, .relatedProvision, "第 82 条规定本条期限以工作日计算，不含法定节假日。"⟩,
       ⟨art32p2, .relatedProvision, "第 32 条第 2 款要求受理或不予受理时出具书面凭证。"⟩]
     conclusion := "对职权范围内材料不齐的申请，申请人按要求提交全部补正材料时即应受理，不另以机关证明第（四）项的按期告知为前提；机关逾期不告知则另发生拟制受理，不属于职权的不予受理。补正期限届满仍不齐或逾期不补正且未构成拟制受理时，本条文义未给出受理或不予受理的出口。"
     scopeNote := "仅核对第 32 条列明处理路径及补正失败位置的规范状态，不判断应采何种补充处理，不认定立法瑕疵或解释空白。"
     assumptions := ["以工作日序号表示期限，第五工作日届满前仍可告知，收件日与观察日先后由外部核定。"]
     externalFacts := ["是否属于本行政机关职权、材料是否齐全、是否一次告知、补正期限是否届满及申请人是否按要求提交全部补正材料。"] },
   outcomeOf⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem noticeTimely_iff (c : SupplementCase) (r n : Nat)
    (hg : c.noticeGiven = .established)
    (hr : c.receivedDay = some r) (hn : c.noticeDay = some n) :
    noticeTimely c = .established ↔ r ≤ n ∧ n ≤ r + 5 := by
  unfold noticeTimely
  rw [hg]
  unfold withinWorkingDays
  rw [hr, hn]
  exact ofBool_decide_est _

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem noticeMissed_silence_iff (c : SupplementCase) (r o : Nat)
    (hg : c.noticeGiven = .negated)
    (hr : c.receivedDay = some r) (ho : c.observedDay = some o) :
    noticeMissed c = .established ↔ r + 5 < o := by
  unfold noticeMissed
  rw [hg, hr, ho]
  exact ofBool_decide_est _

/-- 防误报；不作为缺陷入库；待法学复核。受理义务不依赖机关是否按期告知。 -/
theorem acceptDuty_iff (c : SupplementCase) :
    acceptDuty c = .established ↔
      c.withinAuthority = .established ∧
        (c.completeOnFiling = .established ∨ c.supplementComplete = .established) := by
  unfold acceptDuty
  simp only [FactStatus.and_eq_established_iff, or_est_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem deemedAcceptance_iff (c : SupplementCase) :
    deemedAcceptance c = .established ↔
      c.withinAuthority = .established ∧ c.completeOnFiling = .negated ∧
        noticeMissed c = .established := by
  unfold deemedAcceptance
  simp [FactStatus.all_eq_established_iff, not_est_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem refusalDuty_iff (c : SupplementCase) :
    refusalDuty c = .established ↔ c.withinAuthority = .negated := by
  unfold refusalDuty
  exact not_est_iff _

/-- 补正期限届满后仍不齐或逾期未补正时，受理、拟制受理与不予受理三种明文出口均不成立。
防误报；不作为缺陷入库；待法学复核。 -/
theorem gap_no_statutory_outcome (c : SupplementCase)
    (h : gapPosition c = .established) :
    acceptDuty c = .negated ∧ deemedAcceptance c = .negated ∧
      refusalDuty c = .negated := by
  unfold gapPosition at h
  rw [FactStatus.all_eq_established_iff] at h
  have hcomp := h c.withinAuthority (by simp)
  have hnotComplete := h c.completeOnFiling.not (by simp)
  have hclosed := h c.supplementWindowClosed (by simp)
  have hnotSupplement := h c.supplementComplete.not (by simp)
  have hnotMissed := h (noticeMissed c).not (by simp)
  have hcNeg : c.completeOnFiling = .negated := (not_est_iff _).mp hnotComplete
  have hsNeg : c.supplementComplete = .negated := (not_est_iff _).mp hnotSupplement
  have hmNeg : noticeMissed c = .negated := (not_est_iff _).mp hnotMissed
  constructor
  · unfold acceptDuty
    rw [hcomp, hcNeg, hsNeg]
    rfl
  · constructor
    · unfold deemedAcceptance
      rw [hcomp, hcNeg, hmNeg]
      simp [FactStatus.all, FactStatus.and, FactStatus.not]
    · unfold refusalDuty
      rw [hcomp]
      rfl

/-- 合成补正失败样本：属于职权、材料不齐、已按期告知、补正期限届满但未按要求补齐。
防误报；不作为缺陷入库；待法学复核。 -/
theorem supplement_failure_no_outcome :
    let c : SupplementCase :=
      { withinAuthority := .established, completeOnFiling := .negated,
        noticeGiven := .established, receivedDay := some 10,
        observedDay := some 20, noticeDay := some 12,
        supplementWindowClosed := .established, supplementComplete := .negated }
    gapPosition c = .established ∧ acceptDuty c = .negated ∧
      deemedAcceptance c = .negated ∧ refusalDuty c = .negated := by
  simp [gapPosition, acceptDuty, deemedAcceptance, refusalDuty,
    noticeMissed, FactStatus.all, FactStatus.and, FactStatus.or,
    FactStatus.not, FactStatus.ofBool]

/-- 逾期未告知的拟制受理：收件日后第五工作日届满仍属未逾期，第六工作日构成逾期。
防误报；不作为缺陷入库；待法学复核。 -/
theorem silence_deemed_acceptance :
    let c1 : SupplementCase :=
      { withinAuthority := .established, completeOnFiling := .negated,
        noticeGiven := .negated, receivedDay := some 10,
        observedDay := some 15, noticeDay := none,
        supplementWindowClosed := .negated, supplementComplete := .negated }
    let c2 : SupplementCase := { c1 with observedDay := some 16 }
    deemedAcceptance c1 = .negated ∧ deemedAcceptance c2 = .established := by
  simp [deemedAcceptance, noticeMissed, FactStatus.all, FactStatus.and,
    FactStatus.not, FactStatus.ofBool]

/-! 并列候选解释：均标记为 `unverified`，仅作线索复核对照。 -/

/-- 字面处理出口读法：是否存在法定处理出口以第 32 条明文列举的受理、拟制
受理与不予受理为限；补正失败位置三者均不成立，故否定存在法定处理出口。 -/
@[legal_model] def literalGapCandidate : Interpretation.Candidate SupplementCase where
  id := "licensing-32-post-supplement-gap"
  provisionId := "cn_04_043#art32"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "中华人民共和国行政许可法第 32 条"
             effectiveDate := some 20190423
             scopeNote := "按第 32 条列明处理路径，法定处理出口以受理、拟制受理与不予受理为限；补正失败位置不触发任一列明出口。" }
  status := .unverified
  applies := fun c => c.withinAuthority = .established
  holds := fun c => expressOutcome c = .established

/-- 体系完整读法：假定第 32 条处理框架覆盖全部申请，补正失败位置存在隐含的
不予受理或退回处理出口；与字面读法围绕同一“是否存在法定处理出口”命题对照。
防误报；不作为缺陷入库；待法学复核。 -/
@[legal_model] def impliedDispositionCandidate : Interpretation.Candidate SupplementCase where
  id := "licensing-32-implied-disposition"
  provisionId := "cn_04_043#art32"
  methods := [.systematic, .purposive]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "第 32 条处理框架完备性假设"
             effectiveDate := some 20190423
             scopeNote := "假定至少存在一个处理出口：除列明出口外，补正失败时按体系解释作不予受理或退回处理；条文本身未明定该出口。" }
  status := .unverified
  applies := fun c => c.withinAuthority = .established
  holds := fun c => systematicOutcome c = .established

@[legal_model] def supplementCandidates (_ : Unit) : List (Interpretation.Candidate SupplementCase) :=
  [literalGapCandidate, impliedDispositionCandidate]

@[legal_model] def supplementCandidatesModel :
    LegalModel (Unit → List (Interpretation.Candidate SupplementCase)) :=
  ⟨{ source := art32p1
     methods := [.literal, .systematic]
     supporting := [⟨art82, .relatedProvision, "本条期限以工作日计算。"⟩]
     conclusion := "就补正期限届满仍不齐或逾期未补正时是否存在法定处理出口，并列“出口以明文列举为限”与“存在隐含不予受理或退回出口”两项待复核解释；材料齐全等无争议情形两者一致。"
     scopeNote := "候选解释均不进入现行规则集，不擅自定性为立法瑕疵、解释空白或有意留白。"
     externalFacts := ["职权范围、材料是否齐全、是否一次告知、补正期限及补正提交事实。"] },
   supplementCandidates⟩

private theorem supplementGapWitness_gap :
    let c : SupplementCase :=
      { withinAuthority := .established, completeOnFiling := .negated,
        noticeGiven := .established, receivedDay := some 10,
        observedDay := some 20, noticeDay := some 12,
        supplementWindowClosed := .established, supplementComplete := .negated }
    gapPosition c = .established := by
  simp [gapPosition, noticeMissed, FactStatus.all,
    FactStatus.and, FactStatus.not, FactStatus.ofBool]

/-- 材料齐全且属于职权范围的普通受理场景中，字面读法与体系完整读法一致认为
存在法定处理出口，补正失败边界之外不产生解释分歧。
防误报；不作为缺陷入库；待法学复核。 -/
theorem supplement_readings_agree_on_complete (c : SupplementCase)
    (hauth : c.withinAuthority = .established)
    (hcomplete : c.completeOnFiling = .established) :
    expressOutcome c = .established ∧ systematicOutcome c = .established := by
  have hacc : acceptDuty c = .established := by
    unfold acceptDuty
    rw [hauth, hcomplete]
    rfl
  constructor
  · unfold expressOutcome
    rw [hacc]
    rfl
  · unfold systematicOutcome expressOutcome
    rw [hacc]
    rfl

/-- 在补正失败的合成场景上，字面读法与体系完整读法就“是否存在法定处理出口”
给出相反判定：字面读法否定，体系完整读法肯定隐含的不予受理或退回出口。
防误报；不作为缺陷入库；待法学复核。 -/
theorem supplement_readings_disagree :
    DisagreeOn
      (fun c : SupplementCase =>
        c.withinAuthority = .established ∧ gapPosition c = .established)
      (fun c => expressOutcome c = .established)
      (fun c => systematicOutcome c = .established) := by
  let c : SupplementCase :=
    { withinAuthority := .established, completeOnFiling := .negated,
      noticeGiven := .established, receivedDay := some 10,
      observedDay := some 20, noticeDay := some 12,
      supplementWindowClosed := .established, supplementComplete := .negated }
  have hgap : gapPosition c = .established := by
    simpa [c] using supplementGapWitness_gap
  have hno := gap_no_statutory_outcome c hgap
  refine ⟨c, ⟨by simp [c], hgap⟩, Or.inr ⟨?_, ?_⟩⟩
  · unfold systematicOutcome impliedRefusal expressOutcome
    dsimp only
    rw [hno.1, hno.2.1, hno.2.2, hgap]
    rfl
  · intro h
    unfold expressOutcome at h
    rw [hno.1, hno.2.1, hno.2.2] at h
    exact absurd h (by decide)

/-- 两项候选均不进入现行规则集。防误报；不作为缺陷入库；待法学复核。 -/
theorem readingCandidates_pending :
    (supplementCandidatesModel.expected ()).all (fun c => c.status = .unverified) = true ∧
    literalGapCandidate.isCurrent = false ∧
    impliedDispositionCandidate.isCurrent = false := by
  simp [supplementCandidatesModel, supplementCandidates, literalGapCandidate, impliedDispositionCandidate,
    Interpretation.Candidate.isCurrent, Interpretation.CandidateStatus.inCurrentRuleSet]

end CnLaw.Semantics.Licensing.SupplementOutcome
