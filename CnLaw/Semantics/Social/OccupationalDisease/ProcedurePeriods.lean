import CnLaw.Kernel.LegalModel.Attributes

/-!
# 《职业病防治法》第 49 条：职业病诊断中劳动仲裁的期限冲突与起诉起算点错位

《中华人民共和国职业病防治法》（2018-12-29 修正，全国骨架 `cn_06_015`）第 49 条：

> 职业病诊断、鉴定过程中，在确认劳动者职业史、职业病危害接触史时，当事人对劳动关系、工种、
> 工作岗位或者在岗时间有争议的，可以向当地的劳动人事争议仲裁委员会申请仲裁；接到申请的
> 劳动人事争议仲裁委员会应当受理，并在三十日内作出裁决。
> ……
> 劳动者对仲裁裁决不服的，可以依法向人民法院提起诉讼。
> 用人单位对仲裁裁决不服的，可以在职业病诊断、鉴定程序结束之日起十五日内依法向人民法院提起诉讼；
> 诉讼期间，劳动者的治疗费用按照职业病待遇规定的途径支付。

对照《劳动争议调解仲裁法》（2008-05-01 施行，全国骨架 `cn_09_007`）第 43 条第 1 款：

> 仲裁庭裁决劳动争议案件，应当自劳动争议仲裁委员会受理仲裁申请之日起四十五日内结束。
> 案情复杂需要延期的，经劳动争议仲裁委员会主任批准，可以延期并书面通知当事人，
> 但是延长期限不得超过十五日。逾期未作出仲裁裁决的，当事人可以就该劳动争议事项向人民法院提起诉讼。

本模块核验两处结构，均只作算术与文本核对：

1. **裁决期限冲突**：同一类劳动关系争议，第 49 条第 1 款要求三十日内裁决且不设延期，
   第 43 条允许四十五日并在批准后延至六十日。二者作为同一事项的上限不能同时成立：
   不存在同时满足「不超过三十日」与「不少于四十五日」的期限。
2. **用人单位起诉窗口的起算点**：第 49 条第 4 款以「诊断、鉴定程序结束之日」起算，
   而仲裁按第 1 款发生在「诊断、鉴定过程中」。程序可以先于裁决送达而结束，
   此时用人单位的十五日窗口在裁决送达前即已关闭；劳动者一侧则始终自收到裁决书起算。
   同一份裁决，双方窗口可以完全不重叠。

边界：不判断个案中程序何时结束、不判断应采用哪一种期限读法，也不评价该差异是否为立法有意设计。
日数以受理、送达或程序结束之日为第 0 日的非负整数序号表示。
-/

namespace CnLaw.Semantics.OccupationalDiseaseProcedure

open CnLaw CnLaw.Interpretation

@[legal_source] def art49p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_015", "2018-12-29", ArticleId.ordinary 49, "1"⟩
  quotation := "职业病诊断、鉴定过程中，在确认劳动者职业史、职业病危害接触史时，当事人对劳动关系、工种、工作岗位或者在岗时间有争议的，可以向当地的劳动人事争议仲裁委员会申请仲裁；接到申请的劳动人事争议仲裁委员会应当受理，并在三十日内作出裁决。"

@[legal_source] def art43p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_09_007", "2008-05-01", ArticleId.ordinary 43, "1"⟩
  quotation := "仲裁庭裁决劳动争议案件，应当自劳动争议仲裁委员会受理仲裁申请之日起四十五日内结束。案情复杂需要延期的，经劳动争议仲裁委员会主任批准，可以延期并书面通知当事人，但是延长期限不得超过十五日。逾期未作出仲裁裁决的，当事人可以就该劳动争议事项向人民法院提起诉讼。"

/-! ## 一、裁决期限：三十日对四十五日加十五日 -/

/-- 第 49 条第 1 款的裁决上限：三十日，且本条不设延期条款。 -/
@[legal_model] def awardMaxOccupational : Nat :=
  30

@[legal_model] def awardOccupationalModel : LegalModel Nat :=
  ⟨{ source := art49p1
     methods := [.literal]
     conclusion := "职业病诊断中的劳动关系争议，仲裁委自受理之日起三十日内作出裁决，本条未设延期。"
     scopeNote := "只取三十日上限；本条不提供延期参数，故上限不随延期变化。"
     externalFacts := ["仲裁委受理仲裁申请的日期。"] },
   awardMaxOccupational⟩

/-- 第 43 条的裁决上限：四十五日。 -/
@[legal_model] def awardMaxGeneralPlain : Nat :=
  45

/-- 第 43 条经批准延期后的裁决上限：四十五日加十五日。 -/
@[legal_model] def awardMaxGeneralExtended : Nat :=
  60

@[legal_model] def awardGeneralModel : LegalModel (Nat × Nat) :=
  ⟨{ source := art43p1
     methods := [.literal]
     conclusion := "劳动争议仲裁自受理之日起四十五日内结束；经批准延期的，最迟六十日。"
     scopeNote := "只取两个上限，不判断延期是否经主任批准或已书面通知。"
     externalFacts := ["是否经批准延期。"] },
   (awardMaxGeneralPlain, awardMaxGeneralExtended)⟩

/-- 两个上限不能同时成立：不存在既不超过三十日、又不少于四十五日的裁决期限。
防误报；不作为缺陷入库；待法学复核。 -/
theorem no_common_award_deadline :
    ¬ ∃ n : Nat, n ≤ awardMaxOccupational ∧ awardMaxGeneralPlain ≤ n := by
  simp only [awardMaxOccupational, awardMaxGeneralPlain]
  omega

/-- 延期只会加剧冲突：六十日同样高于三十日。
防误报；不作为缺陷入库；待法学复核。 -/
theorem conflict_survives_extension :
    ¬ ∃ n : Nat, n ≤ awardMaxOccupational ∧ awardMaxGeneralExtended ≤ n := by
  simp only [awardMaxOccupational, awardMaxGeneralExtended]
  omega

/-- 冲突区间：受理后第三十一日至四十五日，已越过第 49 条上限而仍在第 43 条上限之内。
同一裁决日在此区间内，同时构成「违反第 49 条」与「符合第 43 条」。
防误报；不作为缺陷入库；待法学复核。 -/
theorem award_day_in_conflict_band (d : Nat) :
    (awardMaxOccupational < d ∧ d ≤ awardMaxGeneralPlain) ↔
      (31 ≤ d ∧ d ≤ 45) := by
  simp only [awardMaxOccupational, awardMaxGeneralPlain]
  omega

/-- 修法补丁：把第 49 条的裁决上限提高到四十五日（与第 43 条对齐）后，两个上限可以同时成立；
任何仍低于四十五日的上限都保留冲突，故对齐必须达到四十五日。
防误报；不作为缺陷入库；待法学复核。 -/
theorem aligned_cap_is_minimal :
    (∃ n : Nat, n ≤ 45 ∧ awardMaxGeneralPlain ≤ n) ∧
    (∀ cap : Nat, cap < awardMaxGeneralPlain → ¬ ∃ n : Nat, n ≤ cap ∧ awardMaxGeneralPlain ≤ n) := by
  refine ⟨⟨awardMaxGeneralPlain, by decide, Nat.le_refl _⟩, ?_⟩
  rintro cap h ⟨n, h₁, h₂⟩
  omega

/-! ## 二、逾期起诉出口的起算点 -/

/-- 出口锚定第 43 条自身的期限：超过当期上限才可起诉。 -/
@[legal_model] def outletAtGeneralLimit (limit d : Nat) : Prop :=
  limit < d

@[legal_model] def outletGeneralModel : LegalModel (Nat → Nat → Prop) :=
  ⟨{ source := art43p1
     methods := [.literal]
     conclusion := "超过四十五日（延期则六十日）未作出裁决的，当事人可以就劳动争议事项起诉。"
     scopeNote := "只核对出口开启的时点，不判断起诉是否符合其他受理条件。"
     externalFacts := ["当期上限（四十五日或六十日）、受理后经过的日数。"] },
   outletAtGeneralLimit⟩

/-- 出口锚定实际适用的期限：超过三十日即可起诉。 -/
@[legal_model] def outletAtOccupationalLimit (d : Nat) : Prop :=
  awardMaxOccupational < d

@[legal_model] def outletOccupationalModel : LegalModel (Nat → Prop) :=
  ⟨{ source := art43p1
     methods := [.literal, .systematic]
     supporting := [⟨art49p1, .relatedProvision,
       "第 49 条第 1 款把同一事项的裁决期限改为三十日。"⟩]
     conclusion := "以实际适用的三十日为「逾期」基准时，第三十一日起即可起诉。"
     scopeNote := "只说明该读法下的出口时点，不主张其优于另一读法。"
     externalFacts := ["受理后经过的日数。"] },
   outletAtOccupationalLimit⟩

/-- 两种锚定在第三十一日至四十五日之间给出相反结论。
防误报；不作为缺陷入库；待法学复核。 -/
theorem outlet_readings_disagree (d : Nat) :
    (outletAtOccupationalLimit d ∧ ¬ outletAtGeneralLimit awardMaxGeneralPlain d) ↔
      (31 ≤ d ∧ d ≤ 45) := by
  simp only [outletAtOccupationalLimit, outletAtGeneralLimit, awardMaxOccupational, awardMaxGeneralPlain]
  omega

/-! ## 三、用人单位窗口的起算点：程序结束而非裁决送达 -/

/-- 第 49 条第 4 款：用人单位起诉窗口自程序结束日起十五日。 -/
@[legal_model] def employerWindowOpen (procedureEndDay filingDay : Nat) : Prop :=
  procedureEndDay ≤ filingDay ∧ filingDay ≤ procedureEndDay + 15

@[legal_model] def employerWindowModel : LegalModel (Nat → Nat → Prop) :=
  ⟨{ source := ⟨⟨.registered "cn_06_015", "2018-12-29", ArticleId.ordinary 49, "4"⟩,
       "用人单位对仲裁裁决不服的，可以在职业病诊断、鉴定程序结束之日起十五日内依法向人民法院提起诉讼；诉讼期间，劳动者的治疗费用按照职业病待遇规定的途径支付。"⟩
     methods := [.literal]
     conclusion := "用人单位对裁决不服，须在诊断、鉴定程序结束之日起十五日内起诉。"
     scopeNote := "只核对窗口的起算点与长度；程序何时结束由外部核定，本条未定义其判断标准。"
     externalFacts := ["程序结束日、拟起诉日。"] },
   employerWindowOpen⟩

/-- 劳动者一侧：自收到裁决书之日起十五日。 -/
@[legal_model] def workerWindowOpen (receiptDay filingDay : Nat) : Prop :=
  receiptDay ≤ filingDay ∧ filingDay ≤ receiptDay + 15

@[legal_model] def workerWindowModel : LegalModel (Nat → Nat → Prop) :=
  ⟨{ source := ⟨⟨.registered "cn_09_007", "2008-05-01", ArticleId.ordinary 50, "1"⟩,
       "当事人对本法第四十七条规定以外的其他劳动争议案件的仲裁裁决不服的，可以自收到仲裁裁决书之日起十五日内向人民法院提起诉讼；期满不起诉的，裁决书发生法律效力。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_06_015", "2018-12-29", ArticleId.ordinary 49, "3"⟩,
       "劳动者对仲裁裁决不服的，可以依法向人民法院提起诉讼。"⟩, .relatedProvision,
       "第 49 条第 3 款以「依法」转致一般法的起诉期限。"⟩]
     conclusion := "劳动者自收到裁决书之日起十五日内起诉。"
     scopeNote := "只核对起算点与十五日；「依法」是否另指其他规定由法学复核。"
     externalFacts := ["收到裁决书的日期、拟起诉日。"] },
   workerWindowOpen⟩

/-- 窗口关闭的充要条件：早于起算日，或晚于起算日起第十五日。
防误报；不作为缺陷入库；待法学复核。 -/
theorem employer_window_closed_iff (e d : Nat) :
    ¬ employerWindowOpen e d ↔ (d < e ∨ e + 15 < d) := by
  unfold employerWindowOpen
  omega

/-- 程序先于裁决送达结束且间隔超过十五日时，用人单位在送达当日已无起诉窗口。
防误报；不作为缺陷入库；待法学复核。 -/
theorem employer_window_closed_at_service (e s : Nat) (h : e + 15 < s) :
    ¬ employerWindowOpen e s := by
  rw [employer_window_closed_iff]
  omega

/-- 同一份裁决，劳动者在送达当日窗口开启，用人单位可以已经错过窗口。
防误报；不作为缺陷入库；待法学复核。 -/
theorem windows_disjoint_at_service (e s : Nat) (h : e + 15 < s) :
    workerWindowOpen s s ∧ ¬ employerWindowOpen e s ∧
    ∀ d, workerWindowOpen s d → ¬ employerWindowOpen e d := by
  have hw : workerWindowOpen s s := by
    unfold workerWindowOpen
    omega
  refine ⟨hw, employer_window_closed_at_service e s h, ?_⟩
  intro d hd
  unfold workerWindowOpen at hd
  rw [employer_window_closed_iff]
  omega

/-- 存在这样的个案：程序结束与裁决送达相隔十六日，用人单位窗口在送达前一日关闭。
防误报；不作为缺陷入库；待法学复核。 -/
theorem early_end_witness :
    employerWindowOpen 0 15 ∧ ¬ employerWindowOpen 0 16 ∧
    workerWindowOpen 16 16 ∧ ¬ employerWindowOpen 0 16 := by
  unfold employerWindowOpen workerWindowOpen
  omega

/-- 劳动者一侧始终享有完整的十五日：起算当日与第十五日均在窗口内，第十六日关闭。
防误报；不作为缺陷入库；待法学复核。 -/
theorem worker_window_always_full (s : Nat) :
    workerWindowOpen s s ∧ workerWindowOpen s (s + 15) ∧
    ¬ workerWindowOpen s (s + 16) := by
  unfold workerWindowOpen
  omega

/-- 窗口整体平移：结束日与起诉日同时后移 k 日，窗口状态不变。
防误报；不作为缺陷入库；待法学复核。 -/
theorem employer_window_shifts (e d k : Nat) :
    (employerWindowOpen (e + k) (d + k) ↔ employerWindowOpen e d) := by
  unfold employerWindowOpen
  omega

end CnLaw.Semantics.OccupationalDiseaseProcedure
