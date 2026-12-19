import CnLaw.Kernel.LegalModel.Attributes

/-!
# 工资分配、最低工资与工资支付保障

《中华人民共和国劳动法》2018-12-29 修正版，第46、48、50、51、91条。

先核同工同酬的对照事项与差别依据，再核最低工资标准的制定主体、备案程序与实付下限，
继而核工资的货币形式、按月支付、支付本人三项形式与克扣、无故拖欠两项禁止，
再核法定休假日、婚丧假、依法参加社会活动三类带薪期间，
最后集中核第91条四项侵害情形的责令支付与赔偿金裁量。
每次核同一用人单位、同一劳动者、同一工资期间。未核实或证据冲突的事实填未定。
-/

namespace CnLaw.Semantics.Social.WagePaymentFloor.WageGuarantees
open CnLaw CnLaw.Organization

/-- 第46条第1款：同工且报酬差别无正当依据，才确认违反同工同酬。 -/
@[legal_model] def equalPay : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_010", "2018-12-29"⟩ 46 "1"
        "工资分配应当遵循按劳分配原则，实行同工同酬。"
     methods := [.literal]
     conclusion := "同工同酬不要求一切工资绝对相等；同一可比工资事项同工且报酬差别无正当依据时，才确认违反同工同酬。"
     scopeNote := "仅核第46条第1款同工同酬，不裁量岗位是否同工或差别依据是否正当，不替代按劳分配原则及第47条工资分配自主权的判断。"
     externalFacts := ["同一可比工资事项是否属于同工，以及报酬差别有无正当依据。"] },
   fun sameWork unjustifiedDifference => sameWork.and unjustifiedDifference⟩

theorem equal_pay_iff (sameWork unjustifiedDifference : FactStatus) :
    equalPay.expected sameWork unjustifiedDifference = .established ↔
      sameWork = .established ∧ unjustifiedDifference = .established :=
  FactStatus.and_eq_established_iff sameWork unjustifiedDifference

theorem equal_pay_negated_iff (sameWork unjustifiedDifference : FactStatus) :
    equalPay.expected sameWork unjustifiedDifference = .negated ↔
      sameWork = .negated ∨ unjustifiedDifference = .negated := by
  cases sameWork <;> cases unjustifiedDifference <;> decide

theorem equal_pay_undetermined_iff (sameWork unjustifiedDifference : FactStatus) :
    equalPay.expected sameWork unjustifiedDifference = .undetermined ↔
      sameWork ≠ .negated ∧ unjustifiedDifference ≠ .negated ∧
        (sameWork = .undetermined ∨ unjustifiedDifference = .undetermined) := by
  cases sameWork <;> cases unjustifiedDifference <;> decide

theorem equal_pay_boundaries :
    equalPay.expected .established .established = .established ∧
    equalPay.expected .negated .established = .negated ∧
    equalPay.expected .established .negated = .negated ∧
    equalPay.expected .undetermined .established = .undetermined ∧
    equalPay.expected .established .undetermined = .undetermined ∧
    equalPay.expected .negated .undetermined = .negated ∧
    equalPay.expected .undetermined .negated = .negated ∧
    equalPay.expected .undetermined .undetermined = .undetermined := by
  decide

@[legal_model, legal_non_action] inductive WageAuthority where
  | province | autonomousRegion | municipality
  deriving DecidableEq, Repr

@[legal_model] def wageAuthorities : LegalModel (List WageAuthority) :=
  ⟨{ source := .inEdition ⟨"cn_06_010", "2018-12-29"⟩ 48 "1"
        "国家实行最低工资保障制度。最低工资的具体标准由省、自治区、直辖市人民政府规定，报国务院备案。"
     methods := [.literal]
     conclusion := "最低工资具体标准由省、自治区、直辖市人民政府规定，并报国务院备案；其他主体不在本款列明范围内。"
     scopeNote := "仅列第48条第1款的标准制定主体，标准数额是否适当及公布施行形式另核。" },
   [.province, .autonomousRegion, .municipality]⟩

@[legal_model] def wageAuthorityTerms : LegalModel.EnumerationMapping wageAuthorities :=
  { entries := [("省", [.province]),
                ("自治区", [.autonomousRegion]),
                ("直辖市", [.municipality])] }

/-- 第48条第1款后段：列明主体制定而缺备案时确认程序违反；主体不明时不确认合规。 -/
@[legal_model] def wageStandardProcedure :
    LegalModel (Option WageAuthority → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_010", "2018-12-29"⟩ 48 "1"
        "最低工资的具体标准由省、自治区、直辖市人民政府规定，报国务院备案。"
     methods := [.literal]
     conclusion := "由列明省级人民政府规定并报国务院备案，两要件齐备方不违反；由列明主体制定而确定未备案的，确认程序违反。"
     scopeNote := "只核制定主体与备案程序，不核最低工资标准数额是否适当，也不核公布施行形式。主体不属列明范围或主体不明时输入 none，结果未定。"
     externalFacts := ["标准由哪一主体制定，以及是否已报国务院备案。"] },
   fun setter filed =>
     match setter with
     | some a =>
       if wageAuthorities.expected.contains a then filed.not else FactStatus.undetermined
     | none => .undetermined⟩

theorem procedure_boundaries (a : WageAuthority) :
    wageStandardProcedure.expected (some a) .established = .negated ∧
    wageStandardProcedure.expected (some a) .negated = .established ∧
    wageStandardProcedure.expected (some a) .undetermined = .undetermined := by
  cases a <;> decide

theorem procedure_unknown :
    wageStandardProcedure.expected none .established = .undetermined ∧
    wageStandardProcedure.expected none .negated = .undetermined ∧
    wageStandardProcedure.expected none .undetermined = .undetermined := by
  decide

theorem procedure_established_iff (setter : Option WageAuthority) (filed : FactStatus) :
    wageStandardProcedure.expected setter filed = .established ↔
      setter.isSome = true ∧ filed = .negated := by
  cases setter with
  | none => cases filed <;> decide
  | some a => cases a <;> cases filed <;> decide

theorem procedure_negated_iff (setter : Option WageAuthority) (filed : FactStatus) :
    wageStandardProcedure.expected setter filed = .negated ↔
      setter.isSome = true ∧ filed = .established := by
  cases setter with
  | none => cases filed <;> decide
  | some a => cases a <;> cases filed <;> decide

theorem procedure_undetermined_iff (setter : Option WageAuthority) (filed : FactStatus) :
    wageStandardProcedure.expected setter filed = .undetermined ↔
      setter = none ∨ filed = .undetermined := by
  cases setter with
  | none => cases filed <;> decide
  | some a => cases a <;> cases filed <;> decide

/-- 第48条第2款：实付工资低于当地有效最低工资标准即违反；等于或高于标准不违反。 -/
@[legal_model] def minimumWage : LegalModel (Option (Nat × Nat) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_010", "2018-12-29"⟩ 48 "2"
        "用人单位支付劳动者的工资不得低于当地最低工资标准。"
     methods := [.literal]
     conclusion := "实付工资低于当地最低工资标准即违反；等于或高于标准不违反。"
     scopeNote := "仅比较已核实的当地有效标准与同一工资期间的实付工资，不判断哪些工资项目计入最低工资，不核算差额或赔偿金。标准或实付额不明时输入 none，结果未定。"
     assumptions := ["标准与实付工资按同一货币单位精确比较，不取整。"]
     externalFacts := ["当地有效最低工资标准及同一工资期间实际支付的工资。"] },
   fun r =>
     match r with
     | some (standard, paid) => .ofBool (decide (paid < standard))
     | none => .undetermined⟩

theorem minimum_wage_strict_iff (standard paid : Nat) :
    minimumWage.expected (some (standard, paid)) = .established ↔ paid < standard := by
  by_cases h : paid < standard <;> simp [minimumWage, FactStatus.ofBool, h]

theorem minimum_wage_negated_iff (standard paid : Nat) :
    minimumWage.expected (some (standard, paid)) = .negated ↔ ¬ paid < standard := by
  by_cases h : paid < standard <;> simp [minimumWage, FactStatus.ofBool, h]

theorem minimum_wage_undetermined_iff :
    minimumWage.expected none = .undetermined := rfl

theorem minimum_wage_not_below (standard paid : Nat) (h : standard ≤ paid) :
    minimumWage.expected (some (standard, paid)) = .negated := by
  simp [minimumWage, FactStatus.ofBool, Nat.not_lt.mpr h]

theorem minimum_wage_trichotomy (standard paid : Nat) :
    (minimumWage.expected (some (standard, paid)) = .established ↔ paid < standard) ∧
    (minimumWage.expected (some (standard, paid)) = .negated ↔ ¬ paid < standard) ∧
    (minimumWage.expected none = .undetermined) :=
  ⟨minimum_wage_strict_iff standard paid, minimum_wage_negated_iff standard paid, rfl⟩

theorem minimum_wage_boundaries (standard : Nat) :
    minimumWage.expected (some (standard, standard)) = .negated ∧
    minimumWage.expected (some (standard, standard + 1)) = .negated ∧
    minimumWage.expected (some (standard, standard + 2)) = .negated ∧
    minimumWage.expected (some (standard + 1, standard)) = .established ∧
    minimumWage.expected (some (standard + 2, standard)) = .established ∧
    minimumWage.expected none = .undetermined := by
  have h1 : ¬ standard < standard := by omega
  have h2 : ¬ standard + 1 < standard := by omega
  have h2' : ¬ standard + 2 < standard := by omega
  have h3 : standard < standard + 1 := by omega
  have h3' : standard < standard + 2 := by omega
  simp [minimumWage, FactStatus.ofBool, h1, h2, h2', h3, h3']

/-- 第50条：货币形式、按月支付、支付本人三项形式，以及不得克扣、不得无故拖欠两项禁止。 -/
@[legal_model] def wagePayment :
    LegalModel (FactStatus × FactStatus × FactStatus × FactStatus × FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_010", "2018-12-29"⟩ 50 "1"
        "工资应当以货币形式按月支付给劳动者本人。不得克扣或者无故拖欠劳动者的工资。"
     methods := [.literal]
     conclusion := "未以货币形式、未按月支付、未支付给劳动者本人、存在克扣或无故拖欠，任一确认即违反；全部排除才不违反。"
     scopeNote := "五个事实均为肯定陈述：前三个为已按形式履行，后两个为已存在克扣、无故拖欠。不判断代扣代缴等扣除是否合法、拖欠是否因不可抗力等正当事由，不核算工资金额。"
     externalFacts := ["实际支付形式、支付周期、收款人、有无克扣及拖欠的理由。"] },
   fun ⟨currency, monthly, toWorker, deducted, arrears⟩ =>
     let formBreach := (currency.not.or monthly.not).or toWorker.not
     (formBreach.or deducted).or arrears⟩

theorem payment_form_boundaries :
    wagePayment.expected (.negated, .established, .established, .negated, .negated) = .established ∧
    wagePayment.expected (.established, .negated, .established, .negated, .negated) = .established ∧
    wagePayment.expected (.established, .established, .negated, .negated, .negated) = .established ∧
    wagePayment.expected (.established, .established, .established, .established, .negated) = .established ∧
    wagePayment.expected (.established, .established, .established, .negated, .established) = .established ∧
    wagePayment.expected (.established, .established, .established, .negated, .negated) = .negated := by
  decide

theorem payment_unknown_boundaries :
    wagePayment.expected (.undetermined, .established, .established, .negated, .negated) = .undetermined ∧
    wagePayment.expected (.established, .established, .established, .undetermined, .negated) = .undetermined ∧
    wagePayment.expected (.negated, .undetermined, .established, .negated, .negated) = .established ∧
    wagePayment.expected (.established, .established, .established, .negated, .undetermined) = .undetermined ∧
    wagePayment.expected (.established, .established, .established, .undetermined, .undetermined) = .undetermined ∧
    wagePayment.expected (.undetermined, .undetermined, .undetermined, .undetermined, .undetermined) = .undetermined := by
  decide

theorem payment_negated_iff (c m w d a : FactStatus) :
    wagePayment.expected (c, m, w, d, a) = .negated ↔
      c = .established ∧ m = .established ∧ w = .established ∧ d = .negated ∧ a = .negated := by
  cases c <;> cases m <;> cases w <;> cases d <;> cases a <;> decide

theorem payment_undetermined_iff (c m w d a : FactStatus) :
    wagePayment.expected (c, m, w, d, a) = .undetermined ↔
      c ≠ .negated ∧ m ≠ .negated ∧ w ≠ .negated ∧ d ≠ .established ∧ a ≠ .established ∧
        (c = .undetermined ∨ m = .undetermined ∨ w = .undetermined ∨ d = .undetermined ∨ a = .undetermined) := by
  cases c <;> cases m <;> cases w <;> cases d <;> cases a <;> decide

theorem payment_violation_iff (c m w d a : FactStatus) :
    wagePayment.expected (c, m, w, d, a) = .established ↔
      c = .negated ∨ m = .negated ∨ w = .negated ∨ d = .established ∨ a = .established := by
  cases c <;> cases m <;> cases w <;> cases d <;> cases a <;> decide

/-- 第51条：三类法定带薪期间任一成立即属适用范围；在范围内且未支付工资才违反。 -/
@[legal_model] def paidLeave :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_010", "2018-12-29"⟩ 51 "1"
        "劳动者在法定休假日和婚丧假期间以及依法参加社会活动期间，用人单位应当依法支付工资。"
     methods := [.literal, .systematic]
     conclusion := "法定休假日、婚丧假、依法参加社会活动三类期间任一成立，即属应支付工资的范围；在范围内且确定未支付工资，才确认违反。三类均不成立时本款不适用。"
     scopeNote := "只核第51条的三类期间与工资支付，不判断婚丧假天数、社会活动是否依法，不处理第44条第3项法定休假日工作的加班工资标准（另见既有加班工资模型）。"
     externalFacts := ["是否处于法定休假日、婚丧假或依法参加社会活动期间，以及该期间是否支付工资。"] },
   fun holiday marriageFuneral socialActivity paid =>
     let inScope := (holiday.or marriageFuneral).or socialActivity
     (inScope, inScope.and paid.not)⟩

theorem paid_leave_scope_iff (h m s : FactStatus) :
    (paidLeave.expected h m s .negated).1 = .established ↔
      h = .established ∨ m = .established ∨ s = .established := by
  cases h <;> cases m <;> cases s <;> decide

theorem paid_leave_obligation_iff (h m s paid : FactStatus) :
    (paidLeave.expected h m s paid).1 = .established ↔
      h = .established ∨ m = .established ∨ s = .established := by
  cases h <;> cases m <;> cases s <;> cases paid <;> decide

theorem paid_leave_obligation_negated_iff (h m s paid : FactStatus) :
    (paidLeave.expected h m s paid).1 = .negated ↔
      h = .negated ∧ m = .negated ∧ s = .negated := by
  cases h <;> cases m <;> cases s <;> cases paid <;> decide

theorem paid_leave_obligation_undetermined_iff (h m s paid : FactStatus) :
    (paidLeave.expected h m s paid).1 = .undetermined ↔
      h ≠ .established ∧ m ≠ .established ∧ s ≠ .established ∧
        (h = .undetermined ∨ m = .undetermined ∨ s = .undetermined) := by
  cases h <;> cases m <;> cases s <;> cases paid <;> decide

theorem paid_leave_obligation_independent_of_payment (h m s p q : FactStatus) :
    (paidLeave.expected h m s p).1 = (paidLeave.expected h m s q).1 := rfl

theorem paid_leave_violation_established_iff (h m s paid : FactStatus) :
    (paidLeave.expected h m s paid).2 = .established ↔
      (h = .established ∨ m = .established ∨ s = .established) ∧ paid = .negated := by
  cases h <;> cases m <;> cases s <;> cases paid <;> decide

theorem paid_leave_violation_negated_iff (h m s paid : FactStatus) :
    (paidLeave.expected h m s paid).2 = .negated ↔
      (h = .negated ∧ m = .negated ∧ s = .negated) ∨ paid = .established := by
  cases h <;> cases m <;> cases s <;> cases paid <;> decide

theorem paid_leave_violation_undetermined_iff (h m s paid : FactStatus) :
    (paidLeave.expected h m s paid).2 = .undetermined ↔
      ¬ (h = .negated ∧ m = .negated ∧ s = .negated) ∧ paid ≠ .established ∧
        ((h ≠ .established ∧ m ≠ .established ∧ s ≠ .established ∧
            (h = .undetermined ∨ m = .undetermined ∨ s = .undetermined)) ∨
          paid = .undetermined) := by
  cases h <;> cases m <;> cases s <;> cases paid <;> decide

theorem paid_leave_boundaries :
    paidLeave.expected .established .negated .negated .negated = (.established, .established) ∧
    paidLeave.expected .negated .established .negated .negated = (.established, .established) ∧
    paidLeave.expected .negated .negated .established .negated = (.established, .established) ∧
    paidLeave.expected .negated .negated .negated .negated = (.negated, .negated) ∧
    paidLeave.expected .established .negated .negated .established = (.established, .negated) ∧
    paidLeave.expected .established .negated .negated .undetermined = (.established, .undetermined) ∧
    paidLeave.expected .negated .established .negated .established = (.established, .negated) ∧
    paidLeave.expected .negated .negated .established .established = (.established, .negated) ∧
    paidLeave.expected .negated .established .negated .undetermined = (.established, .undetermined) := by
  decide

theorem paid_leave_unknown_boundaries :
    paidLeave.expected .undetermined .negated .negated .negated = (.undetermined, .undetermined) ∧
    paidLeave.expected .undetermined .negated .negated .established = (.undetermined, .negated) ∧
    paidLeave.expected .negated .undetermined .negated .negated = (.undetermined, .undetermined) ∧
    paidLeave.expected .negated .negated .undetermined .negated = (.undetermined, .undetermined) := by
  decide

/-- 第91条：四项侵害情形任一成立，劳动行政部门即应责令支付工资报酬、经济补偿；赔偿金为可并处的裁量。 -/
@[legal_model] def wageRemedies :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_010", "2018-12-29"⟩ 91 "1"
        "用人单位有下列侵害劳动者合法权益情形之一的，由劳动行政部门责令支付劳动者的工资报酬、经济补偿，并可以责令支付赔偿金："
     methods := [.literal]
     supporting :=
       [⟨.inEdition ⟨"cn_06_010", "2018-12-29"⟩ 91 "1" "（一）克扣或者无故拖欠劳动者工资的；", .relatedProvision, "第（一）项：克扣或无正当理由拖欠工资。"⟩,
        ⟨.inEdition ⟨"cn_06_010", "2018-12-29"⟩ 91 "1" "（二）拒不支付劳动者延长工作时间工资报酬的；", .relatedProvision, "第（二）项：拒不支付延长工作时间的工资报酬。"⟩,
        ⟨.inEdition ⟨"cn_06_010", "2018-12-29"⟩ 91 "1" "（三）低于当地最低工资标准支付劳动者工资的；", .relatedProvision, "第（三）项：实付工资低于当地最低工资标准。"⟩,
        ⟨.inEdition ⟨"cn_06_010", "2018-12-29"⟩ 91 "1" "（四）解除劳动合同后，未依照本法规定给予劳动者经济补偿的。", .relatedProvision, "第（四）项：解除后未依法给予经济补偿。"⟩]
     conclusion := "四项侵害情形任一成立，即触发劳动行政部门责令支付工资报酬、经济补偿；是否并处赔偿金为裁量事项，触发不等于必须处罚，也不排除其他处理。"
     scopeNote := "只核第91条的四项触发条件与责令支付职责，不计算工资报酬、经济补偿数额，不判断赔偿金裁量是否行使，不替代第90条等其他责任条款。"
     externalFacts := ["是否存在第（一）至（四）项所列侵害情形，以及劳动行政部门是否作出处理。"] },
   fun deductOrArrears overtimeRefusal belowMinimum noSeverance =>
     let trigger := ((deductOrArrears.or overtimeRefusal).or belowMinimum).or noSeverance
     (trigger, trigger)⟩

theorem remedy_trigger_iff (a b c d : FactStatus) :
    (wageRemedies.expected a b c d).1 = .established ↔
      a = .established ∨ b = .established ∨ c = .established ∨ d = .established := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem remedy_trigger_negated_iff (a b c d : FactStatus) :
    (wageRemedies.expected a b c d).1 = .negated ↔
      a = .negated ∧ b = .negated ∧ c = .negated ∧ d = .negated := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem remedy_trigger_undetermined_iff (a b c d : FactStatus) :
    (wageRemedies.expected a b c d).1 = .undetermined ↔
      a ≠ .established ∧ b ≠ .established ∧ c ≠ .established ∧ d ≠ .established ∧
        (a = .undetermined ∨ b = .undetermined ∨ c = .undetermined ∨ d = .undetermined) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem remedy_damages_track_trigger (a b c d : FactStatus) :
    (wageRemedies.expected a b c d).2 = (wageRemedies.expected a b c d).1 := rfl

theorem remedy_boundaries :
    wageRemedies.expected .established .negated .negated .negated = (.established, .established) ∧
    wageRemedies.expected .negated .established .negated .negated = (.established, .established) ∧
    wageRemedies.expected .negated .negated .established .negated = (.established, .established) ∧
    wageRemedies.expected .negated .negated .negated .established = (.established, .established) ∧
    wageRemedies.expected .negated .negated .negated .negated = (.negated, .negated) ∧
    wageRemedies.expected .negated .undetermined .negated .negated = (.undetermined, .undetermined) ∧
    wageRemedies.expected .established .undetermined .negated .negated = (.established, .established) ∧
    wageRemedies.expected .undetermined .undetermined .negated .negated = (.undetermined, .undetermined) := by
  decide

-- 核对容易错挂的条款位置。
example :
    [equalPay.provision, wageAuthorities.provision, wageStandardProcedure.provision,
     minimumWage.provision, wagePayment.provision, paidLeave.provision,
     wageRemedies.provision].map (fun p => (p.article, p.paragraph)) =
    [(46, "1"), (48, "1"), (48, "1"), (48, "2"), (50, "1"), (51, "1"), (91, "1")] := rfl

end CnLaw.Semantics.Social.WagePaymentFloor.WageGuarantees
