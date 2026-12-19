import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国车辆购置税法》第4条、第5条、第8条、第9条第2款、
第14条、第15条 · 税率与应纳税额、外汇折合、减免授权、补缴与退税扣减

2018-12-29 通过，2019-07-01 施行（第19条）。全国目录按施行日定位
cn_05_054。原文逐字核对仓库固定镜像的逐条规范层
（CnLawNational.N.Economic.S054）。

本专题只核百分之十税率与计税价格乘以税率的应纳税额、以外汇结算时
按申报纳税之日人民币汇率中间价折合、国务院规定减征或者其他免征情形
的授权与备案、免税减税车辆不再属于免减范围时按每满一年扣减百分之十
确定计税价格并补缴，以及退回生产或销售企业时按每满一年扣减百分之十
确定退税额。第1至3条纳税人、购置定义与一次性征收、第6条计税价格、
第7条低价核定、第11至13条申报地点期限与登记前缴纳已有既有模块登记，
第9条第1款五类免征车辆不在本专题内，本专题不重证。计税价格、汇率
中间价、满年数与车辆状态均作为外部核定事实输入；金额与汇率用精确
有理数，负金额、非正汇率等非法输入不产生金额，未定不推定为成立或
不成立。第14、15条扣减在满十年后是否归零、满一年起算日口径待法学
复核，本模型对满年数超过十年的情形不给出计税价格或退税额，不虚构下限。第14条结果字段明示为补缴
计税价格而非应补税额，应补税额须再按第4、5条以计税价格乘以
百分之十确定，已缴税款抵扣不在本条模型内。
-/

namespace CnLaw.Semantics.Economic.Taxation.VehiclePurchaseTaxAmountAndRefund
open CnLaw CnLaw.Organization

/-- 应纳税额（第4条、第5条）：税率为百分之十，应纳税额按照计税价格
乘以税率计算，即计税价格的十分之一。计税价格为负数属非法输入，
不产生应纳税额，不编码为零。 -/
@[legal_model] def taxPayable :
    LegalModel (Rat → Option Rat) :=
  ⟨{ source := ⟨⟨.registered "cn_05_054", "2019-07-01", 5, "1"⟩,
        "车辆购置税的应纳税额按照应税车辆的计税价格乘以税率计算。"⟩
     supporting :=
       [⟨⟨⟨.registered "cn_05_054", "2019-07-01", 4, "1"⟩,
          "车辆购置税的税率为百分之十。"⟩,
         .relatedProvision, "车辆购置税的税率为百分之十。"⟩]
     methods := [.literal]
     conclusion := "应纳税额为计税价格乘以百分之十，即计税价格的十分之一。"
     scopeNote := "计税价格按第6条既有模块另核；申报价格明显偏低时的核定按第7条另核。计税价格为负数时本模型不产生金额。"
     externalFacts := ["应税车辆的计税价格（人民币元，精确有理数）"] },
   fun price => if 0 ≤ price then some (price / 10) else none⟩

theorem taxPayable_of_nonneg (price : Rat) (h : 0 ≤ price) :
    taxPayable.expected price = some (price / 10) := by
  simp [taxPayable, h]

theorem taxPayable_zero : taxPayable.expected 0 = some 0 := by
  decide +kernel

theorem taxPayable_negative_none (price : Rat) (h : price < 0) :
    taxPayable.expected price = none := by
  simp [taxPayable, Rat.not_le.mpr h]

theorem taxPayable_monotone (a b : Rat) (ha : 0 ≤ a) (hab : a ≤ b) :
    ∃ x y, taxPayable.expected a = some x ∧
      taxPayable.expected b = some y ∧ x ≤ y := by
  refine ⟨a / 10, b / 10, taxPayable_of_nonneg a ha,
    taxPayable_of_nonneg b (by grind), by grind⟩

/-- 外汇折合（第8条）：以外汇结算应税车辆价款的，按照申报纳税之日的
人民币汇率中间价折合成人民币。折合金额为外汇金额乘以中间价；所用
汇率不是申报纳税之日中间价、或该事实未定时，本条不产生折合结论；
外汇金额为负、中间价非正属非法输入，同样不产生金额。 -/
@[legal_model] def foreignExchangeConversion :
    LegalModel (FactStatus → Rat → Rat → Option Rat) :=
  ⟨{ source := ⟨⟨.registered "cn_05_054", "2019-07-01", 8, "1"⟩,
        "纳税人以外汇结算应税车辆价款的，按照申报纳税之日的人民币汇率中间价折合成人民币计算缴纳税款。"⟩
     methods := [.literal]
     conclusion := "外汇价款按申报纳税之日人民币汇率中间价折合为人民币金额。"
     scopeNote := "中间价的数值与申报纳税之日的确定由外部核定；汇率口径不符或未定时本条无结论，不推定折合金额为零。"
     externalFacts := ["所用汇率是否为申报纳税之日的人民币汇率中间价",
       "以外汇结算的价款金额（精确有理数）",
       "申报纳税之日人民币汇率中间价（每单位外汇折合人民币）"] },
   fun isDeclarationDayParity amount parity =>
     if isDeclarationDayParity = .established ∧ 0 ≤ amount ∧ 0 < parity
     then some (amount * parity) else none⟩

theorem fxConversion_of_established (amount parity : Rat)
    (ha : 0 ≤ amount) (hp : 0 < parity) :
    foreignExchangeConversion.expected .established amount parity =
      some (amount * parity) := by
  simp [foreignExchangeConversion, ha, hp]

theorem fxConversion_unestablished_parity_none
    (status : FactStatus) (amount parity : Rat)
    (h : status ≠ .established) :
    foreignExchangeConversion.expected status amount parity = none := by
  simp [foreignExchangeConversion, h]

theorem fxConversion_invalid_input_none (amount parity : Rat)
    (h : amount < 0 ∨ parity ≤ 0) :
    foreignExchangeConversion.expected .established amount parity =
      none := by
  simp only [foreignExchangeConversion]
  split
  · rename_i hc
    rcases h with h | h
    · grind
    · grind
  · rfl

theorem fxConversion_monotone (a b parity : Rat)
    (ha : 0 ≤ a) (hab : a ≤ b) (hp : 0 < parity) :
    ∃ x y, foreignExchangeConversion.expected .established a parity =
        some x ∧
      foreignExchangeConversion.expected .established b parity =
        some y ∧ x ≤ y := by
  refine ⟨a * parity, b * parity,
    fxConversion_of_established a parity ha hp,
    fxConversion_of_established b parity (by grind) hp, ?_⟩
  have h1 : 0 ≤ (b - a) * parity := Rat.mul_nonneg (by grind) (by grind)
  grind

/-- 国务院减免授权的结果（第9条第2款）：是否已规定减征或者其他免征
情形，以及规定后是否欠缺向全国人大常委会的备案。 -/
@[legal_model] structure CouncilReliefResult where
  prescribed : FactStatus
  filingGap : FactStatus

/-- 国务院减免授权（第9条第2款）：根据国民经济和社会发展的需要，
国务院可以规定减征或者其他免征车辆购置税的情形，报全国人大常委会
备案。需要与规定均成立才算已规定减免情形；已规定而备案被否定时
存在备案缺口，备案未定时缺口未定。欠缺备案的效力后果不在本条内，
不推定规定无效。 -/
@[legal_model] def councilRelief :
    LegalModel (FactStatus → FactStatus → FactStatus →
      CouncilReliefResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_054", "2019-07-01", 9, "2"⟩,
        "根据国民经济和社会发展的需要，国务院可以规定减征或者其他免征车辆购置税的情形，报全国人民代表大会常务委员会备案。"⟩
     methods := [.literal]
     conclusion := "国务院根据国民经济和社会发展的需要，可以规定减征或者其他免征情形，并报全国人大常委会备案。"
     scopeNote := "第9条第1款五类法定免征车辆不在本模型内；欠缺备案的效力后果不在本条内，不推定规定无效。"
     externalFacts := ["是否根据国民经济和社会发展的需要",
       "国务院是否已规定减征或者其他免征情形",
       "是否已报全国人民代表大会常务委员会备案"] },
   fun need prescribed filed =>
     ⟨need.and prescribed, prescribed.and filed.not⟩⟩

theorem councilRelief_prescribed_iff (need prescribed filed : FactStatus) :
    (councilRelief.expected need prescribed filed).prescribed =
        .established ↔
      need = .established ∧ prescribed = .established := by
  cases need <;> cases prescribed <;> cases filed <;> decide

theorem councilRelief_filingGap_iff (need prescribed filed : FactStatus) :
    (councilRelief.expected need prescribed filed).filingGap =
        .established ↔
      prescribed = .established ∧ filed = .negated := by
  cases need <;> cases prescribed <;> cases filed <;> decide

theorem councilRelief_undetermined_propagates :
    (councilRelief.expected .undetermined .established
        .established).prescribed = .undetermined ∧
      (councilRelief.expected .established .established
        .undetermined).filingGap = .undetermined := by
  exact ⟨rfl, rfl⟩

/-- 补缴核定结果（第14条）：地位三态与补缴计税价格。字段明示为
计税价格而非应补税额；应补税额须再按第4、5条乘以百分之十，
已缴抵扣不在本模型内。地位未定或被否定时不给出计税价格，
缺失不编码为零。 -/
@[legal_model] structure ClawbackResult where
  status : FactStatus
  taxablePrice : Option Rat

/-- 退税核定结果（第15条）：地位三态与退税额。地位未定或被
否定时不给出退税额；缺失不编码为零。 -/
@[legal_model] structure RefundResult where
  status : FactStatus
  refundAmount : Option Rat

/-- 免减车辆补缴（第14条）：免税、减税车辆因转让、改变用途等原因
不再属于免税、减税范围的，纳税人应当在办理车辆转移登记或者变更
登记前缴纳车辆购置税；计税价格以初次办理纳税申报时确定的计税价格
为基准，每满一年扣减百分之十。补缴计税价格为基准价格乘以
（1 − 满年数/10）；满年数超过十年时扣减口径待法学复核，本模型
不给出计税价格。基准价格为负属非法输入，不给出计税价格。 -/
@[legal_model] def reliefClawback :
    LegalModel (FactStatus → Rat → Nat → ClawbackResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_054", "2019-07-01", 14, "1"⟩,
        "免税、减税车辆因转让、改变用途等原因不再属于免税、减税范围的，纳税人应当在办理车辆转移登记或者变更登记前缴纳车辆购置税。"⟩
     supporting :=
       [⟨⟨⟨.registered "cn_05_054", "2019-07-01", 14, "1"⟩,
          "计税价格以免税、减税车辆初次办理纳税申报时确定的计税价格为基准，每满一年扣减百分之十。"⟩,
         .relatedProvision,
         "补缴计税价格以初次申报计税价格为基准，每满一年扣减百分之十。"⟩]
     methods := [.literal]
     conclusion := "免减车辆不再属于免减范围时，须在转移或变更登记前补缴，计税价格按每满一年扣减百分之十确定。"
     scopeNote := "是否因转让、改变用途等原因不再属于免减范围由外部核定；满一年起算日与满十年后扣减口径待法学复核，满年数超过十年时不给出计税价格；结果为计税价格而非应补税额，应补税额按第4、5条为其十分之一，已缴抵扣另核。"
     externalFacts := ["是否因转让、改变用途等原因不再属于免税、减税范围",
       "初次办理纳税申报时确定的计税价格（人民币元）",
       "自初次申报起已满年数"] },
   fun outOfScope initialPrice fullYears =>
     ⟨outOfScope,
       if outOfScope = .established ∧ 0 ≤ initialPrice ∧ fullYears ≤ 10
       then some (initialPrice * (1 - fullYears / 10)) else none⟩⟩

theorem clawback_established_taxablePrice (price : Rat) (years : Nat)
    (hp : 0 ≤ price) (hy : years ≤ 10) :
    reliefClawback.expected .established price years =
      ⟨.established, some (price * (1 - years / 10))⟩ := by
  simp [reliefClawback, hp, hy]

theorem clawback_no_deduction_at_zero_years (price : Rat)
    (hp : 0 ≤ price) :
    (reliefClawback.expected .established price 0).taxablePrice = some price := by
  simp only [reliefClawback]
  rw [ite_eq_left ⟨trivial, hp, by omega⟩]
  congr 1
  grind

theorem clawback_full_deduction_at_ten_years (price : Rat)
    (hp : 0 ≤ price) :
    (reliefClawback.expected .established price 10).taxablePrice = some 0 := by
  simp only [reliefClawback]
  rw [ite_eq_left ⟨trivial, hp, by omega⟩]
  congr 1
  grind

theorem clawback_beyond_ten_years_none (price : Rat) (years : Nat)
    (hy : 10 < years) :
    (reliefClawback.expected .established price years).taxablePrice = none := by
  simp [reliefClawback, show ¬ years ≤ 10 by omega]

theorem clawback_unestablished_none (status : FactStatus)
    (price : Rat) (years : Nat) (h : status ≠ .established) :
    reliefClawback.expected status price years = ⟨status, none⟩ := by
  simp [reliefClawback, h]

theorem clawback_taxablePrice_antitone (price : Rat) (a b : Nat)
    (hp : 0 ≤ price) (hab : a ≤ b) (hb : b ≤ 10) :
    ∃ x y, (reliefClawback.expected .established price a).taxablePrice =
        some x ∧
      (reliefClawback.expected .established price b).taxablePrice =
        some y ∧ y ≤ x := by
  refine ⟨price * (1 - a / 10), price * (1 - b / 10), ?_, ?_, ?_⟩
  · simp [reliefClawback, hp, show a ≤ 10 by omega]
  · simp [reliefClawback, hp, hb]
  · have hcast : (a : Rat) ≤ b := by
      exact_mod_cast hab
    have h1 : 0 ≤ price * (((b : Rat) - a) / 10) :=
      Rat.mul_nonneg hp (by grind)
    grind


theorem clawback_tax_is_tenth_of_taxablePrice (price : Rat) (years : Nat)
    (hp : 0 ≤ price) (hy : years ≤ 10) :
    ∃ p, (reliefClawback.expected .established price years).taxablePrice =
        some p ∧ taxPayable.expected p = some (p / 10) := by
  refine ⟨price * (1 - years / 10), ?_, ?_⟩
  · simp [reliefClawback, hp, hy]
  · apply taxPayable_of_nonneg
    have hy' : (years : Rat) ≤ 10 := by exact_mod_cast hy
    have h : 0 ≤ (1 : Rat) - years / 10 := by grind
    exact Rat.mul_nonneg hp h

/-- 退回车辆退税（第15条）：纳税人将已征车辆购置税的车辆退回车辆
生产企业或者销售企业的，可以向主管税务机关申请退还车辆购置税；
退税额以已缴税款为基准，自缴纳税款之日至申请退税之日，每满一年
扣减百分之十。退税额为已缴税款乘以（1 − 满年数/10）；满年数超过
十年时扣减口径待法学复核，本模型不给出退税额。已缴税款为负属非法
输入，不给出退税额。 -/
@[legal_model] def returnRefund :
    LegalModel (FactStatus → Rat → Nat → RefundResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_054", "2019-07-01", 15, "1"⟩,
        "纳税人将已征车辆购置税的车辆退回车辆生产企业或者销售企业的，可以向主管税务机关申请退还车辆购置税。"⟩
     supporting :=
       [⟨⟨⟨.registered "cn_05_054", "2019-07-01", 15, "1"⟩,
          "退税额以已缴税款为基准，自缴纳税款之日至申请退税之日，每满一年扣减百分之十。"⟩,
         .relatedProvision,
         "退税额以已缴税款为基准，每满一年扣减百分之十。"⟩]
     methods := [.literal]
     conclusion := "已征税车辆退回生产或销售企业时可以申请退税，退税额以已缴税款为基准、按每满一年扣减百分之十确定。"
     scopeNote := "车辆是否已征税并退回生产企业或者销售企业由外部核定；满一年起算口径（自缴纳税款之日至申请退税之日）与满十年后扣减口径待法学复核，满年数超过十年时不给出退税额；结果为以已缴税款为基准、每满一年扣减百分之十的退税额，不是计税价格；已缴税款为负属非法输入，不给出退税额。"
     externalFacts := ["是否将已征车辆购置税的车辆退回车辆生产企业或者销售企业",
       "已缴车辆购置税税款（人民币元）",
       "自缴纳税款之日至申请退税之日已满年数"] },
   fun returned paidTax fullYears =>
     ⟨returned,
       if returned = .established ∧ 0 ≤ paidTax ∧ fullYears ≤ 10
       then some (paidTax * (1 - fullYears / 10)) else none⟩⟩

theorem refund_established_refundAmount (paid : Rat) (years : Nat)
    (hp : 0 ≤ paid) (hy : years ≤ 10) :
    returnRefund.expected .established paid years =
      ⟨.established, some (paid * (1 - years / 10))⟩ := by
  simp [returnRefund, hp, hy]

theorem refund_no_deduction_at_zero_years (paid : Rat)
    (hp : 0 ≤ paid) :
    (returnRefund.expected .established paid 0).refundAmount = some paid := by
  simp only [returnRefund]
  rw [ite_eq_left ⟨trivial, hp, by omega⟩]
  congr 1
  grind

theorem refund_full_deduction_at_ten_years (paid : Rat)
    (hp : 0 ≤ paid) :
    (returnRefund.expected .established paid 10).refundAmount = some 0 := by
  simp only [returnRefund]
  rw [ite_eq_left ⟨trivial, hp, by omega⟩]
  congr 1
  grind

theorem refund_beyond_ten_years_none (paid : Rat) (years : Nat)
    (hy : 10 < years) :
    (returnRefund.expected .established paid years).refundAmount = none := by
  simp [returnRefund, show ¬ years ≤ 10 by omega]

theorem refund_unestablished_none (status : FactStatus)
    (paid : Rat) (years : Nat) (h : status ≠ .established) :
    returnRefund.expected status paid years = ⟨status, none⟩ := by
  simp [returnRefund, h]

theorem refund_refundAmount_antitone (paid : Rat) (a b : Nat)
    (hp : 0 ≤ paid) (hab : a ≤ b) (hb : b ≤ 10) :
    ∃ x y, (returnRefund.expected .established paid a).refundAmount =
        some x ∧
      (returnRefund.expected .established paid b).refundAmount =
        some y ∧ y ≤ x := by
  refine ⟨paid * (1 - a / 10), paid * (1 - b / 10), ?_, ?_, ?_⟩
  · simp [returnRefund, hp, show a ≤ 10 by omega]
  · simp [returnRefund, hp, hb]
  · have hcast : (a : Rat) ≤ b := by
      exact_mod_cast hab
    have h1 : 0 ≤ paid * (((b : Rat) - a) / 10) :=
      Rat.mul_nonneg hp (by grind)
    grind

end CnLaw.Semantics.Economic.Taxation.VehiclePurchaseTaxAmountAndRefund
