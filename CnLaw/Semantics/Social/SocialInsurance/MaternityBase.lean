import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-
# 中华人民共和国社会保险法：生育津贴计发基数与新设单位上年度工资缺失（第53、54、56、57条）

法源：中华人民共和国社会保险法（2018年12月29日修正施行；全国骨架 law_id `cn_06_020`，
`CnLawNational.S.Social.S020`）。公开官方来源：国家法律法规数据库 https://flk.npc.gov.cn/ ，
核对日期 2026-12-15。

本模块依次核验：
- 第53条：职工参加生育保险，用人单位缴纳生育保险费，职工不缴纳；
- 第54条：用人单位已缴生育保险费的，职工享受生育保险待遇；未就业配偶享受生育医疗费用待遇；基金支付；待遇包括医疗费用与生育津贴；
- 第56条：职工有（一）女职工生育享受产假、（二）享受计划生育手术休假、（三）法律、法规规定的其他情形之一的可享受生育津贴；津贴按照职工所在用人单位上年度职工月平均工资计发；
- 第57条第1款：用人单位应当自成立之日起三十日内申请办理社会保险登记，经办机构应自收到申请之日起十五日内审核发证。

共用口径：事实以三值 `FactStatus` 表示；工资基数为整数“分”，以 `Option Nat` 表示已核定的
上年度/本年度职工月平均工资，`none` 表示上年度无该数据。第56条按官方现行文本完整列举三项
生育津贴情形并合并第54条用人单位已缴费要件。第57条30日、15日以整数日比较，届满日含本数。

未建模边界：不判断生育津贴发放月数/天数、产假天数、医疗费用目录或报销比例，不判断本年度
工资补位的具体地方口径或有权解释，不判断“法律、法规规定的其他情形”的开放外延，不处理
第55条医疗费用项目、第57条第2、3款变更注销及通报、第58条职工登记、第62条申报核定等其他条款。
既有 `SocialInsuranceBaseBounds`、`Assessment` 等模块不修改。
待法学复核：新设单位无上年度工资时第56条生育津贴计发基数缺失的线索（ae8231661021）。
-/
namespace CnLaw.Semantics.SocialInsurance.MaternityBase
open CnLaw CnLaw.Organization

/-- 防误报；不作为缺陷入库；待法学复核。证明辅助：三值否定成立等价于原状态为否定。 -/
@[legal_auxiliary "三值 FactStatus 的通用逻辑恒等式，不承载具体法律判断"]
theorem not_eq_established_iff (a : FactStatus) :
    FactStatus.not a = .established ↔ a = .negated := by
  cases a <;> decide

/-- 防误报；不作为缺陷入库；待法学复核。证明辅助：三值析取成立等价于任一析取项成立。 -/
@[legal_auxiliary "三值 FactStatus 的通用逻辑恒等式，不承载具体法律判断"]
theorem or_eq_established_iff (a b : FactStatus) :
    FactStatus.or a b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_source] def art53 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_020", "2018-12-29", 53, "1"⟩
  quotation := "职工应当参加生育保险，由用人单位按照国家规定缴纳生育保险费，职工不缴纳生育保险费。"

@[legal_source] def art54p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_020", "2018-12-29", 54, "1"⟩
  quotation := "用人单位已经缴纳生育保险费的，其职工享受生育保险待遇；职工未就业配偶按照国家规定享受生育医疗费用待遇。所需资金从生育保险基金中支付。"

@[legal_source] def art54p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_020", "2018-12-29", 54, "2"⟩
  quotation := "生育保险待遇包括生育医疗费用和生育津贴。"

@[legal_source] def art56p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_020", "2018-12-29", 56, "1"⟩
  quotation := "职工有下列情形之一的，可以按照国家规定享受生育津贴： （一）女职工生育享受产假； （二）享受计划生育手术休假； （三）法律、法规规定的其他情形。"

@[legal_source] def art56p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_020", "2018-12-29", 56, "2"⟩
  quotation := "生育津贴按照职工所在用人单位上年度职工月平均工资计发。"

@[legal_source] def art57p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_020", "2018-12-29", 57, "1"⟩
  quotation := "用人单位应当自成立之日起三十日内凭营业执照、登记证书或者单位印章，向当地社会保险经办机构申请办理社会保险登记。社会保险经办机构应当自收到申请之日起十五日内予以审核，发给社会保险登记证件。"

/-- 统一事实输入。上年度/本年度职工月平均工资以分计，`none` 表示无已核定数据；
第56条三项生育津贴情形分别记录。 -/
@[legal_model] structure MaternityCase where
  employee : FactStatus
  employerPaidMaternityInsurance : FactStatus
  unemployedSpouse : FactStatus
  maternityLeave : FactStatus
  familyPlanningSurgeryLeave : FactStatus
  otherStatutoryCircumstance : FactStatus
  priorYearAverageMonthlyWageFen : Option Nat
  currentYearAverageMonthlyWageFen : Option Nat
  registrationApplied : FactStatus
  registrationApplicationDay : Option Nat
  establishmentElapsedDays : Option Nat

/-! ## 第53条：生育保险参保与缴费主体 -/

@[legal_model] structure Art53Outcome where
  participationDuty : FactStatus
  employerContributionDuty : FactStatus
  employeeContributionDuty : FactStatus

@[legal_model] def art53Contribution (c : MaternityCase) : Art53Outcome :=
  { participationDuty := c.employee
    employerContributionDuty := c.employee
    employeeContributionDuty := .negated }

@[legal_model] def art53Binding : LegalModel (MaternityCase → Art53Outcome) :=
  ⟨{ source := art53, methods := [.literal]
     conclusion := "职工应当参加生育保险，由用人单位按国家规定缴费，职工本人不缴费。"
     scopeNote := "只判断参保与缴费主体分工，不判断缴费费率、基数或欠缴后果。"
     externalFacts := ["主体是否职工身份、用人单位是否依法缴费。"] },
   art53Contribution⟩

/-- 防误报；不作为缺陷入库；待法学复核。
职工参加义务与单位缴费义务以职工身份触发；职工不缴费。 -/
theorem art53_iff (c : MaternityCase) :
    ((art53Contribution c).participationDuty = .established ↔
      c.employee = .established) ∧
    ((art53Contribution c).employerContributionDuty = .established ↔
      c.employee = .established) ∧
      (art53Contribution c).employeeContributionDuty = .negated := by
  unfold art53Contribution
  simp

/-! ## 第54条：生育保险待遇范围与基金支付 -/

@[legal_model] structure Art54Outcome where
  employeeBenefit : FactStatus
  spouseMedicalBenefit : FactStatus
  fundPayment : FactStatus

@[legal_model] def art54Benefits (c : MaternityCase) : Art54Outcome :=
  let employeeBenefit :=
    FactStatus.all [c.employee, c.employerPaidMaternityInsurance]
  { employeeBenefit := employeeBenefit
    spouseMedicalBenefit :=
      FactStatus.all [c.employee, c.employerPaidMaternityInsurance, c.unemployedSpouse]
    fundPayment := employeeBenefit }

@[legal_model] def art54Binding : LegalModel (MaternityCase → Art54Outcome) :=
  ⟨{ source := art54p1, methods := [.literal]
     supporting := [⟨art54p2, .relatedProvision, "生育保险待遇包括生育医疗费用和生育津贴。"⟩]
     conclusion := "用人单位已缴生育保险费的，其职工享受生育保险待遇；职工未就业配偶享受生育医疗费用待遇；所需资金从生育保险基金支付，待遇包含医疗费用与生育津贴。职工待遇与基金支付均以职工身份和单位已缴费为前提。"
     scopeNote := "只判断职工身份与单位缴费两项前提下的待遇及基金支付触发，不判断待遇具体金额、医疗费用目录或配偶资格细则。"
     externalFacts := ["是否职工身份、用人单位是否已缴生育保险费、职工未就业配偶身份及国家规定条件。"] },
   art54Benefits⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art54_iff (c : MaternityCase) :
    ((art54Benefits c).employeeBenefit = .established ↔
      c.employee = .established ∧ c.employerPaidMaternityInsurance = .established) ∧
    ((art54Benefits c).spouseMedicalBenefit = .established ↔
      c.employee = .established ∧ c.employerPaidMaternityInsurance = .established ∧
        c.unemployedSpouse = .established) := by
  unfold art54Benefits
  simp [FactStatus.all, FactStatus.and_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。
单位缴费成立时基金支付成立；单位未缴费时两项待遇均不成立且基金支付不成立。 -/
theorem art54_fundPayment_iff (c : MaternityCase) :
    (art54Benefits c).fundPayment = .established ↔
      c.employee = .established ∧ c.employerPaidMaternityInsurance = .established := by
  unfold art54Benefits
  simp [FactStatus.all, FactStatus.and_eq_established_iff]

/-! ## 第56条：生育津贴三项情形与上年度月平均工资计发基数 -/

@[legal_model] def eligibleCircumstance (c : MaternityCase) : FactStatus :=
  FactStatus.or c.maternityLeave
    (FactStatus.or c.familyPlanningSurgeryLeave c.otherStatutoryCircumstance)

@[legal_model] def eligibleCircumstanceBinding : LegalModel (MaternityCase → FactStatus) :=
  ⟨{ source := art56p1, methods := [.literal]
     conclusion := "第56条第1款列举三项情形：女职工生育享受产假、享受计划生育手术休假、法律、法规规定的其他情形；任一项成立即符合生育津贴情形要件。"
     scopeNote := "仅判断三项法定情形任一项是否成立，不判断“法律、法规规定的其他情形”的具体外延或产假、手术休假事实。"
     externalFacts := ["女职工生育享受产假、享受计划生育手术休假及法律、法规规定的其他情形事实。"] },
   eligibleCircumstance⟩

/-- 防误报；不作为缺陷入库；待法学复核。
三项情形任一成立即符合第56条第1款的情形要件；均不成立或不明时按三值逻辑保留。 -/
theorem eligibleCircumstance_iff (c : MaternityCase) :
    eligibleCircumstance c = .established ↔
      c.maternityLeave = .established ∨
        c.familyPlanningSurgeryLeave = .established ∨
        c.otherStatutoryCircumstance = .established := by
  unfold eligibleCircumstance
  simp only [or_eq_established_iff]

@[legal_model] structure AllowanceOutcome where
  entitlement : FactStatus
  monthlyBaseFen : Option Nat
  baseGap : FactStatus

/-- `fallback = false`：严格按第56条第2款以上年度职工月平均工资计发；
`fallback = true`：候选补位读法，上年度无数据时以本年度月平均工资补位。 -/
@[legal_model] def maternityAllowance (fallback : Bool) (c : MaternityCase) :
    AllowanceOutcome :=
  let entitled :=
    FactStatus.all [c.employee, c.employerPaidMaternityInsurance, eligibleCircumstance c]
  let base :=
    if fallback then
      match c.priorYearAverageMonthlyWageFen with
      | some wage => some wage
      | none => c.currentYearAverageMonthlyWageFen
    else c.priorYearAverageMonthlyWageFen
  let gap :=
    match base with
    | some _ => .negated
    | none => entitled
  { entitlement := entitled
    monthlyBaseFen := base
    baseGap := gap }

@[legal_model] def maternityAllowanceBinding :
    LegalModel (Bool → MaternityCase → AllowanceOutcome) :=
  ⟨{ source := art56p1, methods := [.literal, .systematic]
     supporting :=
       [⟨art56p2, .relatedProvision, "生育津贴按职工所在用人单位上年度职工月平均工资计发。"⟩,
        ⟨art54p1, .relatedProvision, "职工享受生育保险待遇以用人单位已缴生育保险费为条件，并与第56条津贴要件结合。"⟩]
     conclusion := "职工符合第56条第1款三项法定情形之一且用人单位已缴费的，其生育津贴按用人单位上年度职工月平均工资计发；上年度无工资数据时严格文义下计发基数缺失。"
     scopeNote := "只判断津贴享受要件与月计发基数有无，不计算发放月数或津贴总额，也不把本年度补位当作现行明文。"
     assumptions := ["上年度/本年度月平均工资均以整数分计；选项 none 表示无已核定数据，不视为零工资。", "fallback 参数仅用于候选解释对照，不代表有权解释。"]
     externalFacts := ["是否职工身份、用人单位是否已缴生育保险费、是否符合第56条所列情形、上年度及本年度月平均工资数据。"] },
   maternityAllowance⟩

/-- 防误报；不作为缺陷入库；待法学复核。
严格按上年度平均工资口径时，基数缺失当且仅当单位已缴、情形符合且上年度无数据。 -/
theorem maternityAllowance_gap_iff (c : MaternityCase) :
    (maternityAllowance false c).baseGap = .established ↔
      c.employee = .established ∧
        c.employerPaidMaternityInsurance = .established ∧
        eligibleCircumstance c = .established ∧
        c.priorYearAverageMonthlyWageFen = none := by
  unfold maternityAllowance
  cases hp : c.priorYearAverageMonthlyWageFen with
  | some w => simp
  | none => simp [FactStatus.all, FactStatus.and_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。
本年度补位读法下，仅当单位已缴、情形符合且上年度与本年度数据均缺失时仍存在基数缺口。 -/
theorem maternityAllowance_fallback_gap_iff (c : MaternityCase) :
    (maternityAllowance true c).baseGap = .established ↔
      c.employee = .established ∧
        c.employerPaidMaternityInsurance = .established ∧
        eligibleCircumstance c = .established ∧
        c.priorYearAverageMonthlyWageFen = none ∧
        c.currentYearAverageMonthlyWageFen = none := by
  unfold maternityAllowance
  cases hp : c.priorYearAverageMonthlyWageFen with
  | some w => simp
  | none =>
      cases hc : c.currentYearAverageMonthlyWageFen with
      | some w => simp
      | none => simp [FactStatus.all, FactStatus.and_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。
上年度与本年度工资数据均缺失时，严格文义与本年度补位两种算法均无基数且缺口状态一致。 -/
theorem bothYears_missing_agree (c : MaternityCase)
    (hPrior : c.priorYearAverageMonthlyWageFen = none)
    (hCurrent : c.currentYearAverageMonthlyWageFen = none) :
    (maternityAllowance false c).monthlyBaseFen = none ∧
      (maternityAllowance true c).monthlyBaseFen = none ∧
      (maternityAllowance false c).baseGap = (maternityAllowance true c).baseGap := by
  unfold maternityAllowance
  simp [hPrior, hCurrent]

/-- 防误报；不作为缺陷入库；待法学复核。
上年度数据存在时，两读法均采上年度月平均工资作为基数。 -/
theorem priorYear_preserved (c : MaternityCase) (w : Nat)
    (hPrior : c.priorYearAverageMonthlyWageFen = some w) :
    (maternityAllowance false c).monthlyBaseFen = some w ∧
      (maternityAllowance true c).monthlyBaseFen = some w ∧
      (maternityAllowance false c).baseGap = .negated ∧
      (maternityAllowance true c).baseGap = .negated := by
  unfold maternityAllowance
  simp [hPrior]

/-- 防误报；不作为缺陷入库；待法学复核。
合成回归：新设单位上年度无数据但本年度有数据时，严格文义基数缺口成立，
本年度补位读法可得到基数；单位未缴费或情形不符时缺口不成立；零工资数据不作为缺失。 -/
theorem maternityBaseExamples :
    let c : MaternityCase :=
      ⟨.established, .established, .negated, .established, .negated, .negated, none,
        some 100000, .established, some 1, some 40⟩
    (maternityAllowance false c).monthlyBaseFen = none ∧
    (maternityAllowance false c).baseGap = .established ∧
    (maternityAllowance true c).monthlyBaseFen = some 100000 ∧
    (maternityAllowance true c).baseGap = .negated ∧
    (maternityAllowance true { c with currentYearAverageMonthlyWageFen := none }).baseGap =
      .established ∧
    (maternityAllowance false { c with employerPaidMaternityInsurance := .negated }).baseGap =
      .negated ∧
    (maternityAllowance false { c with maternityLeave := .negated }).baseGap = .negated ∧
    (maternityAllowance false { c with priorYearAverageMonthlyWageFen := some 0 }).monthlyBaseFen =
      some 0 ∧
    (maternityAllowance false { c with priorYearAverageMonthlyWageFen := some 0 }).baseGap =
      .negated := by
  decide

/-- 防误报；不作为缺陷入库；待法学复核。
合成回归：分别单独满足三项第56条情形之一时，情形要件均成立。 -/
theorem art56EligibilityExamples :
    let base : MaternityCase :=
      ⟨.established, .established, .negated, .negated, .negated, .negated, none,
        some 100000, .established, some 1, some 40⟩
    eligibleCircumstance base = .negated ∧
    eligibleCircumstance { base with maternityLeave := .established } = .established ∧
    eligibleCircumstance { base with familyPlanningSurgeryLeave := .established } = .established ∧
    eligibleCircumstance { base with otherStatutoryCircumstance := .established } = .established := by
  decide

/-! ## 第57条第1款：成立后三十日内申请社会保险登记与十五日内审核 -/

@[legal_model] def registrationBreach (c : MaternityCase) : FactStatus :=
  match c.registrationApplied with
  | .established =>
      match c.registrationApplicationDay with
      | some day => if day ≤ 30 then .negated else .established
      | none => .undetermined
  | .negated =>
      match c.establishmentElapsedDays with
      | some day => if day ≤ 30 then .negated else .established
      | none => .undetermined
  | .undetermined => .undetermined

@[legal_model] def registrationBinding : LegalModel (MaternityCase → FactStatus) :=
  ⟨{ source := art57p1, methods := [.literal]
     conclusion := "用人单位应自成立之日起三十日内申请办理社会保险登记；第三十日含本数。"
     scopeNote := "只判断第57条第1款用人单位申请登记期限是否届满或逾期；同款经办机构审核发证期限另由 art57ReviewBreach 建模，不判断变更注销或通报程序。"
     assumptions := ["以成立之日起的整数日数计数，第三十日含本数。"]
     externalFacts := ["是否已申请、申请日距成立日天数、未申请时查询距成立日天数。"] },
   registrationBreach⟩

/-- 第57条第1款经办机构审核发证输入：是否收到申请及自收到申请之日起的核定日数。 -/
@[legal_model] structure Art57ReviewCase where
  applicationReceived : FactStatus
  reviewElapsedDays : Option Nat

@[legal_model] def art57ReviewBreach (c : Art57ReviewCase) : FactStatus :=
  match c.applicationReceived with
  | .negated => .negated
  | .established =>
      match c.reviewElapsedDays with
      | some day => if day ≤ 15 then .negated else .established
      | none => .undetermined
  | .undetermined => .undetermined

@[legal_model] def art57ReviewBinding : LegalModel (Art57ReviewCase → FactStatus) :=
  ⟨{ source := art57p1, methods := [.literal]
     conclusion := "社会保险经办机构应自收到申请之日起十五日内予以审核并发给社会保险登记证件；第十五日含本数。"
     scopeNote := "只判断第57条第1款经办机构审核期限是否届满或逾期，不判断审核实体标准或审查结果。"
     assumptions := ["以收到申请之日起的整数日数计数，第十五日含本数。"]
     externalFacts := ["是否收到申请、自收到申请之日起的核定日数。"] },
   art57ReviewBreach⟩

/-- 防误报；不作为缺陷入库；待法学复核。
经办机构收到申请后，审核日不超过十五日不构成逾期，超过十五日构成逾期。 -/
theorem art57_reviewBreach_iff (c : Art57ReviewCase) (d : Nat)
    (hReceived : c.applicationReceived = .established)
    (hDay : c.reviewElapsedDays = some d) :
    art57ReviewBreach c = .established ↔ 15 < d := by
  unfold art57ReviewBreach
  rw [hReceived, hDay]
  by_cases h : d ≤ 15
  · have hnot : ¬ 15 < d := by omega
    simp [h, hnot]
  · have hlt : 15 < d := by omega
    simp [h, hlt]

/-- 防误报；不作为缺陷入库；待法学复核。
合成回归：经办机构收到申请后第十五日审核不逾期，第十六日逾期，未收到申请不逾期，日数未知待定。 -/
theorem art57_reviewExamples :
    let c : Art57ReviewCase := ⟨.established, some 15⟩
    art57ReviewBreach c = .negated ∧
    art57ReviewBreach { c with reviewElapsedDays := some 16 } = .established ∧
    art57ReviewBreach { c with applicationReceived := .negated } = .negated ∧
    art57ReviewBreach { c with reviewElapsedDays := none } = .undetermined := by
  decide

/-- 防误报；不作为缺陷入库；待法学复核。
已申请时，申请日不超过三十日不构成逾期，超过三十日构成逾期。 -/
theorem art57_lateApplication_iff (c : MaternityCase) (d : Nat)
    (hApplied : c.registrationApplied = .established)
    (hDay : c.registrationApplicationDay = some d) :
    registrationBreach c = .established ↔ 30 < d := by
  unfold registrationBreach
  rw [hApplied, hDay]
  by_cases h : d ≤ 30
  · have hnot : ¬ 30 < d := by omega
    simp [h, hnot]
  · have hlt : 30 < d := by omega
    simp [h, hlt]

/-- 防误报；不作为缺陷入库；待法学复核。
未申请时，成立后未满或恰满三十日不构成逾期，超过三十日构成逾期。 -/
theorem art57_noApplication_iff (c : MaternityCase) (d : Nat)
    (hNotApplied : c.registrationApplied = .negated)
    (hElapsed : c.establishmentElapsedDays = some d) :
    registrationBreach c = .established ↔ 30 < d := by
  unfold registrationBreach
  rw [hNotApplied, hElapsed]
  by_cases h : d ≤ 30
  · have hnot : ¬ 30 < d := by omega
    simp [h, hnot]
  · have hlt : 30 < d := by omega
    simp [h, hlt]

/-- 防误报；不作为缺陷入库；待法学复核。
合成回归：第三十日申请/未满三十日不逾期，第三十一日申请/成立后第三十一日未申请逾期，
申请日未知保留待定。 -/
theorem registrationExamples :
    let c : MaternityCase :=
      ⟨.established, .established, .negated, .established, .negated, .negated, none,
        some 100000, .established, some 30, some 31⟩
    registrationBreach c = .negated ∧
    registrationBreach { c with registrationApplicationDay := some 31 } = .established ∧
    registrationBreach { c with registrationApplied := .negated, establishmentElapsedDays := some 30 } = .negated ∧
    registrationBreach { c with registrationApplied := .negated, establishmentElapsedDays := some 31 } = .established ∧
    registrationBreach { c with registrationApplicationDay := none } = .undetermined ∧
    registrationBreach { c with registrationApplied := .undetermined } = .undetermined := by
  decide

/-! ## 候选解释登记：全部 unverified，不进入现行规则集 -/

@[legal_model] def literalPriorYearCandidate : Interpretation.Candidate MaternityCase :=
  { id := "social-maternity-prior-year-literal"
    provisionId := "cn_06_020:2018-12-29:56.2"
    methods := [.literal]
    basis := { kind := .statutoryText
               sourceTitle := "中华人民共和国社会保险法第56条第2款"
               effectiveDate := some 20181229
               scopeNote := "仅按上年度职工月平均工资计发，不补充本年度补位规则。" }
    status := .unverified
    applies := fun c => c.employee = .established ∧
      c.employerPaidMaternityInsurance = .established ∧
      eligibleCircumstance c = .established ∧ c.priorYearAverageMonthlyWageFen = none
    holds := fun c => (maternityAllowance false c).baseGap = .established }

@[legal_model] def currentYearFallbackCandidate : Interpretation.Candidate MaternityCase :=
  { id := "social-maternity-current-year-fallback"
    provisionId := "cn_06_020:2018-12-29:56.2"
    methods := [.systematic, .purposive]
    basis := { kind := .counterfactualOrDraft
               sourceTitle := "待核实的地方性规定或经办口径（本年度工资补位假设）"
               scopeNote := "本年度补位尚无本条明文，具体补位规则待检索核实；当前仅作尚无依据的反事实/草案对照假设。" }
    status := .unverified
    applies := fun c => c.employee = .established ∧
      c.employerPaidMaternityInsurance = .established ∧
      eligibleCircumstance c = .established ∧ c.priorYearAverageMonthlyWageFen = none
    holds := fun c => (maternityAllowance true c).baseGap = .established }

@[legal_model] def maternityCandidates :
    List (Interpretation.Candidate MaternityCase) :=
  [literalPriorYearCandidate, currentYearFallbackCandidate]

@[legal_model] def maternityCandidateBinding :
    LegalModel (Unit → List (Interpretation.Candidate MaternityCase)) :=
  ⟨{ source := art56p2, methods := [.literal, .systematic, .purposive]
     supporting :=
       [⟨art56p1, .relatedProvision, "津贴享受以第56条所列情形为要件。"⟩,
        ⟨art54p1, .relatedProvision, "职工享受待遇以用人单位已缴生育保险费为条件。"⟩]
     conclusion := "第56条第2款把津贴计发绑定于上年度单位职工月平均工资；新设单位或上年度无工资数据时严格文义基数缺失，是否允许本年度数据补位需配套规则明确，候选均未获有权确认。"
     scopeNote := "候选全部 unverified，不进入现行规则集；不擅自认定立法缺陷、解释空白或有意留白。"
     externalFacts := ["各地经办口径、规范性文件或有权解释是否规定补位规则，均未在本模块内核定。"] },
   fun _ => maternityCandidates⟩

/-- 防误报；不作为缺陷入库；待法学复核。
两项候选解释均未进入现行规则集。 -/
theorem maternityCandidates_unverified :
    maternityCandidates.all (fun cand => cand.isCurrent = false) = true := by
  decide

/-- 防误报；不作为缺陷入库；待法学复核。
在同一新设单位无上年度、有本年度工资数据情形下，两项候选解释给出相反基数缺口结论。 -/
theorem maternityCandidates_disagree :
    Interpretation.DisagreeOn
      (fun c : MaternityCase =>
        literalPriorYearCandidate.applies c ∧ currentYearFallbackCandidate.applies c)
      literalPriorYearCandidate.holds currentYearFallbackCandidate.holds := by
  refine ⟨⟨.established, .established, .negated, .established, .negated, .negated, none,
      some 100000, .established, some 1, some 40⟩, ?_, ?_⟩
  · simp only [literalPriorYearCandidate, currentYearFallbackCandidate, maternityAllowance,
      FactStatus.all, FactStatus.and, FactStatus.or, eligibleCircumstance]
    decide
  · left
    constructor
    · simp only [literalPriorYearCandidate, maternityAllowance]
      decide
    · simp only [currentYearFallbackCandidate, maternityAllowance]
      decide

/-- 防误报；不作为缺陷入库；待法学复核。
上年度与本年度工资数据均缺失时，两项候选解释对同一缺口命题给出相同结论（均保留缺口），
分歧仅在补位路径确有可补位数据时出现。 -/
theorem maternityCandidates_agree_whenBothYearsMissing (c : MaternityCase)
    (hPrior : c.priorYearAverageMonthlyWageFen = none)
    (hCurrent : c.currentYearAverageMonthlyWageFen = none) :
    (literalPriorYearCandidate.holds c ↔ currentYearFallbackCandidate.holds c) := by
  have h := bothYears_missing_agree c hPrior hCurrent
  show (maternityAllowance false c).baseGap = .established ↔
    (maternityAllowance true c).baseGap = .established
  rw [h.2.2]

/-- 防误报；不作为缺陷入库；待法学复核。
合成回归：职工身份否定或待定时，第54条职工待遇、基金支付与第56条津贴资格/基数缺口
及两项候选适用域均相应否定或待定。 -/
theorem art54_employeeIdentityExamples :
    let c : MaternityCase :=
      ⟨.negated, .established, .negated, .established, .negated, .negated, none,
        some 100000, .established, some 1, some 40⟩
    (art54Benefits c).employeeBenefit = .negated ∧
    (art54Benefits c).fundPayment = .negated ∧
    (art54Benefits { c with employee := .undetermined }).employeeBenefit = .undetermined ∧
    (art54Benefits { c with employee := .undetermined }).fundPayment = .undetermined ∧
    (art54Benefits { c with unemployedSpouse := .established }).employeeBenefit = .negated ∧
    (art54Benefits { c with unemployedSpouse := .established }).spouseMedicalBenefit =
      .negated := by
  decide

/-- 防误报；不作为缺陷入库；待法学复核。
合成回归：职工身份否定或待定时，第56条津贴资格与基数缺口及两项候选适用域同步受限。 -/
theorem art56_employeeIdentityExamples :
    let c : MaternityCase :=
      ⟨.negated, .established, .negated, .established, .negated, .negated, none,
        some 100000, .established, some 1, some 40⟩
    (maternityAllowance false c).entitlement = .negated ∧
    (maternityAllowance false c).baseGap = .negated ∧
    (maternityAllowance true c).baseGap = .negated ∧
    (maternityAllowance false { c with employee := .undetermined }).entitlement =
      .undetermined ∧
    (maternityAllowance false { c with employee := .undetermined }).baseGap =
      .undetermined ∧
    ¬ literalPriorYearCandidate.applies c ∧
    ¬ currentYearFallbackCandidate.applies c ∧
    let d : MaternityCase := { c with employee := .established }
    literalPriorYearCandidate.applies d ∧
    currentYearFallbackCandidate.applies d := by
  simp only [literalPriorYearCandidate, currentYearFallbackCandidate]
  decide

end CnLaw.Semantics.SocialInsurance.MaternityBase
