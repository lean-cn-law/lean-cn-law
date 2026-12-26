import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LawSource

/-!
# 《中华人民共和国商业银行法》第三章、第八章、第九章：民事责任、纪律处分、行政救济与附则

本模块补全第一批模块未覆盖的 model 条文，形式化第 73 条第 1 款（迟延履行利息及其他民事责任）、
第 84 至 90 条（工作人员受贿、贪污挪用、玩忽职守、泄露秘密、强令发放贷款的责任结构，任职资格取消
与银行业禁业，行政处罚的司法救济）以及第 92 至 95 条（外资银行、信用合作社、邮政企业的适用与施行
日期）。第 73 条第 2 款与第 79 条已由 `CommercialBankFines` 覆盖，本模块不重复建模。
所有事实认定（是否构成犯罪、损失数额、情节轻重、是否尚不构成犯罪）由司法机关或主管机关认定，
不在本模块数值结论范围内。第 89 条第二款罚款幅度按含本数读取，与既有罚款模块口径一致。
-/

namespace CnLaw.Semantics.CommercialBankAccountability

open CnLaw CnLaw.LawSource CnLaw.LegalModel

@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "cn_03_008", "2015-10-01", ArticleId.ordinary 90, "0"⟩
  quotation := "商业银行及其工作人员对国务院银行业监督管理机构、中国人民银行的处罚决定不服的，可以依照《中华人民共和国行政诉讼法》的规定向人民法院提起诉讼。"

@[legal_model] structure AccountabilityJudgments where
  -- 第 73 条第 1 款
  civilLiabilityGroundCount : Nat
  delayInterestApplies : Bool
  otherCivilLiabilityPreserved : Bool
  delayInterest : Nat → Nat → Nat
  -- 第 84 条
  briberyCriminalLiability : Bool
  briberyDisciplineIfNotCrime : Bool
  briberyLossCompensation : Bool
  -- 第 85 条
  embezzlementCriminalLiability : Bool
  embezzlementDisciplineIfNotCrime : Bool
  protectedFundOwners : Nat
  -- 第 86 条
  derelictionDiscipline : Bool
  derelictionCriminalIfCrime : Bool
  favoritismLossCompensation : Bool
  -- 第 87 条
  leakDiscipline : Bool
  leakCriminalIfCrime : Bool
  leakedSecretTypes : Nat
  -- 第 88 条
  coercionDiscipline : Bool
  coercionCompensationOnLoss : Bool
  failureToRefuseDiscipline : Bool
  failureToRefuseCompensation : Bool
  -- 第 89 条
  qualificationCancellationAllowed : Bool
  bankingBanAllowed : Bool
  lifetimeBanAllowed : Bool
  warningAllowed : Bool
  fineMinimum : Nat
  fineMaximum : Nat
  fineInRange : Nat → Bool
  -- 第 90 条
  judicialReviewAvailable : Bool
  bankMaySue : Bool
  staffMaySue : Bool
  -- 第 92 条
  foreignBankTypeCount : Nat
  thisLawAppliesToForeignBanks : Bool
  specialRulePrevails : Bool
  -- 第 93 条
  creditCoopTypeCount : Nat
  creditCoopListedBusinessCount : Nat
  thisLawAppliesToCreditCoops : Bool
  -- 第 94 条
  postalEnterpriseCovered : Bool
  thisLawAppliesToPostalBusiness : Bool
  -- 第 95 条
  effectiveYear : Nat
  effectiveMonth : Nat
  effectiveDay : Nat
  effectiveDateCode : Nat

@[legal_model] def moduleJudgments : AccountabilityJudgments where
  civilLiabilityGroundCount := 4
  delayInterestApplies := true
  otherCivilLiabilityPreserved := true
  delayInterest := fun days rate => days * rate
  briberyCriminalLiability := true
  briberyDisciplineIfNotCrime := true
  briberyLossCompensation := true
  embezzlementCriminalLiability := true
  embezzlementDisciplineIfNotCrime := true
  protectedFundOwners := 2
  derelictionDiscipline := true
  derelictionCriminalIfCrime := true
  favoritismLossCompensation := true
  leakDiscipline := true
  leakCriminalIfCrime := true
  leakedSecretTypes := 2
  coercionDiscipline := true
  coercionCompensationOnLoss := true
  failureToRefuseDiscipline := true
  failureToRefuseCompensation := true
  qualificationCancellationAllowed := true
  bankingBanAllowed := true
  lifetimeBanAllowed := true
  warningAllowed := true
  fineMinimum := 50_000
  fineMaximum := 500_000
  fineInRange := fun amount => decide (50_000 ≤ amount ∧ amount ≤ 500_000)
  judicialReviewAvailable := true
  bankMaySue := true
  staffMaySue := true
  foreignBankTypeCount := 3
  thisLawAppliesToForeignBanks := true
  specialRulePrevails := true
  creditCoopTypeCount := 2
  creditCoopListedBusinessCount := 3
  thisLawAppliesToCreditCoops := true
  postalEnterpriseCovered := true
  thisLawAppliesToPostalBusiness := true
  effectiveYear := 2015
  effectiveMonth := 10
  effectiveDay := 1
  effectiveDateCode := 20151001

@[legal_model] def statuteModel : LegalModel AccountabilityJudgments :=
  ⟨{ source := statuteText, methods := [.literal, .systematic]
     conclusion := "商业银行及其工作人员对国务院银行业监督管理机构、中国人民银行的处罚决定不服的可依法向人民法院提起诉讼；第 89 条罚款幅度为五万元以上五十万元以下，可取消任职资格直至终身、禁止从事银行业工作直至终身；外资银行、信用合作社、邮政企业适用本法有关规定；本法自 2015 年 10 月 1 日起施行。"
     scopeNote := "仅建模第 73 条第 1 款、第 84 至 90 条与第 92 至 95 条的责任路径、罚款幅度、适用主体与施行日期结构；第 73 条第 2 款与第 79 条由 CommercialBankFines 另行覆盖，本模块不重复。"
     externalFacts := ["是否构成犯罪、违法所得与损失数额、情节轻重、尚不构成犯罪时的纪律处分与具体裁量、实际适用的特别规定。"] },
   moduleJudgments⟩

/-! ## 第 73 条第 1 款：民事责任与迟延履行利息 -/

theorem civil_liability_ground_count : moduleJudgments.civilLiabilityGroundCount = 4 := rfl

theorem delay_interest_zero_days (rate : Nat) :
    moduleJudgments.delayInterest 0 rate = 0 := by
  simp [moduleJudgments]

theorem delay_interest_monotone_days (d d' rate : Nat) (h : d ≤ d') :
    moduleJudgments.delayInterest d rate ≤ moduleJudgments.delayInterest d' rate := by
  unfold moduleJudgments
  dsimp only
  exact Nat.mul_le_mul_right rate h

theorem delay_interest_positive (d rate : Nat) (hd : 0 < d) (hr : 0 < rate) :
    0 < moduleJudgments.delayInterest d rate := by
  unfold moduleJudgments
  dsimp only
  exact Nat.mul_pos hd hr

theorem article73_civil_liability_axes :
    moduleJudgments.delayInterestApplies = true ∧
    moduleJudgments.otherCivilLiabilityPreserved = true := by
  decide

/-! ## 第 84 条：受贿、回扣、手续费的刑事责任、纪律处分与赔偿责任 -/

theorem bribery_liability_routes :
    moduleJudgments.briberyCriminalLiability = true ∧
    moduleJudgments.briberyDisciplineIfNotCrime = true := by
  decide

theorem bribery_loss_compensation : moduleJudgments.briberyLossCompensation = true := rfl

/-! ## 第 85 条：贪污、挪用、侵占本行或客户资金的责任 -/

theorem embezzlement_liability_routes :
    moduleJudgments.embezzlementCriminalLiability = true ∧
    moduleJudgments.embezzlementDisciplineIfNotCrime = true := by
  decide

theorem protected_fund_owners_count : moduleJudgments.protectedFundOwners = 2 := rfl

/-! ## 第 86 条：玩忽职守与徇私发放贷款、提供担保的责任 -/

theorem dereliction_liability_routes :
    moduleJudgments.derelictionDiscipline = true ∧
    moduleJudgments.derelictionCriminalIfCrime = true := by
  decide

theorem favoritism_loss_compensation : moduleJudgments.favoritismLossCompensation = true := rfl

/-! ## 第 87 条：泄露国家秘密、商业秘密的责任 -/

theorem leak_liability_routes :
    moduleJudgments.leakDiscipline = true ∧
    moduleJudgments.leakCriminalIfCrime = true := by
  decide

theorem leaked_secret_type_count : moduleJudgments.leakedSecretTypes = 2 := rfl

/-! ## 第 88 条：强令发放贷款、提供担保的责任 -/

theorem coercion_liability :
    moduleJudgments.coercionDiscipline = true ∧
    moduleJudgments.coercionCompensationOnLoss = true := by
  decide

theorem failure_to_refuse_liability :
    moduleJudgments.failureToRefuseDiscipline = true ∧
    moduleJudgments.failureToRefuseCompensation = true := by
  decide

/-! ## 第 89 条：任职资格取消、银行业禁业与罚款幅度 -/

theorem qualification_sanctions_allowed :
    moduleJudgments.qualificationCancellationAllowed = true ∧
    moduleJudgments.bankingBanAllowed = true ∧
    moduleJudgments.lifetimeBanAllowed = true := by
  decide

theorem fine_range_iff (amount : Nat) :
    moduleJudgments.fineInRange amount = true ↔
      50_000 ≤ amount ∧ amount ≤ 500_000 := by
  simp [moduleJudgments]

theorem fine_range_boundary :
    moduleJudgments.fineInRange 50_000 = true ∧
    moduleJudgments.fineInRange 49_999 = false ∧
    moduleJudgments.fineInRange 500_000 = true ∧
    moduleJudgments.fineInRange 500_001 = false := by
  decide

theorem fine_range_nonempty :
    moduleJudgments.fineMinimum ≤ moduleJudgments.fineMaximum := by
  decide

theorem article89_warning_and_fine :
    moduleJudgments.warningAllowed = true ∧
    moduleJudgments.fineMinimum = 50_000 ∧
    moduleJudgments.fineMaximum = 500_000 := by
  decide

/-! ## 第 90 条：行政处罚的司法救济 -/

theorem judicial_review_available : moduleJudgments.judicialReviewAvailable = true := rfl

theorem judicial_review_plaintiffs :
    moduleJudgments.bankMaySue = true ∧
    moduleJudgments.staffMaySue = true := by
  decide

/-! ## 第 92 条：外资银行、中外合资商业银行、外国商业银行分行的适用 -/

theorem foreign_bank_type_count : moduleJudgments.foreignBankTypeCount = 3 := rfl

theorem foreign_bank_application :
    moduleJudgments.thisLawAppliesToForeignBanks = true ∧
    moduleJudgments.specialRulePrevails = true := by
  decide

/-! ## 第 93 条：城市、农村信用合作社的适用 -/

theorem credit_coop_type_count : moduleJudgments.creditCoopTypeCount = 2 := rfl

theorem credit_coop_listed_business_count : moduleJudgments.creditCoopListedBusinessCount = 3 := rfl

theorem credit_coop_application : moduleJudgments.thisLawAppliesToCreditCoops = true := rfl

/-! ## 第 94 条：邮政企业的适用 -/

theorem postal_enterprise_covered : moduleJudgments.postalEnterpriseCovered = true := rfl

theorem postal_business_application : moduleJudgments.thisLawAppliesToPostalBusiness = true := rfl

/-! ## 第 95 条：施行日期 -/

theorem effective_date_values :
    moduleJudgments.effectiveYear = 2015 ∧
    moduleJudgments.effectiveMonth = 10 ∧
    moduleJudgments.effectiveDay = 1 := by
  decide

theorem effective_date_code : moduleJudgments.effectiveDateCode = 20151001 := rfl

end CnLaw.Semantics.CommercialBankAccountability
