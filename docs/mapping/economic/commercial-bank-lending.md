## 商业银行法：贷款审慎规则、担保与资产负债比例

[《中华人民共和国商业银行法》](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=7126)（2015 年 8 月 29 日第二次修正，2015 年 10 月 1 日施行）。模型位于 [`CommercialBankLending.lean`](../../../CnLaw/Semantics/Economic/FinancialRegulation/CommercialBankLending.lean)，覆盖第 35、36、37、38、39、40、41、42、43、45、46 条。贷款审查、借款人资信、是否确能偿还、担保物评估、关系人身份、比率分子分母口径、抵质押物取得日与处分日均属外部核定事实。

模块 `CnLaw.Semantics.Economic.FinancialRegulation.CommercialBankLending`，命名空间 `CnLaw.Semantics.CommercialBankLending`。

| 条文及核验范围 | 模型字段 | 定理 |
| --- | --- | --- |
| 第 35 条，贷前审查三查与审贷分离 | `reviewFieldCount`、`separatedReview`、`approvalAllowed` | `review_three_fields`、`review_separation_required`、`approval_allowed_iff`、`same_person_cannot_approve`、`different_person_may_approve` |
| 第 36 条，担保原则与信用贷款例外：须经审查评估、资信良好并确认确能偿还；允许免保与实际免保分开 | `creditExemptionAllowed`、`guaranteeRequired`、`creditExemptionActual` | `credit_exemption_allowed_iff`、`guarantee_required_iff`、`guarantee_required_when_not_reviewed`、`guarantee_required_when_not_credit_good`、`guarantee_required_when_repayment_not_confirmed`、`guarantee_not_required_when_exemption_conditions_met`、`guarantee_requirement_total`、`credit_exemption_actual_iff`、`credit_exemption_requires_review_and_repayment`、`credit_good_alone_does_not_imply_exemption`、`exemption_allowed_not_actual_when_guarantee_taken`、`credit_exemption_actual_implies_allowed` |
| 第 37 条，书面合同必备事项八项 | `contractTermCount` | `contract_eight_terms`、`contract_terms_positive` |
| 第 38 条，贷款利率上下限 | `rateBounded`、`loanRateOk` | `loan_rate_bounded`、`loan_rate_ok_iff`、`loan_rate_witnesses` |
| 第 39 条，资本充足率、流动性比例与同一借款人贷款比例；分母为零时不认定为达标 | `capitalAdequate`、`liquidityOk`、`singleBorrowerOk`、`ratioItemCount` | `capital_adequate_iff`、`capital_denominator_zero_undetermined`、`capital_boundary_witnesses`、`capital_monotone_capital`、`capital_adverse_risk`、`liquidity_ok_iff`、`liquidity_denominator_zero_undetermined`、`liquidity_boundary_witnesses`、`liquidity_monotone_assets`、`single_borrower_ok_iff`、`single_borrower_denominator_zero_undetermined`、`single_borrower_boundary_witnesses`、`single_borrower_monotone_capital`、`single_borrower_adverse_loan`、`four_ratio_items` |
| 第 40 条，关系人禁止信用贷款、关联担保条件不得优于同类借款人 | `relatedCreditLoanAllowed`、`relatedCategoryCount`、`relatedSecuredNotBetter` | `related_credit_loan_forbidden`、`related_category_two`、`related_secured_ok_iff`、`related_secured_equal_terms_ok`、`related_secured_better_rejected` |
| 第 41、43、45、46 条，拒绝强令发放贷款、禁止投资范围、债券发行报批与同业拆借资金用途限制 | `coercionRefusal`、`prohibitedInvestmentCount`、`bondApprovalRequired`、`interbankFixedAssetLoan`、`interbankInvestment`、`interbankPermittedUseCount` | `coercion_refusal_right`、`prohibited_investment_four`、`bond_issuance_approval`、`interbank_fixed_asset_loan_forbidden`、`interbank_investment_forbidden`、`interbank_permitted_uses_three` |
| 第 42 条，抵质押物处分期限：以取得日为起点、以年为单位，早于取得日或超过取得后二年均不满足 | `disposalYears`、`disposalWithin` | `disposal_years_value`、`disposal_within_iff`、`disposal_boundary_witnesses`、`disposal_before_acquisition_rejected`、`disposal_within_monotone` |

**边界与解释空白**　第 36 条“经商业银行审查、评估，确认借款人资信良好，确能偿还贷款”拆成审查评估、资信良好、确能偿还三项独立外部事实；仅资信良好、或未经审查、或未确认确能偿还时，允许免保均为否。允许免保（满足三项条件）与实际免保（该笔贷款实际未提供担保）分开表达。第 39 条三项比例的分母分别为风险加权资产、流动性负债与银行资本余额，分母为零时返回无法认定（不达标），不作达标处理。第 42 条处分期限以取得日为起点、以年为单位，处分时点必须不早于取得时点；未区分不动产与股权的具体登记或处分方式。具体比例口径、关系人范围与“正当事由”等由主管机关细则与事实认定填补，不登记为立法缺陷。
