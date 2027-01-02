## 商业银行法：审慎比例、担保物处分与投资限制（非重叠增量）

[《中华人民共和国商业银行法》](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=7126)（2015 年 8 月 29 日第二次修正，2015 年 10 月 1 日施行）。模型位于 [`CommercialBankLending.lean`](../../../CnLaw/Semantics/Economic/FinancialRegulation/CommercialBankLending.lean)，覆盖第 38、39、42、43、46 条。贷款利率上下限、资本与风险加权资产口径、流动性资产与负债口径、抵质押物取得日与处分日、国家另有规定的范围及同业拆借用途均属外部核定事实。

模块 `CnLaw.Semantics.Economic.FinancialRegulation.CommercialBankLending`，命名空间 `CnLaw.Semantics.CommercialBankLending`。

| 条文及核验范围 | 模型字段 | 定理 |
| --- | --- | --- |
| 第 38 条，贷款利率上下限 | `rateBounded`、`loanRateOk` | `loan_rate_bounded`、`loan_rate_ok_iff`、`loan_rate_witnesses` |
| 第 39 条，资本充足率、流动性比例与同一借款人贷款比例；分母为零返回 `false` 判为不达标，不误判合规 | `capitalAdequate`、`liquidityOk`、`singleBorrowerOk`、`ratioItemCount` | `capital_adequate_iff`、`capital_denominator_zero_not_adequate`、`capital_boundary_witnesses`、`capital_monotone_capital`、`capital_adverse_risk`、`liquidity_ok_iff`、`liquidity_denominator_zero_not_adequate`、`liquidity_boundary_witnesses`、`liquidity_monotone_assets`、`single_borrower_ok_iff`、`single_borrower_denominator_zero_not_adequate`、`single_borrower_boundary_witnesses`、`single_borrower_monotone_capital`、`single_borrower_adverse_loan`、`four_ratio_items` |
| 第 42 条第 2 款，抵押权、质权取得的不动产或股权自取得之日起二年内处分；以公历日期 `Ymd` 精确计算周年届满日 | `disposalYears`、`disposalWithin` | `disposal_years_value`、`disposal_within_iff`、`disposal_boundary_witnesses`、`disposal_leap_day_boundary_witnesses`、`disposal_invalid_acquired_rejected` |
| 第 43 条，境内禁止信托投资、证券经营、非自用不动产投资及非银行金融机构和企业投资，共四类，但国家另有规定的除外 | `prohibitedInvestmentCount`、`domesticTerritoryOnly`、`trustInvestmentProhibited`、`securitiesBusinessProhibited`、`nonSelfUseRealEstateInvestmentProhibited`、`nonBankFinancialEnterpriseInvestmentProhibited`、`stateSpecialRuleAllowed`、`investmentPermitted` | `prohibited_investment_four`、`article43_prohibitions`、`state_special_rule_allowed`、`investment_permitted_iff`、`investment_prohibited_without_state_rule` |
| 第 46 条，禁止利用拆入资金发放固定资产贷款或用于投资，允许用途三项 | `interbankFixedAssetLoan`、`interbankInvestment`、`interbankPermittedUseCount` | `interbank_fixed_asset_loan_forbidden`、`interbank_investment_forbidden`、`interbank_permitted_uses_three` |

**边界与解释空白**　第 39 条三项比例的分母分别为风险加权资产、流动性负债与银行资本余额。分母为零时各判定函数返回布尔值 `false`，即法律上的“不达标／不能认定合规”，不是三态逻辑的“未定”值，更不推出达标；相应全称定理已更名为 `*_denominator_zero_not_adequate`，避免与 `none` 未定混淆。第 42 条第 2 款只核担保物处分期限：旧模型按整年年份比较会把 2020-01-01 取得、2022-12-31 处分（近三年）误判为真；现改用 `CnLaw.Kernel.TimePeriod` 的公历日期 `Ymd`，以 `Ymd.addYearsClamped? acquired 2` 得到精确周年届满日。边界见证：2020-01-01 取得时 2022-01-01 达标，2022-01-02、2021-12-31 与旧反例 2022-12-31 分别如 `disposal_boundary_witnesses` 所示（2021-12-31 在期内为真，2022-12-31 超期为假）；闰日 2020-02-29 取得时周年日按 2022-02-28 封顶。第 42 条第 1 款、第 3 款由主干 `LendingChecks` 核验，本模块显式 `import` 该模块，只增量登记第 2 款担保物处分期限；第 35、36、37、40、41 条亦由 `LendingChecks` 深度核验，本模块不再建模或登记；第 45 条由本专题 `CommercialBankOperations` 核验，本模块已移除重复的债券审批字段。具体比例口径、关系人范围及“国家另有规定”的具体范围由主管机关细则与事实认定填补，不登记为立法缺陷。
