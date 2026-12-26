## 商业银行法：民事责任、纪律处分、行政救济与附则

[《中华人民共和国商业银行法》](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=7126)（2015 年 8 月 29 日第二次修正，2015 年 10 月 1 日施行）。模型位于 [`CommercialBankAccountability.lean`](../../../CnLaw/Semantics/Economic/FinancialRegulation/CommercialBankAccountability.lean)，覆盖第 73 条第 1 款、第 84 至 90 条及第 92 至 95 条。是否构成犯罪、损失与违法所得数额、情节轻重均属司法或行政认定。第 73 条第 2 款与第 79 条由 [`CommercialBankFines.lean`](../../../CnLaw/Semantics/Economic/FinancialRegulation/CommercialBankFines.lean) 覆盖，本模块不重复。

模块 `CnLaw.Semantics.Economic.FinancialRegulation.CommercialBankAccountability`，命名空间 `CnLaw.Semantics.CommercialBankAccountability`。

| 条文及核验范围 | 模型字段 | 定理 |
| --- | --- | --- |
| 第 73 条第 1 款，四项财产损害情形、迟延履行利息及其他民事责任 | `civilLiabilityGroundCount`、`delayInterest` | `civil_liability_ground_count`、`delay_interest_zero_days`、`delay_interest_monotone_days`、`delay_interest_positive`、`article73_civil_liability_axes` |
| 第 84、85 条，受贿回扣、贪污挪用侵占的刑事责任、纪律处分与赔偿责任 | `briberyCriminalLiability`、`briberyDisciplineIfNotCrime`、`embezzlementCriminalLiability` | `bribery_liability_routes`、`bribery_loss_compensation`、`embezzlement_liability_routes`、`protected_fund_owners_count` |
| 第 86、87 条，玩忽职守与徇私放贷、泄露国家秘密或商业秘密的责任 | `derelictionDiscipline`、`leakDiscipline`、`leakedSecretTypes` | `dereliction_liability_routes`、`favoritism_loss_compensation`、`leak_liability_routes`、`leaked_secret_type_count` |
| 第 88 条，单位或个人强令发放贷款、提供担保与工作人员未予拒绝的责任 | `coercionDiscipline`、`failureToRefuseDiscipline` | `coercion_liability`、`failure_to_refuse_liability` |
| 第 89 条，取消任职资格直至终身、禁止从事银行业工作直至终身、警告与五万元至五十万元罚款 | `qualificationCancellationAllowed`、`fineMinimum`、`fineMaximum`、`fineInRange` | `qualification_sanctions_allowed`、`fine_range_iff`、`fine_range_boundary`、`fine_range_nonempty`、`article89_warning_and_fine` |
| 第 90 条，银行及工作人员对处罚决定的行政诉讼救济 | `judicialReviewAvailable`、`bankMaySue`、`staffMaySue` | `judicial_review_available`、`judicial_review_plaintiffs` |
| 第 92、93、94 条，外资银行、信用合作社、邮政企业的适用 | `foreignBankTypeCount`、`creditCoopTypeCount`、`thisLawAppliesToPostalBusiness` | `foreign_bank_type_count`、`foreign_bank_application`、`credit_coop_type_count`、`credit_coop_listed_business_count`、`credit_coop_application`、`postal_enterprise_covered`、`postal_business_application` |
| 第 95 条，施行日期 2015 年 10 月 1 日 | `effectiveYear`、`effectiveMonth`、`effectiveDay`、`effectiveDateCode` | `effective_date_values`、`effective_date_code` |

解释空白：第 84 至 88 条“构成犯罪的，依法追究刑事责任；尚不构成犯罪的”以刑事司法机关与主管机关判断为衔接点；第 89 条“区别不同情形”“一定期限直至终身”的裁量基准待实施细则填补；第 89 条第二款罚款幅度按含本数读取。政策留白：终身禁业与情节裁量属监管裁量设计，不计为立法缺陷。本批次未发现新的自相矛盾条文（立法技术瑕疵为 0）。
