## 商业银行法：民事责任、行政救济与附则（非重叠部分）

[《中华人民共和国商业银行法》](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=7126)（2015 年 8 月 29 日第二次修正，2015 年 10 月 1 日施行）。模型位于 [`CommercialBankAccountability.lean`](../../../CnLaw/Semantics/Economic/FinancialRegulation/CommercialBankAccountability.lean)，覆盖第 73 条第 1 款、第 88 至 90 条及第 92 至 95 条。是否构成犯罪、损失与违法所得数额、情节轻重均属司法或行政认定。

模块 `CnLaw.Semantics.Economic.FinancialRegulation.CommercialBankAccountability`，命名空间 `CnLaw.Semantics.CommercialBankAccountability`。

| 条文及核验范围 | 模型字段 | 定理 |
| --- | --- | --- |
| 第 73 条第 1 款，四项财产损害情形、迟延履行利息及其他民事责任 | `civilLiabilityGroundCount`、`delayInterestApplies`、`otherCivilLiabilityPreserved`、`delayInterest` | `civil_liability_ground_count`、`delay_interest_zero_days`、`delay_interest_monotone_days`、`delay_interest_positive`、`article73_civil_liability_axes` |
| 第 88 条，单位或者个人强令商业银行发放贷款或者提供担保的，应当对直接负责的主管人员和其他直接责任人员或者个人给予纪律处分；造成损失的，应当承担全部或者部分赔偿责任。商业银行的工作人员对单位或者个人强令其发放贷款或者提供担保未予拒绝的，应当给予纪律处分；造成损失的，应当承担相应的赔偿责任。 | `coercionDiscipline`、`coercionCompensationOnLoss`、`failureToRefuseDiscipline`、`failureToRefuseCompensation` | `coercion_liability`、`failure_to_refuse_liability` |
| 第 89 条，商业银行违反本法规定的，国务院银行业监督管理机构可以区别不同情形，取消其直接负责的董事、高级管理人员一定期限直至终身的任职资格，禁止直接负责的董事、高级管理人员和其他直接责任人员一定期限直至终身从事银行业工作。商业银行的行为尚不构成犯罪的，对直接负责的董事、高级管理人员和其他直接责任人员，给予警告，处五万元以上五十万元以下罚款。 | `qualificationCancellationAllowed`、`bankingBanAllowed`、`lifetimeBanAllowed`、`warningAllowed`、`fineMinimum`、`fineMaximum`、`fineInRange` | `qualification_sanctions_allowed`、`fine_range_iff`、`fine_range_boundary`、`fine_range_nonempty`、`article89_warning_and_fine` |
| 第 90 条，商业银行及其工作人员对国务院银行业监督管理机构、中国人民银行的处罚决定不服的，可以依照《中华人民共和国行政诉讼法》的规定向人民法院提起诉讼。 | `judicialReviewAvailable`、`bankMaySue`、`staffMaySue` | `judicial_review_available`、`judicial_review_plaintiffs` |
| 第 92 条，外资商业银行、中外合资商业银行、外国商业银行分行适用本法规定，法律、行政法规另有规定的，依照其规定。 | `foreignBankTypeCount`、`thisLawAppliesToForeignBanks`、`specialRulePrevails` | `foreign_bank_type_count`、`foreign_bank_application` |
| 第 93 条，城市信用合作社、农村信用合作社办理存款、贷款和结算等业务，适用本法有关规定。 | `creditCoopTypeCount`、`creditCoopListedBusinessCount`、`thisLawAppliesToCreditCoops` | `credit_coop_type_count`、`credit_coop_listed_business_count`、`credit_coop_application` |
| 第 94 条，邮政企业办理商业银行的有关业务，适用本法有关规定。 | `postalEnterpriseCovered`、`thisLawAppliesToPostalBusiness` | `postal_enterprise_covered`、`postal_business_application` |
| 第 95 条，施行日期 2015 年 10 月 1 日 | `effectiveYear`、`effectiveMonth`、`effectiveDay`、`effectiveDateCode` | `effective_date_values`、`effective_date_code` |

**适用范围与版本**　第 88、89 条的布尔常量只记录法定责任和措施，个案中的责任人员、是否造成损失及是否构成犯罪由外部核定。第 94 条的两个布尔常量只记录适用主体和适用规则。邮政企业办理的具体业务是否属于商业银行的有关业务，由外部核定。第 95 条按本批采用的 2015 年修正本记为 2015 年 10 月 1 日施行；另有转载载明 1995 年 7 月 1 日，版本差异留待法学复核。

**边界与解释空白**　第 89 条罚款下限与上限均以“分”为单位：五万元为 5,000,000 分、五十万元为 50,000,000 分，`fine_range_boundary` 证明 5,000,000 分与 50,000,000 分（含本数）在区间内，少 1 分或多 1 分在区间外。与既有模块分工：第 73 条第 2 款、第 79 条由 `CommercialBankFines` 核验，本模块只核第 73 条第 1 款；第 84 至 87 条（工作人员受贿、贪污挪用、玩忽职守、泄露秘密的责任）及第 82、83 条由主干 `Liability` 深度核验，本模块已移除、不再建模或登记；第 74 至 78、80、81 条由本专题 `CommercialBankSupervision` 核验，本模块不重复。第 88 条“直接负责的主管人员和其他直接责任人员”的个案认定、第 84 至 88 条刑事司法衔接、第 89 条“区别不同情形”“一定期限直至终身”的裁量基准待实施细则与个案认定填补；第 89 条第二款罚款幅度按含本数读取。终身禁业与情节裁量属监管裁量设计，不计为立法缺陷；本批次未发现新的自相矛盾条文，立法技术瑕疵计数为 0。
