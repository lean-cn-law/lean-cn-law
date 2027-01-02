## 《证券法》证券发行：注册、条件、承销与发行失败（`CnLaw/Semantics/CivilCommercial/Securities/SecuritiesIssuance.lean`）

模块 `CnLaw.Semantics.CivilCommercial.Securities.SecuritiesIssuance`，命名空间 `CnLaw.Semantics.SecuritiesIssuance`。

依据 `corpus/securities_law.md` 第 9 至 34 条（2019-12-28 第二次修订，2020-03-01 施行）。公开发行人数标准、注册与期限、保荐、首次公开发行与公司债券条件、募集资金用途、撤销注册、承销方式和 70% 发行失败由外部布尔、整数或事实输入，本模块只判条件组合与边界。

条文定位（纠正原 PR 正文的条号误述）：人数阈值规则对应**第 9 条第 2 款第（二）项**（向特定对象发行证券累计超过二百人，但依法实施员工持股计划的员工人数不计算在内），不是第 200 条或第 201 条；第 9 条第 2 款第（一）项是向不特定对象发行，第（三）项是法律、行政法规规定的其他发行行为。排除其他公开发行事由时，净 200 人未超过门槛、净 201 人构成公开发行；员工持股计划的员工人数从特定对象人数中扣除。

第 23 条第 3 款“发行人不得在公告公开发行募集文件前发行证券”绑定为 `missingAnnouncementBarsIssuance`：布尔值为 `true` 表示已注册而尚未公告、尚缺公告、不得发行，是禁止条件而非许可；公告完成后该禁止不再适用，但公告本身不构成发行的充分条件。第 22 条注册决定期限以整数月份为粒度，同时校验受理月不晚于决定月；月内具体到期日不在模型判断范围内。

| 条款与边界 | 可执行定义 | 定理与边界算例 |
|---|---|---|
| 第 9 条第 2 款第（一）至（三）项：三种公开发行情形；第（二）项净人数超过二百人，员工持股计划不计入 | `netSpecificInvestors`, `isPublicOffering` | `isPublicOffering_iff`, `public_offering_200_exact`, `public_offering_201`, `employee_plan_excluded`, `isPublicOffering_mono` |
| 第 9 条第 1 款：未经依法注册不得公开发行；第 3 款：非公开发行不得公开劝诱 | `publicIssueRegistered`, `nonPublicSolicitationLawful` | `publicIssueRegistered_iff`, `public_offering_requires_registration`, `nonPublicSolicitationLawful_iff` |
| 第 10 条：依法承销的股票、可转债或依法实行保荐制度的其他证券应聘请保荐人 | `requiresSponsor` | `requiresSponsor_iff`, `stock_public_underwritten_needs_sponsor`, `bond_public_not_underwritten_no_sponsor` |
| 第 11、16 条：报送文件清单及保荐时的保荐书 | `allSubmitted`, `art11Complete`, `art16Complete` | `allSubmitted_iff`, `allSubmitted_append`, `allSubmitted_false_cons`, `art11Complete_iff`, `art16Complete_iff` |
| 第 12 条第 1 款：首次公开发行新股五项条件；第 3 款：存托凭证附加条件 | `IpoConditions`, `ipoEligible`, `cdrEligible` | `ipoEligible_iff`, `ipoEligible_imp`, `ipo_not_eligible_of_missing`, `cdrEligible_iff` |
| 第 14 条：擅自改变募集资金用途未纠正或者未经股东大会认可的不得发行新股；在擅自改变用途的适用域内，纠正与股东大会认可须同时具备 | `mayIssueNewShares` | `mayIssueNewShares_iff`, `unauthorized_change_allowed_iff`, `unauthorized_uncorrected_bars`, `unauthorized_unapproved_bars` |
| 第 15 条：公司债券三项条件；最近三年平均可分配利润覆盖一年利息；募集资金用途规则 | `profitCoversInterest`, `BondConditions`, `bondEligible`, `bondFundUseLawful` | `profitCoversInterest_iff`, `bond_profit_boundary`, `bondEligible_iff`, `bondFundUseLawful_iff` |
| 第 17 条：违约或延迟支付本息继续状态、违规改变募集资金用途的再发行禁止 | `reofferingBarred` | `reofferingBarred_iff`, `reofferingAllowed_iff` |
| 第 19、20 条：申请文件真实、准确、完整披露 | `issueDisclosureGood` | `issueDisclosureGood_iff` |
| 第 23 条第 3 款：已注册而尚未公告即不得发行；公告后该禁止消除但公告并非发行充分条件 | `missingAnnouncementBarsIssuance` | `missingAnnouncementBarsIssuance_iff`, `missingAnnouncementBarsIssuance_registered`, `preAnnouncement_issuance_prohibited`, `postAnnouncement_bar_cleared`, `registered_issuance_requires_announcement` |
| 第 22 条：自受理之日起三个月内作出注册决定，补正时间不计入；受理月不晚于决定月 | `registrationDecisionTimely` | `registrationDecisionTimely_iff`, `registrationDecision_deadline_boundary`, `decision_before_acceptance_not_timely`, `timely_implies_accepted_before_decision`, `decision_month_edges`, `supplement_time_excluded` |
| 第 24 条：撤销注册后按发行价加算利息返还；未证明无过错者承担连带责任；已发行上市时责令回购 | `refundRequired`, `refundAmount`, `jointLiability`, `repurchaseOrderPermitted` | `refundAmount_iff`, `refund_exceeds_price`, `jointLiability_iff`, `repurchaseOrderPermitted_iff` |
| 第 26 条：代销未售出证券退还发行人，包销自行购入；法定承销须签协议 | `UnderwritingKind`, `unsoldShares`, `underwritingAgreementRequired` | `bestEfforts_refund_all`, `firmCommitment_no_refund`, `underwritingAgreementRequired_iff` |
| 第 31 条：代销、包销期限最长不超过九十日；承销期内不得为自身预留或预购 | `underwritingWithinLimit`, `noSelfAllocation` | `underwritingWithinLimit_iff`, `underwriting_90_ok`, `underwriting_91_over`, `noSelfAllocation_iff` |
| 第 33 条：股票代销期限届满出售数量不足拟发行数量 70% 为发行失败（包销不适用） | `issuanceFailed` | `issuanceFailed_iff`, `issuance_failure_70_boundary`, `firm_commitment_never_fails`, `failed_issuance_threshold` |
| 第 34 条：代销、包销期限届满后按规定期限报送发行情况备案 | `filingDue` | `filingDue_iff` |
