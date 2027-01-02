## 《证券法》信息披露：质量、定期报告、重大事件与责任（`CnLaw/Semantics/CivilCommercial/Securities/SecuritiesDisclosure.lean`）

模块 `CnLaw.Semantics.CivilCommercial.Securities.SecuritiesDisclosure`，命名空间 `CnLaw.Semantics.SecuritiesDisclosure`。

依据 `corpus/securities_law.md` 第 78 至 87 条（2019-12-28 第二次修订，2020-03-01 施行）。本模块用布尔值或整数事实核验信息披露质量、定期报告期限、重大事件阈值、书面确认、披露渠道及责任结构。

第 82 条第 4 款的触发事实是“无法保证真实性、准确性、完整性或者有异议”的合成析取。调用 `objectionDisclosed` 或 `directDisclosureApplicationAllowed` 前，先以 `unableToGuaranteeOrObjection unableToGuarantee hasObjection` 组合事实；因此仅无法保证和仅有异议均触发本款，两者均无时均不触发。`art82p4_trigger_groups` 逐项核验这三组事实在发行人拒绝披露与正常披露两种情形下的两个结果。

| 条款 | 可执行定义 | 定理与边界算例 |
|---|---|---|
| 第 78 条第 2 款：披露信息真实、准确、完整、简明清晰、通俗易懂 | `DisclosureQuality`, `disclosureQualityOk` | `disclosureQualityOk_iff`, `disclosureQuality_false_record` |
| 第 78 条第 3 款：境内外同时发行交易时同步披露 | `simultaneousDomesticDisclosure` | `simultaneousDomesticDisclosure_iff` |
| 第 79 条：年度报告四个月、中期报告两个月及年度财务报告审计 | `annualReportTimely`, `interimReportTimely`, `annualReportAudited` | `annualReportTimely_iff`, `annual_report_4_month_boundary`, `interimReportTimely_iff`, `interim_report_2_month_boundary`, `annualReportAudited_iff` |
| 第 80 条：重大事件报告及资产、董事监事变动门槛 | `temporaryReportRequired`, `majorAssetTransaction`, `majorAssetEncumbrance`, `directorChangeDisclosureThreshold`, `controllerNotifyDuty` | `temporaryReportRequired_iff`, `majorAssetTransaction_iff`, `majorAsset_30_percent_boundary`, `majorAssetEncumbrance_iff`, `directorChangeDisclosureThreshold_iff`, `directorChange_zero_supervisors_no_change_false`, `directorChangeDisclosureThreshold_boundaries`, `directorChange_supervisor_branch_zero_false`, `controllerNotifyDuty_iff` |
| 第 80、81 条：法定重大事件列举 | `art80EventNames`, `art81EventNames` | `art80EventCount`, `art81EventCount` |
| 第 81 条：公司债券重大事件及 20%/10% 净资产门槛 | `borrowingOrGuaranteeThreshold`, `waiverThreshold`, `majorLossThreshold`, `bondMajorEventReportRequired` | `borrowingOrGuaranteeThreshold_iff`, `borrowing_20_percent_boundary`, `waiverThreshold_iff`, `majorLossThreshold_iff`, `majorLoss_10_percent_boundary`, `bondMajorEventReportRequired_iff` |
| 第 82 条第 1、2 款：书面确认及监事会、监事签署 | `confirmationSigned`, `boardAndSupervisorConfirm` | `confirmationSigned_iff`, `boardAndSupervisorConfirm_iff` |
| 第 82 条第 4 款：“无法保证”或者“有异议”任一成立即进入意见程序；发行人拒绝披露时可直接申请 | `unableToGuaranteeOrObjection`, `objectionDisclosed`, `directDisclosureApplicationAllowed` | `unableToGuaranteeOrObjection_iff`, `objectionDisclosed_iff`, `directDisclosureApplicationAllowed_iff`, `art82p4_trigger_groups` |
| 第 83 条：同时向所有投资者披露并禁止提前泄露 | `equalAccessDisclosure`, `advanceRecipientConfidential` | `equalAccessDisclosure_iff`, `advanceRecipientConfidential_iff` |
| 第 84 条：自愿披露限制、公开承诺披露及承诺违约责任 | `voluntaryDisclosurePermitted`, `publicCommitmentDisclosed`, `commitmentBreachLiability` | `voluntaryDisclosurePermitted_iff`, `publicCommitmentDisclosed_iff`, `commitmentBreachLiability_iff` |
| 第 85 条：披露违法、损失、无过错抗辩及责任主体列举 | `disclosureViolation`, `jointDisclosureLiability`, `DisclosureLiableParty`, `disclosureLiabilityAttaches`, `disclosureLiableParties` | `disclosureViolation_iff`, `jointDisclosureLiability_iff`, `no_fault_defence`, `disclosureLiabilityAttaches_total`, `disclosureLiablePartyCount`, `disclosureLiablePartyComplete` |
| 第 86 条：网站、合格媒体及两处置备 | `disclosureChannelLawful` | `disclosureChannelLawful_iff`, `missing_channel_fails` |
| 第 87 条：证券交易场所信息披露监督 | `exchangeDisclosureSupervision` | `exchangeDisclosureSupervision_iff` |

模型只判断表列条件组合，不替代对任职、文件类别、事实证据、适用范围、理由充分性、过错、因果关系或赔偿数额的外部核定。
