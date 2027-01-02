## 第 11 天申请仲裁，能否赶上异议登记的交件期限？

模块和命名空间为 `CnLaw.Findings.NationalAudit.ObjectionRegistration`。[民商法复核意见](https://github.com/lean-cn-law/lean-cn-law/issues/443#issuecomment-8034271279)指出，配套规章已经列出申请仲裁的证明材料。[本次核验](../../../CnLaw/Findings/NationalAudit/ObjectionRegistration.lean)比较三项事实，分别是按期起诉、按期起诉或申请仲裁，以及按期向登记机构交件。

### 交件晚一天，会改变哪一栏？

异议登记日记为第 0 天。已确认当事人未起诉，仲裁机构在第 11 天收到符合受理条件的申请。只用受理通知书，通知作出当日即可收到并提交给登记机构。设两端均无顺延，交件在当日业务截止前完成。

| 取证情况 | 按期起诉 | 按期起诉或申请仲裁 | 按期交了合格材料 |
| --- | --- | --- | --- |
| 等四天，第 15 天交件 | 否 | 是 | 是 |
| 等五天，第 16 天交件，已穷尽材料 | 否 | 是 | 否 |
| 同上，但尚未查清是否另行交过材料 | 否 | 是 | 待核 |
| 同上，第 14 天另交一组合格材料 | 否 | 是 | 是 |
| 改为第 10 天收到仲裁申请，等五天，送达和交件另用一天 | 否 | 是 | 否 |

只凭通知书的算例中，记收到仲裁申请的日序为 `r`，作出通知后到交件的天数为 `l`。当且仅当 `r + l ≤ 10`，零至五天的每种等待时间都能在第 15 天前或当天交件。若 `10 < r + l ≤ 15`，等多久会改变结果。第 10 天是这组假设推出来的余量边界。法律没有把仲裁申请期缩短到十天。

### 各项依据检验什么

- [《民法典》](https://www.stats.gov.cn/gk/tjfg/xgfxfg/202503/t20250312_1958939.html)于 2021 年 1 月 1 日施行。第 220 条第 2 款列起诉，第 233 条列仲裁等物权纠纷解决方式。起算与末日另看第 201、203 条。表中第一栏依第 220 条文字，第二栏复现[初筛中的修订建议](../../../CnLaw/Findings/NationalAudit/CivilCommercial.lean)。这些事实测试均不直接宣告异议登记有效或失效。
- [《不动产登记暂行条例实施细则》](https://bdcdj.fuzhou.gov.cn/zwgk/fgwj/202406/t20240618_4844825.htm)（2024 年第二次修正）第 83 条第 2 款列举法院、仲裁委员会受理通知书等材料，并规定逾期不提交的后果。第三栏核对提交日和证明力，保留其他合格材料。[广州办理指引](https://ghzyj.gz.gov.cn/newyhyshj/bszd/bdcdj/bszn/content/post_9499015.html)举出申请书、受理通知书等当地材料，具体组合需向经办地核对。
- [《仲裁法》](https://legalinfo.moj.gov.cn/pub/sfbzhfx/zt/2025nzt0120/xcgvxxddzcf/202509/t20250915_525094.html)（2025 年修订，2026 年 3 月 1 日施行）第 5 条区分起诉行为与法院受理，还有仲裁协议无效和法律另有规定的例外。第 35 条给出收到仲裁申请书后的五日处理期间。受理通知何时实际到达、材料是否足够、登记机关何时收件都另查。仅比较新法施行后的机构仲裁。
- 比较时分别输入登记日和已核实的末日。登记当日只计登记后的行为。业务截止、顺延、程序间的日期换算需事先核实。个案中如何协调法律与规章、何种行为算提起诉讼，都保留给法学复核。[失效后的确权和善意取得](../../../CnLaw/Semantics/CivilCommercial/Property/ObjectionRemedies.lean)由已有专题另行处理。

### 复核索引

| 输入及结论 | 证明 |
| --- | --- |
| 无顺延且已过末日时，起诉栏与[原登记日数模型](../../../CnLaw/Semantics/CivilCommercial/Property/RegistryProtectionBonaFide.lean)一致。法院受理能力不能代填实际起诉记录 | `timely_iff`, `existing_court_test`, `acceptance_is_separate` |
| 旧初筛何时因加入仲裁而改变。按期启动程序却没有按期提交合格材料的充要条件 | `old_screen`, `proposed_iff`, `filing_without_materials_iff` |
| 任一组按期交件且能证明同一事项即可。否定结论要求已穷尽材料且逐组排除。未查全或证明力不明保留待核 | `evidence_iff`, `no_evidence_iff`, `pending_evidence_iff` |
| 末日早于登记日、已确认足够的材料早于已知启动日等矛盾退回核实。跨期起诉与本期交件各自计算 | `recheck_iff`, `prior_filing`, `incomplete_or_alternative` |
| 等待时间何时足以改变结果。向登记机关交件须加上送达及提交用时。按期起诉和按期交件互不推出 | `notice_margin_iff`, `wait_matters_iff`, `notice_test_iff`, `guaranteed_result_iff`, `day_eleven`, `either_direction` |

[同源证明记录](../../../data/defect_findings/objection_registration.json)保留线索 `7530a1da3564` 的待复核状态。
