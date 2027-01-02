## 临时仲裁没有机构印章，第三名仲裁员也没签名，裁决书还缺什么？

模块和命名空间为 `CnLaw.Findings.NationalAudit.TribunalAwardForm`。[第 3 项复核意见](https://github.com/lean-cn-law/lean-cn-law/issues/449#issuecomment-8034442221)提出，转引一般规定时应考虑制度性质。[本次核对](../../../CnLaw/Findings/NationalAudit/TribunalAwardForm.lean)保留初筛的读法，另算按性质转引的结果。

### 只改变缺签的原因

两家在自由贸易试验区内设立登记的企业发生涉外非海事纠纷，书面约定以中国为仲裁地。假定三名仲裁员符合任职条件，仲裁庭按约定规则审理并依法形成裁决。没有承办的仲裁机构。文书记载齐备，前两人签名，第三人没签。

| 第三人对裁决的意见 | 第 67 条的印章要求一并适用 | 只对机构仲裁要求盖章 | 原因 |
| --- | --- | --- | --- |
| 已确认持不同意见 | 不通过 | 通过 | 第 67 条允许持不同意见者不签名。此时分歧只在盖章。 |
| 已确认没有不同意见 | 不通过 | 不通过 | 仍缺应有的签名。 |
| 证据不足 | 不通过 | 待核 | 还需核实能否适用签名例外。 |

若改由机构承办，两种读法都要查该机构是否实际盖章。仅凭机构名称无法确认盖章。在文书其他条件满足时，盖章证据不明，结果仍待核。

### 怎样复算

依据[《仲裁法》2025 年修订文本](https://legalinfo.moj.gov.cn/pub/sfbzhfx/zt/2025nzt0120/xcgvxxddzcf/202509/t20250915_525094.html)，2025 年 9 月 12 日修订，2026 年 3 月 1 日施行。[逐条语料](../../../corpus/national/cn_09_004/source.json)按修订日登记。

1. 先用[第 82 条选择条件](../../../CnLaw/Semantics/Procedural/Arbitration/ForeignReview.lean#L162-L201)核对特别组庭路径。涉外海事纠纷另有入口。选择条件未确认时，表中的文书结果只就假设情形成立。
2. 按第 66、67 条，先核实裁决已依法形成和全体成员名单，再逐人核实签名及异议。仲裁请求、裁决结果、费用负担和日期四项须齐备。双方协议不愿写明争议事实和理由时可省去这两项。其余情况逐项查明。
3. 按第 78、89 条区分转引范围和机构身份。[原初筛](../../../CnLaw/Findings/NationalAudit/CriminalProcedural.lean#L290-L316)只检查办案方式能否提供机构印章，备选函数恒为真。这里把它与文书是否满足共同要求分开。借用其他机构的印章不能证明承办机构盖章。
4. [备案计算](../../../CnLaw/Semantics/Procedural/Arbitration/ForeignReview.lean#L239-L321)另报结果。假定 2026 年 3 月 5 日组庭，6、9、10、11 日工作，7、8 日休息。向仲裁协会报齐当事人名称、仲裁地、组庭情况、仲裁规则，10 日是第三个工作日，11 日逾期。只变备案日期，表中结论不变。

是否按制度性质转引仍待法学复核。裁决效力、撤销、不予执行以及备案瑕疵的法律后果均需另查。海南地方规则及当事人另定的附加形式要求未计入本表。

### 复核索引

| 核对内容 | 证明 |
| --- | --- |
| 逐人核对签名和异议，事实未明的影响 | `signature_iff`, `signature_missing_iff`, `dissent_unknown` |
| 任意非空名单的共同要求，记载例外 | `common_iff`, `common_rejected_iff`, `text_exception` |
| 机构仲裁两种读法相符，能盖章与已经盖章的区别 | `institution_checks_stamp`, `institution_equivalent`, `availability_insufficient` |
| 特别组庭时明确相反、同为否定和一方待核的边界，缺签情形 | `special_results`, `opposite_iff`, `same_result_iff`, `no_substitute`, `unsigned_third` |
| 满足第 82 条且产生分歧的条件与实例，备案与文书分列 | `eligible_split_iff`, `eligible_disagreement`, `scope_checks`, `notice_independent`, `notice_boundary` |

[证明关联](../../../data/defect_findings/arbitration_award_form.json)沿用候选编号 `c1e21a2cc0e3`。
