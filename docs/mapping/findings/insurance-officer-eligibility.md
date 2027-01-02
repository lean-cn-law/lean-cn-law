## 保险公司拟任董事被列为失信被执行人，为什么还要查列名原因？

模块和命名空间为 `CnLaw.Findings.NationalAudit.InsuranceOfficerEligibility`。[原证明](../../../CnLaw/Findings/NationalAudit/CivilCommercial.lean#L761-L777)比对了条号。[第 70 项复核](https://github.com/lean-cn-law/lean-cn-law/issues/443#issuecomment-7704787989)和[补充意见](https://github.com/lean-cn-law/lean-cn-law/issues/443#issuecomment-8082927435)提出两个事实问题。下面用[同一个程序](../../../CnLaw/Findings/NationalAudit/InsuranceOfficerEligibility.lean)分别核对导致列名的债务和取消资格的起算日。

### 先重放原例

公司首次申报拟任董事资格。假定拟任人因贪污罪被判处刑罚，未宣告缓刑，2025 年 8 月 15 日执行期满，2026 年 8 月 15 日核查。按[旧公司法第 146 条](https://www.ssf.gov.cn/portal/rootfile/P020181214394612826839.pdf#page=30)第 1 款第 2 项或[修订后第 178 条](https://www.samr.gov.cn/xyjgs/flfg/art/2024/art_d4e84936a8a744f8928ac7aec7594345.html)同项核对，都在五年内。单凭条号变化无法证明这个人会被漏审。

[保险法第 82 条](../../../corpus/national/cn_03_010/articles/第082条.md)仍写第 146 条。修订后的公司法第 146 条谈类别股表决。[第 94 条](../../../corpus/national/cn_03_010/articles/第094条.md)补充适用公司法时，还要先判断保险法对所查事项是否另有规定。下表保留两版公司法的计算结果，转引范围留待复核。

### 只改变列名证据

另设一名拟任人，个人所负数额较大的债务已到期未清偿。其他禁任事由均已排除。表中“是”仅表示符合该项文字条件。

| 法院列名证据 | 公司法 2018 年第 146 条第 1 款第 5 项 | 公司法 2023 年修订第 178 条第 1 款第 5 项 | 2021 年规定第 25 条第 10 项 |
| --- | --- | --- | --- |
| 已确认未列名 | 是 | 否 | 是 |
| 仅因其他事由列名 | 是 | 否 | 是 |
| 因这笔债务列名 | 是 | 是 | 是 |
| 已列名，原因不明 | 是 | 待核 | 是 |
| 是否列名尚未核实 | 是 | 待核 | 是 |

[公司法模型](../../../CnLaw/Semantics/CivilCommercial/Company/DirectorsOfficersDuties.lean#L83-L126)的 `listedAsDishonestJudgmentDebtor` 接收核对完整个第 5 项的结果。传入姓名查询结果会把第二行和第四行都算成“是”。金额是否较大、到期和清偿情况要另有证据。若这些事实尚未核实，即使能对上列名原因，也还不能确认该项成立。

### 同一处分查两次日期

第三名拟任人曾任金融机构董事。因违法行为被金融监管部门于 2022 年 8 月 15 日取消任职资格，决定载明年限于 2024 年 8 月 15 日期满。已排除公司法禁任和吊销专业执业资格的情形。固定下列版本，模拟四个核查日。

| 核查日 | 保险法第 82 条第 1 项，从取消日算 | 2021 年规定第 25 条第 4 项，从年限期满日算 |
| --- | --- | --- |
| 2027 年 8 月 15 日 | 是 | 是 |
| 2027 年 8 月 16 日 | 否 | 是 |
| 2029 年 8 月 15 日 | 否 | 是 |
| 2029 年 8 月 16 日 | 否 | 否 |

沿用[保险法公历算法](../../../CnLaw/Semantics/CivilCommercial/Insurance/Common.lean#L503-L536)，含第五周年日。2 月 29 日在平年取 2 月末。第二行严格落在两个周年日之间，排除周年日也不影响该行。缺期满日、日期非法或先后矛盾时，期满起算项待核。核查日在期满前的情形另查。

### 法源和判断范围

- [公司法 2018 年修正本](https://www.ssf.gov.cn/portal/rootfile/P020181214394612826839.pdf#page=30)仅作历史对照。[2023 年 12 月 29 日修订本](https://www.samr.gov.cn/xyjgs/flfg/art/2024/art_d4e84936a8a744f8928ac7aec7594345.html)自 2024 年 7 月 1 日施行。
- [保险法 2015 年 4 月 24 日修正本](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_4c715a53f3d4402c89f62ae77809f638.html)第 81、82、94 条。未查出禁任事由时，仍需单独查明任职前是否取得资格核准。
- [银保监会令 2021 年第 6 号](https://www.nfra.gov.cn/cn/view/pages/rulesDetail.html?docId=991222&itemId=4214)第 25 条第 4、10 项。[北京转载本第 56 条](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202204/t20220413_2675744.html)与总局所列施行日均为 2021 年 7 月 3 日，[上海转载本](https://jrj.sh.gov.cn/YWTBZCCX166/20210622/817ac67c12794254ba084f098329da02.html)写 7 月 1 日。这里按总局所载文本。[2026 年 11 月 6 日征求意见稿](https://www.nfra.gov.cn/cn/view/pages/ItemDetail.html?docId=1278255&itemId=915)未用于计算。
- 公司法修订后，第 25 条第 10 项能否独立支持不予核准，还需结合上位法衔接解释和核准决定复核。表格不预测未来适用的文本或个案结果。

### 证明索引

| 核对事项 | 定理 |
| --- | --- |
| 关联债务、分歧和证据缺口 | `new_debt_iff`, `definite_debt_split_iff`, `unresolved_debt_iff`, `name_only_overstates_iff` |
| 公司法输入、其他事由和转引结果 | `company_screen`, `no_cancellation`, `company_masks_dates`, `reference_reading_split_iff` |
| 核准文件、补充适用与原例 | `approval_still_required`, `fallback_needs_scope`, `original_case_still_caught` |
| 取消日和期满日、证据要求、分歧区间 | `cancellation_window`, `missing_expiry`, `expiry_requires_evidence`, `same_anchor`, `separated_iff` |
| 周年日、区间内部和闰日 | `anniversary_checks`, `strictly_between`, `leap_expiry` |
