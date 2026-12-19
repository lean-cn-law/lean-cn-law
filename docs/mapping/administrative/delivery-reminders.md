## 外卖页面已提示适量点餐，缺少分量信息能否直接警告？

[模型](../../../CnLaw/Semantics/Administrative/FoodService/DeliveryReminders.lean)复核[行政法初筛第 80 项](../../../reports/national_300_semantic_audit/04_administrative.md)（`3f516dff69e7`）。[《反食品浪费法》](https://wb.flk.npc.gov.cn/flfg/PDF/7855f9007baf46bdafa3cdfae32039a4.pdf)自 2021 年 4 月 29 日施行。`sources_live` 核对全国层 S074 的款级状态。每次核对同一主体的一笔服务，平台身份与餐饮服务经营者身份可并存。

| 依据 | 改变的事实与结论 | 代表定理 |
|---|---|---|
| 第 10 条 | 平台未显著提示适量点餐，与通过平台提供服务的商户未在平台页面提供分量、规格或建议消费人数等信息，分别核验。仅有平台身份时，前者不触发第 28 条第 1 款对餐饮服务经营者的警告。 | `platform_iff`、`information_iff`、`platform_alone` |
| 第 7 条第 1 款第 2 项、第 28 条第 1 款 | 对未主动提醒的经营者，法定处理为责令改正、给予警告。其余提示已满足要求，唯独缺少第 10 条餐品信息时，两种口径结论相反。 | `reminder_iff`、`broader_iff`、`no_reverse`、`contrary_iff`、`unresolved_iff` |
| 第 7 条第 2 款、第 28 条第 2 款 | 禁止诱导或误导超量点餐。由此造成明显浪费才到本款改正、警告分支，再有拒不改正才核罚款。复用 [FoodWaste](../../../CnLaw/Semantics/Administrative/FixedFines/Administrative.lean)，按分验算 1,000 至 10,000 元，含两端。 | `prohibited_iff`、`warning_for_waste_iff`、`admissible_iff`、`fine_exists_iff` |

**分歧与证据。** 分列口径单独核对主动提醒，涵摄口径还把通过平台提供服务时的餐品信息缺失计入提醒不足。`commonWarning` 在两者不一致或证据不足时返回 `none`，不自动处罚。比如商户已经有效提醒但平台页面没有任何相应餐品信息，分列口径不触发第 1 款，涵摄口径触发。若主动提醒本身也缺失，两者均触发。

[浙江市场监管部门 2023 年通报第五案](https://www.samr.gov.cn/zfjcj/dxal/zzcylfxzzfdxal/art/2023/art_0e9ca910467c4df4bc673f453e75796d.html)将嘉善某商户的页面信息缺失认定为未主动提醒并给予警告，为涵摄口径提供实务参照。通报未明确其余提醒是否已充分，不能据此断定上例应如何裁处。

[《餐饮业促进和经营管理办法》](https://www.mofcom.gov.cn/zfxxgk/fdzdgknr/ztfl/fwmy/art/2025/art_7991d2d217f64c6db073f87c29b58d56.html)自 2025 年 6 月 15 日施行。第 14 条第 3 款并列浏览页标注与主动提示，另覆盖自有外卖信息系统（`browsing_iff`、`extra_channel_iff`）。第 21 条转引第 28 条，未单列仅缺标注的处罚。该办法不回溯适用于嘉善案。两种口径只比较第 10 条后句与第 28 条第 1 款的衔接，保留原线索待复核。

[解释内核](../../../CnLaw/Kernel/Interpretation.lean)将两条分支均标记为 `unverified`。分列口径 `separateCandidate` 以办法并列要求为体系依据，办法也未明文排除警告。涵摄口径 `inclusiveCandidate` 是参照上述个案提出的解释假设。两者都针对第 28 条第 1 款。`candidates_disagree` 在其他提醒事实已查明的同一外卖商户上证明 `DisagreeOn`，证据不明的场景仍由 `unresolved_iff` 覆盖。`pending_not_conclusive` 证明即便计算结果一致，仅凭这两个待核分支也不能形成内核的现行结论。沿用[复核台账行政法第 80 项](../../../reports/national_300_semantic_audit/review-ledger.md)，不将分歧认定为已证实的法律缺陷。

信息是否充分、主体身份、诱导误导与超量及浪费的因果关系、拒不改正均由外部核实。未查明的提醒记为 `none`，其余布尔值仅录入已核事实。第 28 条第 3 款的生产经营严重浪费、一般行政处罚事由和地方规则另核。
