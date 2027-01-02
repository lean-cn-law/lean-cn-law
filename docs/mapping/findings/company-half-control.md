## 出资一半，哪些结论会随控股股东的认定而改变？

模块和命名空间为 `CnLaw.Findings.CompanyHalfControl`。[复核意见](https://github.com/lean-cn-law/lean-cn-law/issues/3884)和[民商法讨论](https://github.com/lean-cn-law/lean-cn-law/issues/443#issuecomment-7642728683)质疑旧例中一半表决权就能促成任何决议的说法。[本次核验](../../../CnLaw/Findings/CompanyHalfControl.lean)把出资、表决权、重大影响和实际支配四个事实分开。

### 先看一票之差

以适用[《公司法》](https://www.samr.gov.cn/xyjgs/flfg/art/2024/art_d4e84936a8a744f8928ac7aec7594345.html)（2023 年修订，2024 年 7 月 1 日施行）的有限责任公司为例。甲乙各出资 500 万元。普通决议以全体 100 票为基数，程序合规，按法定最低门槛计算。

- 按出资比例表决，只有甲同意时只有 50 票，少一票。甲能使提案通不过，也无法单独通过提案。
- 如果有效章程另给甲 60 票，甲独自赞成时能达到该门槛。能否对决议产生重大影响、能否实际支配公司行为，分别取证。公司章程有效性另核。

[第 265 条第 2 项的两个既有候选](../../../CnLaw/Semantics/CivilCommercial/Company/LegalLiabilityAndSupplementary.lean)都把超过一半作为前段的门槛。严格读法按低于一半处理后段。体系读法把恰好一半纳入后段，再核对表决权是否足以产生重大影响。二者均待复核。

### 同一个人，两类后果

固定甲出资恰半。设甲滥用股东权利，造成第 89 条第 3 款的严重损害，另一股东乙请求公司按合理价格收购其股权。另已查明甲指示董事实施损害公司利益的行为。表中每格先列严格读法，再列体系读法。

| 甲有重大影响 | 甲能实际支配 | 乙的回购请求 | 甲与董事的连带责任 |
| --- | --- | --- | --- |
| 是 | 是 | 否 → 是 | 是 → 是 |
| 是 | 否 | 否 → 是 | 否 → 是 |
| 是 | 待核 | 否 → 是 | 待核 → 是 |
| 待核 | 否 | 否 → 待核 | 否 → 待核 |
| 否 | 否 | 否 → 否 | 否 → 否 |

表中“否”只排除所列路径。若指示事实已被否定，第 192 条两种读法都不成立。第 89 条第 1 款的异议股东请求权依原有条件另算。第 265 条第 4 项还列举了其他关联关系，本表未对关联关系下结论。

### 法源和可复算的命题

| 既有模型 | 这次验证的边界 | 证明 |
| --- | --- | --- |
| [第 65 条和第 66 条第 2 款](../../../CnLaw/Semantics/CivilCommercial/Company/LlcGovernance.lean) | 普通决议的赞成票必须超过全体表决权的一半。恰半和章程赋予 60 票的例子分开 | `ordinary_iff`, `tied_votes`, `charter_vote_comparison` |
| [第 265 条第 2、3 项](../../../CnLaw/Semantics/CivilCommercial/Company/LegalLiabilityAndSupplementary.lean) | 有效出资恰半时严格读法为否，体系读法保留重大影响的证据状态。除此之外两者三态相同。待核候选不进入现行规则集 | `at_half_status`, `away_from_half`, `both_pending_review` |
| [第 89 条第 1、3 款](../../../CnLaw/Semantics/CivilCommercial/Company/LlcEquityTransfer.lean) | 第 3 款由未确认变为确认，须恰半且已证实重大影响、请求人是其他股东、滥用权利及由此造成的严重损害。只要相关要件均未被否定，恰半时就可能出现状态变化，包括变成待核。第 1 款结果保持不变 | `buyout_iff`, `buyout_gain_iff`, `buyout_difference_iff`, `dissent_unchanged` |
| [第 192 条](../../../CnLaw/Semantics/CivilCommercial/Company/DirectorsOfficersDuties.lean) | 在恰半且重大影响、指示和损害均已查明时，只有实际支配尚未确认，结果才会由未确认变为确认。若实际支配已确认，结果只看指示和损害 | `joint_iff`, `joint_gain_iff`, `joint_difference_iff`, `actual_controller` |
| 上表条件的正反例 | 两种身份均确认、重大影响待核、实际支配待核、无指示 | `buyout_only_changes`, `pending_influence`, `pending_actual_controller` |

[证明关联记录](../../../data/defect_findings/company_half_control.json)按全国语义审计编号 `b6eddccdca4c` 关联主条目 `44da87991ded`。重建台账后更新这一项的示例和证明链接，保留原有分类、历史报告及已登记的证明。
