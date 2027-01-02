## 一人股份公司为唯一股东担保，如何区分程序抗辩和其他债权人的请求？

模块 `CnLaw.Findings.SoleShareholderGuarantee`，命名空间 `CnLaw.Findings.SoleShareholderGuarantee`。

[民商法第 27 项](../../../reports/national_300_semantic_audit/03_civil_commercial.md#L352)提出内部表决问题。[针对线索 7656e5a94321 的复核意见](https://github.com/lean-cn-law/lean-cn-law/issues/3882)建议将[担保制度解释](https://www.court.gov.cn/fabu/xiangqing/282721.html)（法释〔2020〕28 号，2021 年 1 月 1 日施行）第 10 条类推到普通一人股份公司。下表限定为已确认适用[公司法](https://www.samr.gov.cn/xyjgs/flfg/art/2024/art_d4e84936a8a744f8928ac7aec7594345.html)（2023 年修订，2024 年 7 月 1 日施行）的普通担保。第 10 条明列一人有限责任公司。类推仍待复核。

| 可核对的事实 | 文义覆盖 | 假设两句均类推 |
| --- | --- | --- |
| 一人有限责任公司为唯一股东担保，以决议程序违法为由主张免责 | 第一句排除该抗辩 | 相同 |
| 仅把公司类型改为股份有限公司 | 第一句未明列 | 排除该抗辩，财产独立尚待举证也不影响这一问 |
| 上述股份公司因承担担保责任无法清偿其他债务，提供担保时的唯一股东不能证明财产独立，其他债权人请求该股东承担连带责任 | 第二句未明列 | 支持该项请求 |
| 只将上行改为已查明清偿不能另有原因 | 第二句未覆盖 | 第二句条件仍欠缺，另查公司法第 23 条第 3 款 |
| 多个股东均受被担保的实际控制人支配，全部签字 | 第 10 条未覆盖 | 仍待另查，不能仅凭全员回避认定股东唯一 |

“未覆盖”只表示不能据该读法援引第 10 条。合同效力、善意、其他请求权和担保责任另查。两句能否分别类推仍可独立判断。

| 法源及边界 | 证明 |
| --- | --- |
| 公司法第 15 条第 3 款与解释第 8 条第 1 款第 3 项。全员回避时内部多数决不通过。零权数下直接交叉相乘会误判零签字达标，两种签字候选均不适用 | `full_recusal_no_signature_conclusion` |
| 公司法第 60、92、112 条。按担保时的完整名册辨认不同股东，非按发起人数。第 112 条第 2 款明指不设股东会。沿用[治理模型](../../../CnLaw/Semantics/CivilCommercial/Company/JscGovernance.lean)的书面决定读法，即使文件齐备，[一致书面同意补丁](../../../CnLaw/Semantics/CivilCommercial/Company/Basic.lean)与原表决公式仍有区别 | `written_decision_does_not_settle_defense`, `other_owner_blocks_both` |
| 解释第 10 条两句话。精确界定分歧，分别见证程序抗辩、其他债权人请求，不让类推意见进入现行候选集 | `difference_iff`, `procedural_disagreement`, `other_creditor_disagreement`, `analogy_never_current`, `express_coverage_iff` |
| 解释第 10 条第二句与公司法第 23 条第 3 款。被请求人身份、因果关系和举证分别检验 | `other_creditor_iff`, `independence_alone_insufficient` |
| 解释第 9 条的上市公司、其已公开披露的控股子公司、股票在国务院批准的其他全国性证券交易场所交易的公司，另行核对披露。上市公司另查第 8 条第 2 款和公司法第 135 条。为取得本公司或母公司股份提供担保另查第 163 条及例外。范围不明、空名册及第二句所需证据待定时均不作结论 | `outside_domain_no_conclusion`, `special_or_unknown_no_conclusion`, `pending_evidence_no_conclusion` |
