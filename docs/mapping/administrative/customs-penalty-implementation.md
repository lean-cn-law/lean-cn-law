# 《中华人民共和国海关行政处罚实施条例》（2022 修订现行版）形式化映射

- **模块路径**：`CnLaw/Semantics/Administrative/CustomsLaw/PenaltyImplementation.lean`
- **命名空间**：`CnLaw.Semantics.Administrative.CustomsLaw.PenaltyImplementation`
- **法源标识**：`LawIdentity.pending "sc_decree_752_customs_penalty_2022" "中华人民共和国海关行政处罚实施条例"`（版本键 `"2022-05-01"`）
- **公布修订**：2004 年 9 月 19 日国务院令第 420 号公布；2022 年 3 月 29 日国务院令第 752 号修订，2022 年 5 月 1 日施行
- **复用上位法**：`CnLaw.Semantics.Administrative.CustomsLaw.SupervisionAndLiability`（《海关法》第 82–84 条）

## 一、核心规则与定理映射表

| 条款 | 核心模型与定理 | 核验结论与规范边界 |
| :--- | :--- | :--- |
| 第 7 条 | `art7SmugglingModes`、`art7IsSmuggling`、`art7_isSmuggling_tristate_iff` | 六项走私方式三值合取检验；任一要件待查保持 `.undetermined` |
| 第 8 条 | `art8DeemedSmuggling`、`art8_bridges_customsLaw_art83`、`art8_dutiable_articles_omission` | 在五元输入映射上与《海关法》第 83 条结构一致；后段应税对象仅“货物”不含“物品”；第 8 条第 1 项明文含“明知”（仓内《海关法》第 83 条第 1 项原文未出现“明知”二字） |
| 第 9 条 | `art9Penalty`、`art9ConveyanceAndDeviceRule`、`art9_penalty_exact_caps_and_discretionary_fine`、`art9p2_three_times_threshold_and_special_device` | 四细分项均强制没收货品/违法所得、裁量“可以并处”罚款（100 万元/10 万元/等值/偷逃税款 3 倍）；第 2 款 2 年内 3 次以上工具/掩护物应当没收；存在藏匿用特制设备应当没收或拆毁，实际使用实施走私独立触发从重处罚 |
| 第 10 条 vs 《海关法》第 84 条 | `art10ConspiracyRule`、`art10_vs_customsLaw_art84_mandatory_fine_conflict` | 非犯罪通谋便利情形下，上位法《海关法》第 84 条要求强制“并处罚款”，下位实施条例第 10 条转依第 9 条降格为裁量“可以并处”，存在跨位阶刚性口径冲突 |
| 第 11 条（2022 修订） | `art11QualificationRule`、`art11_subject_rigidity_asymmetry` | 走私犯罪或 1 年内 2 次以上走私时，监管货物业务企业属裁量“可以撤销注册登记”，报关企业/人员属刚性“禁止从事报关活动” |
| 第 15 条 | `art15FineWithinStatutoryRange`、`art15_overlap_and_exact_ratio_boundaries` | 五项申报不实按定额或精确交叉相乘比例校验拟处罚款合法性（第(一)(二)项“予以警告”不罚款分支另计；第 5 项外汇/出口退税按申报价格 10%–50%）；第(一)(二)项在 `[1000元, 1万元]` 完全重叠；构成走私时排除第 15 条 |
| 第 22、26 条（2022 修订） | `art22SanctionRule`、`art26SanctionRule`、`art22_art26_vs_art9_confiscation_and_six_month_cap` | 第 22 条警告＋可处 5 万元以下罚款＋有违法所得方没收违法所得（显式 `hasIllegalGains` 输入），不没收货物或工具；第 26 条（2022 精简为 3 项）责令改正＋警告＋可暂停 6 个月以内业务（超 6 个月越界） |

## 二、规范边界与计算口径

- 金额统一折算为整数人民币**分**（`Nat`），比例检验采用交叉相乘，避免浮点及整数截断误差。
- 法定期间（1 年、2 年、6 个月）直接按年、月域计量，不折算固定日数。
- 本模块不替代个案事实认定、执法管辖分工或第 9 条各项竞合择重规则。
