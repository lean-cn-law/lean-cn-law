## 十六处「可以处以罚款」未定幅度，比例封顶不能替代绝对封顶

《行政处罚法》（2021-07-15 施行）第 9 条把罚款列为处罚种类，第 11、12 条要求下位法在法律规定的
「行为、种类和幅度」内作具体规定，第 34 条要求制定裁量基准。但下列十六处**现行有效**条文
只写「可以处以罚款」，条文本身未给出任何金额或倍数幅度。

新增模块 `CnLaw.Semantics.Administrative.AdministrativePenalty.UnboundedDiscretionaryFine`，
命名空间 `CnLaw.Semantics.UnboundedDiscretionaryFine`。固定语料 `lexifina/china-law@8cfb75cf`。

| 法律（现行版本） | 条文 | 触发情形 |
| --- | --- | --- |
| 《建筑法》（2019-04-23） | 第 64、71、72、75 条 | 擅自施工、不消除事故隐患、要求降低质量、不履行保修 |
| 《海关法》（2021-04-29） | 第 85、86、88 条 | 未申报超量自用物品、五项监管违规、未备案报关 |
| 《劳动法》（2018-12-29） | 第 90、92 条 | 违法延长工时、劳动安全卫生条件不符 |
| 《价格法》（1998-05-01） | 第 39 条（无违法所得分支）、第 44 条 | 不执行政府定价且无违法所得、拒不提供资料 |
| 《土地管理法》（2020-01-01） | 第 76 条 | 拒不履行土地复垦义务 |
| 《国防动员法》（2026-10-01） | 第 79 条 | 拒绝提供潜力统计资料等 |
| 《兵役法》（2021-10-01） | 第 59 条 | 妨害兵役工作 |
| 《预备役人员法》（2023-03-01） | 第 61 条 | 妨害预备役人员工作 |
| 《促进科技成果转化法》（2015-10-01） | 第 50 条 | 侵占他人科技成果 |

证明：`all_sixteen_registered`（十六处全部登记且均声明无幅度）、按法分组的
`construction_four_no_amount`、`customs_three_no_amount`、`labor_two_no_amount`、
`price_two_no_amount`、`land_art76_no_amount`、`defenseMobilization_art79_no_amount`、
`militaryService_art59_no_amount`、`reserve_art61_no_amount`、`techTransfer_art50_no_amount`。

**算术后果**：《行政处罚法》第 72 条第一款第（一）项规定加处罚款「不得超出罚款的数额」，
这是**相对于本金的比例封顶**，不是绝对金额封顶。当本金本身无上界时：

- `unbounded_principal`：对任意上限都存在更大的罚款数额；
- `unbounded_total_despite_proportional_cap`：即便加处罚款被封顶在本金以内，
  应缴总额（本金 + 加处罚款）仍无上界；
- `surcharge_within_principal`：第 72 条的比例封顶本身成立，问题不在封顶失效，而在封顶基准无界。

模型只判断「条文是否给出罚款幅度」与「比例封顶下的总额是否有界」两个事实；
不判断个案应罚多少，不判断下位法或裁量基准是否已补充幅度，不认定瑕疵类型。

## 查重与覆盖说明

- `results/national_310/faults.jsonl` 的 23 条 `refToInactive` 处理**援引已废止法律**，与本专题不同。
- `results/admin_regs/faults.jsonl` 的 534 条覆盖行政法规，不含这十六处全国性法律条文。
- `results/unified_defects_ledger.json` 中与「可以处以罚款」相关的仅 1 条（`f80dc056ef68`，
  《建筑法》第 69、72 条**主体遗漏**），其争点是「建设单位与监理串通」的处罚主体空缺，
  不是罚款幅度；本专题第 72 条与之条文相同但命题不同，不构成重复。
- 既有 `CnLaw/Semantics/Administrative/AdministrativePenalty/LateSurcharge.lean` 只核验第 72 条的
  加处罚款数额规则，假定罚款数额为给定输入；本专题补上的正是「该输入本身无界」这一环。
- `CnLaw/Findings/NationalAudit/Economic.lean` 的零基数比例罚坍缩针对**有比例基数**的条款，
  本专题针对**无任何幅度**的条款，两者不重叠。
- 已排除《外资企业法》第 14 条与《中外合作经营企业法》第 15 条：两法已于 2020-01-01 被
  《外商投资法》第 42 条废止，不属现行有效规范。
