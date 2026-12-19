## 电力法罚款倍数、固定罚款与处罚触发

《中华人民共和国电力法》 · cn_05_025 · 2018-12-29 修正施行 · 核对 2026-12-18

模块 `CnLaw.Semantics.Economic.ElectricPower.PenaltyTiers` · 命名空间 `CnLaw.Semantics.Economic.ElectricPower.PenaltyTiers`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 61 | 非法占用变电设施用地、输电线路走廊、电缆通道逐项独立，任一确立时限期改正触发成立；再逾期不改正时强制清除障碍触发成立。 | `article61_established, article61_gates, article61_firstTrigger_iff, article61_secondTrigger_iff` |
| 63 | 未经许可且从事供电或者变更供电营业区任一确立时可以并处违法所得五倍以下罚款，区间下限为零表示裁量可以不处；违法所得负数或未经许可未确立时区间无结果；与第71条同额基数时罚款区间恒等。 | `article63_established, article63_gates, article63_fine_characterization, article63_fine_bounds, article63_article71_same_ceiling` |
| 64 | 拒绝供电与中断供电逐项独立，任一确立且情节严重时行政处分触发成立；情节严重未定时保留未定。 | `article64_established, article64_gates, article64_established_iff, article64_negated_iff` |
| 65 | 危害供电、用电安全与扰乱供电、用电秩序逐项独立，情节严重与拒绝改正逐项独立，两组各任一确立时中止供电裁量触发成立且可以并处五万元以下罚款。 | `article65_established, article65_gates, article65_fine_characterization, article65_trigger_iff` |
| 67 | 减少农业和农村用电指标且情节严重时行政处分触发成立，造成损失时赔偿触发成立；情节严重未定不污染赔偿触发。 | `article67_established, article67_gates, article67_firstTrigger_iff, article67_secondTrigger_iff` |
| 68 | 未经批准与未采取安全措施逐项独立，任一确立且危及电力设施安全时停止作业、恢复原状并赔偿损失触发成立。 | `article68_established, article68_gates, article68_established_iff, article68_negated_iff` |
| 69 | 修建建筑物构筑物、种植植物、堆放物品逐项独立，任一确立且危及电力设施安全时强制拆除、砍伐或者清除触发成立。 | `article69_established, article69_gates, article69_established_iff, article69_negated_iff` |
| 70 | 列举行为以单一外部事实入参，应当给予治安管理处罚与构成犯罪逐项独立，分别触发治安管理处罚与刑事责任转致。 | `article70_established, article70_gates, article70_firstTrigger_iff, article70_secondTrigger_iff` |
| 71 | 盗窃电能时并处应交电费五倍以下罚款，应交电费负数时区间无结果但不污染刑事责任触发；构成犯罪未定不污染罚款区间。 | `article71_established, article71_gates, article71_fine_characterization, article71_trigger_iff` |
| 72 | 盗窃电力设施与以其他方法破坏电力设施逐项独立，任一确立且危害公共安全时刑事责任转致触发成立。 | `article72_established, article72_gates, article72_established_iff, article72_negated_iff` |
| 73 | 滥用职权、玩忽职守、徇私舞弊逐项独立，构成犯罪时刑事责任触发成立，尚不构成犯罪时行政处分触发成立，两项互不污染。 | `article73_established, article73_gates, article73_firstTrigger_iff, article73_secondTrigger_iff` |
| 74.1 | 违反规章制度、违章调度、不服从调度指令逐项独立，造成重大事故时刑事责任转致触发成立；镜像引文止于刑事责任句，行政处分不在结论内。 | `article74Paragraph1_established, article74Paragraph1_gates, article74Paragraph1_established_iff, article74Paragraph1_negated_iff` |
| 74.2 | 故意延误电力设施抢修与故意延误抢险救灾供电逐项独立，造成严重后果时刑事责任转致触发成立；镜像引文止于刑事责任句，行政处分不在结论内。 | `article74Paragraph2_established, article74Paragraph2_gates, article74Paragraph2_established_iff, article74Paragraph2_negated_iff` |
| 74.3 | 勒索用户与以电谋私逐项独立，主体限于电力企业的管理人员和查电人员、抄表收费人员，构成犯罪时刑事责任触发成立，尚不构成犯罪时行政处分触发成立。 | `article74Paragraph3_established, article74Paragraph3_gates, article74Paragraph3_firstTrigger_iff, article74Paragraph3_secondTrigger_iff` |

所引原文逐字核对仓库固定镜像逐条规范层（CnLawNational.N.Economic.S025），全法共75条。既有登记第59条、第60条民事赔偿、第62条、第66条不重证；第75条施行日期不在本专题内，不另写本地日期比较。第70条冒号后列举行为镜像未逐项给出原文，以单一外部事实入参。罚款、违法所得与应交电费以整数分计、档次含本数，金额负数区间无结果。「可以并处……以下」区间下限为零表示裁量可以不处；第71条「并处应交电费五倍以下」下限为零表示本条未设罚款下限。责令改正、没收违法所得、警告、追缴电费不在结论内；强制清除、中止供电、强制拆除、行政处分、赔偿与转致只核触发。构成犯罪与尚不构成犯罪为两个外部事实入参，两者同时确立时两项触发均成立。待法学复核：第70条列举行为补齐与逐项拆分、违法所得与应交电费核定口径、情节严重口径、构成犯罪与尚不构成犯罪的互斥口径、第65条中止供电与罚款的裁量衔接。
