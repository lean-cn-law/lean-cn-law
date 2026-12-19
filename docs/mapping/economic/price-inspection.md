## 暂停营业后仍经营，收入为零与金额待核有何不同

[《价格法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/jls/art/2023/art_3da9131ab041449d9af2af886ee33766.html)（1998 年 5 月 1 日施行）第 34 条第 3、4 项及第 43 条，[《价格违法行为行政处罚规定》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/jls/art/2023/art_24015b958b234283ae089ee0ee426c0a.html)（2010 年 12 月 4 日第三次修订施行）第 15、18 条。保存程序对读[《行政处罚法》](https://www.miit.gov.cn/zwgk/zcwj/flfg/art/2022/art_76d37c09bd594d67b80ec2aa6fababcc.html)（2021 年 7 月 15 日起施行的修订本）第 56、85 条和[《市场监督管理行政处罚程序规定》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_a6723912cc224d1997467227469760ca.html)（[第二次修正](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_fd2a36729dcd4b219b31f5b19ad21f9d.html)自 2022 年 11 月 1 日施行）第 33–35 条。

[PriceInspection.lean](../../../CnLaw/Semantics/Economic/MarketRegulation/PriceInspection.lean) 限适用上述版本的市场监管部门对经营者的价格监督检查。`source_locations` 核对全国层 S030、行政处罚法骨架的条款标记。金额以分计。

| 核验环节 | 改变结论的事实 | 证明 |
|---|---|---|
| 第 34 条第 3 项与处罚规定第 15 条 | 至少两名执法人员并出示证件。暂停须有必要性，情节复杂或严重且查明后可能给予较重处罚，若不暂停则违法将继续并可能影响认定，其他措施又不足以保证查明。即使条件满足也须另核实际命令 | `suspension_iff` |
| 第 34 条第 4 项与行政处罚法第 56 条 | 同一检查程序下，证据可能灭失或以后难取，另核负责人批准。紧急保存的 24 小时报告及补办批准、清单和通知等依法核实，未明时交回复核 | `preservation_iff`、`review_measure_iff` |
| 保存后的期限 | 分别录入行政处罚法的首次处理决定和市监程序规定第 35 条的首次相关措施。第七个工作日当天作出仍在上限内。至当日结束未采取相关措施，原保存措施逾期自动解除，不能以该措施追究解除后才发生的行为 | `future_iff`、`seventh_day`、`missed_iff`、`lapse_iff`、`no_later_property_trigger` |
| 第 43 条两种行为 | 不停业按相关营业所得计算，转移、隐匿或销毁依法登记保存的财物按其去重后的价值计算。两项各为一至三倍，不互换基数 | `interval_iff`、`income_zero_iff`、`property_iff`、`bases_independent` |

`clock` 的日期是已核定的工作日序。未发生事件用 `none`，未来事件被拒绝。`subsequent` 只判断已过观察日后原措施的效力，假定未另采取新措施。已及时采取相关措施时，仍按具体处理结果另核效力。此前发生的行为按行为时状态核对。未采取措施或未发生相应行为时，本项不触发（`no_trigger_iff`）。措施效力待查或检查条件不齐时先复核措施（`review_measure_iff`），基数未明时再核金额（`review_amount_iff`）。

[经济法初筛第 11 项](../../../reports/national_300_semantic_audit/05_economic.md)（`1d1e97e613a9`）的算术部分可复现。有效命令下仍营业而核定相关营业所得为零时，乘积区间为 0 至 0 分。若另有价值 1 分的依法保存财物被隐匿，该项为 1 至 3 分。`collapse_iff` 和 `positive_possible_iff` 刻画端点相等和存在正数金额的充要条件。处罚规定第 18 条针对该规定中按违法所得计罚的情形，不据此把未核明的相关营业所得或财物价值记为零。区间不产生零元处罚建议，是否另有责任、如何竞合或裁量及是否存在立法瑕疵留待法学复核。
