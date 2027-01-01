## 《体育法》第一百一十二条：违规舞弊责任与赛事赌博查处

[《中华人民共和国体育法》第一百一十二条](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_857b9a2fc0e040c691f6f03eaac18644.html)（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）。

模块 `CnLaw.Semantics.Administrative.Sports.MisconductAndGamblingLiability` · 命名空间 `CnLaw.Semantics.Administrative.Sports.MisconductAndGamblingLiability`

| 条款 | 前提、结论与边界 | 证明 |
| --- | --- | --- |
| 普通处理条件 | 主体、违法、违规行为均成立。 | `art112_ordinary_duty_iff`, `art112_ordinary_duty_negated_iff`, `art112_ordinary_duty_edges` |
| 普通处理履行 | 普通处理适用且已依规处理，独立于名单事实。 | `art112_misconduct_liability_iff`, `art112_misconduct_liability_negated_iff`, `art112_misconduct_liability_edges`, `art112_ordinary_independent` |
| 名单条件 | 共同前提加情节严重和社会影响恶劣。 | `art112_listing_duty_iff`, `art112_listing_duty_negated_iff`, `art112_listing_duty_edges` |
| 列入履行 | 应列且法定机关已列入。 | `art112_listing_performed_iff`, `art112_listing_performed_negated_iff`, `art112_listing_performed_edges` |
| 没收并处罚款条件 | 共同前提成立且有违法所得。 | `art112_penalty_duty_iff`, `art112_penalty_duty_negated_iff`, `art112_penalty_duty_edges` |
| 没收与罚款履行 | 两项分别检验，罚款区间含两端。 | `art112_penalty_iff`, `art112_penalty_negated_iff`, `art112_penalty_edges` |
| 赛事赌博 | 查明利用赛事赌博且公安机关已依法查处。 | `art112_gambling_liability_iff`, `art112_gambling_liability_negated_iff`, `art112_gambling_liability_edges` |

普通处理、纳入名单、没收和罚款共用同一组前提。行为人属于运动员、教练员或裁判员，违反体育法规定，且有违反体育道德和体育赛事规则、弄虚作假、营私舞弊等行为。三项均成立时，体育组织应依规处理。另查普通处理是否已完成。

在共同前提下，情节严重且社会影响恶劣，县级以上人民政府体育行政部门应将行为人纳入限制、禁止参加竞技体育活动名单。是否应列和是否已经列入分别核验。严重程度及社会影响均不决定普通处理是否已落实。

有违法所得还应没收并处罚款，无需先查明应列名单。对适用的事件，第一分量核验没收，第二分量核验一万元至十万元罚款，两项依法均应履行。金额已查明才作核验，按分输入。零表示未处罚款，金额不明时不得填零。履行分量为否定时应对照相应的适用条件。

第二款独立处理赛事赌博。利用体育赛事从事赌博，由公安机关依法查处。模型同时核对该事实和实际查处情况。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第112条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-misconduct-and-gambling-liability.json`](../../../data/semantic_coverage/sports-misconduct-and-gambling-liability.json)。
