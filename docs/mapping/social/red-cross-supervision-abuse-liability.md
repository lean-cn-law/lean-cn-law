## 《红十字会法》第二十八条：政府有关部门及其工作人员滥用职权等的责任

[《中华人民共和国红十字会法》第二十八条](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/201808/t20180830_780662.html)（`cn_06_009`，2017-02-24 修订，2017-05-08 施行）。

模块 `CnLaw.Semantics.Social.RedCrossSociety.SupervisionAbuseLiability` · 命名空间 `CnLaw.Semantics.Social.RedCrossSociety.SupervisionAbuseLiability`

| 条款 | 前提、结论与边界 | 证明 |
| --- | --- | --- |
| 处分条件 | 主体、实施监督管理的场景和三项行为之一。 | `art28_disciplinary_duty_iff`, `art28_disciplinary_duty_negated_iff`, `art28_disciplinary_duty_edges` |
| 处分履行 | 条件成立且已依法处分相应责任人员。 | `art28_disciplinary_sanction_iff`, `art28_disciplinary_sanction_negated_iff`, `art28_disciplinary_sanction_edges` |
| 刑事追责条件 | 同一主体、场景、行为加上构成犯罪。 | `art28_criminal_duty_iff`, `art28_criminal_duty_negated_iff`, `art28_criminal_duty_edges` |
| 刑事追责履行 | 条件成立且已依法追责。 | `art28_criminal_liability_iff`, `art28_criminal_liability_negated_iff`, `art28_criminal_liability_edges` |
| 两项共同边界 | 监督管理场景被否定时，四项结果均为否定。 | `art28_outside_supervision` |

核对同一行为。主体是各级人民政府有关部门或其工作人员。行为必须发生在实施红十字会法所指监督管理的过程中，并属于滥用职权、玩忽职守、徇私舞弊中的至少一种。具体监督范围与行为性质须结合事实查明。

共同条件成立时，应对直接负责的主管人员和其他直接责任人员依法给予处分。是否已经处分另查。相同行为经核定构成犯罪的，应依法追究刑事责任，再查追责是否落实。没有给予处分不能排除刑事追责。没有构成犯罪也不排除处分。

本条不适用时，不据此推断其他法律上的责任。具体罪名、量刑和个人责任归属另查。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_06_009/articles/第028条.md`；全国覆盖登记见 [`data/semantic_coverage/red-cross-supervision-abuse-liability.json`](../../../data/semantic_coverage/red-cross-supervision-abuse-liability.json)。
