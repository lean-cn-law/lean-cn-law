## 《保险法》第二十六条：保险金请求的诉讼时效期间

[《中华人民共和国保险法》第二十六条](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_4c715a53f3d4402c89f62ae77809f638.html)（`cn_03_010`，2015-04-24 修正并施行）。期间计算参照[《民法典》第二百至二百零三条](https://www.court.gov.cn/zixun/xiangqing/233181.html)。

模块 `CnLaw.Semantics.CivilCommercial.Insurance.ClaimLimitationPeriods` · 命名空间 `CnLaw.Semantics.CivilCommercial.Insurance.ClaimLimitationPeriods`

| 条款 | 前提、结论与边界 | 证明 |
| --- | --- | --- |
| 两款共用的时间核验 | 计算公历末日，顺延后核对请求时刻。保留时间待核的原因。 | `art26_timing_iff`, `art26_timing_unknown_iff` |
| 第一款 | 非人寿保险，被保险人或受益人请求赔偿或者给付，二年。 | `art26_non_life_limitation_iff`, `art26_non_life_limitation_negated_iff`, `art26_non_life_limitation_edges` |
| 第二款 | 人寿保险，被保险人或受益人请求给付，五年。 | `art26_life_limitation_iff`, `art26_life_limitation_negated_iff`, `art26_life_limitation_edges` |

本专题按保险法第二十六条明文核对期间。人寿保险以外的其他保险，核对被保险人或受益人向保险人请求赔偿或给付保险金的二年期间。人寿保险核对上述主体请求给付保险金的五年期间。险种、请求内容和请求主体分别依证据确认。

先核定知道或应当知道保险事故发生之日。按公历年计算，开始日不计入。取到期月的对应日，没有对应日取月末日。末日是法定休假日的，顺延至休假结束的次日。末日按二十四时截止，有业务时间则以停止业务时间截止。请求时刻与截止时刻按当日分钟输入，等于截止时刻仍在期内。

日历由调用方逐日核实，周末和调休按适用安排录入。日期无效、请求早于起算事实、日历缺失或冲突、末日时刻不明、顺延超出内核检索范围，时间项均待核。该项须与险种及请求要件合看。未处理时效中止、中断、延长或适用哪一时效规范的争议。不能由期间核验直接推断给付义务或胜诉结果。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_03_010/articles/第026条.md`；全国覆盖登记见 [`data/semantic_coverage/insurance-claim-limitation.json`](../../../data/semantic_coverage/insurance-claim-limitation.json)。
