## 《企业破产法》第六十六条：对法院裁定的复议申请

[《中华人民共和国企业破产法》第六十六条](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_d60b9e67b65240e4a739143cca5b57a6.html)（`cn_03_020`，2007-06-01 施行）。

模块 `CnLaw.Semantics.CivilCommercial.Bankruptcy.RulingReconsideration` · 命名空间 `CnLaw.Semantics.Bankruptcy.RulingReconsideration`

| 条款 | 前提、结论与边界 | 证明 |
| --- | --- | --- |
| 裁定种类与金额 | 第一款无需比例，第二款分母为正且两倍债权额不低于总额。 | `art66_ruling_threshold_iff`, `art66_ruling_threshold_negated_iff`, `art66_ruling_threshold_edges` |
| 申请权 | 通过相应门槛的债权人对裁定不服，十五日内可向原法院申请。 | `art66_ruling_reconsideration_iff`, `art66_ruling_reconsideration_negated_iff`, `art66_first_ignores_amounts`, `art66_ruling_reconsideration_edges` |
| 复议期间的效果 | 复议期间已开始且未结束，复议不停止执行。 | `art66_no_automatic_stay_iff`, `art66_no_automatic_stay_negated_iff`, `art66_no_automatic_stay_edges` |

先辨明裁定依据。对第六十五条第一款裁定，债权额不影响本条申请权。对第二款裁定，申请人债权额须占无财产担保债权总额的二分之一以上。将两个金额统一按分计，比较债权额的两倍和总额，无需舍入。金额待核或总额为零时，第二款比例待核。多人能否合计及债权额如何认定留待另查。

两类裁定都要求申请人是债权人、对该裁定不服，且在裁定宣布之日或收到通知之日起十五日内向作出裁定的人民法院申请。输入依法折算的天数。起算事件、顺延及实际是否申请另查。

本条复议期间已经开始、尚未结束时，裁定的执行不因复议停止。此项单独判断，不据此推断实际执行情况或其他停止执行事由。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/enterprise_bankruptcy_law.md` 第六十六条；全国覆盖登记见 [`data/semantic_coverage/bankruptcy-ruling-reconsideration.json`](../../../data/semantic_coverage/bankruptcy-ruling-reconsideration.json)。
