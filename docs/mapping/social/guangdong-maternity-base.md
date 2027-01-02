## 广东新参保单位没有上年工资，生育津贴能否计发？

模块 `CnLaw.Examples.GuangdongMaternityBase`，命名空间 `CnLaw.Examples.GuangdongMaternityBase`。

[社会法复核线索 ae8231661021](https://github.com/lean-cn-law/lean-cn-law/issues/446)设单位 2025 年 3 月成立、职工 5 月生育。[《社会保险法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_e81d115419b4463ebb59ec46467fb136.html)（2018 年修正）第 54、56 条给出待遇条件和上年度单位月均工资基准。将原例放在广东，还须查明单位何时首次参保。仅凭成立日期或上年记录缺失，不能认定本年度新参保。

[《广东省职工生育保险规定》](https://www.hengqin.gov.cn/lab/flfg/szfgz/content/post_3509368.html)（2022 年修订）第 15、16 条和[《广东省职工生育保险经办规程》](https://www.gdwc.gov.cn/zjwcybj/gkmlpt/content/1/1923/post_1923298.html)（粤医保规〔2024〕5 号）第 9、21、33 条适用于此例。设单位 3 月首次按时足额缴费且持续缴费，女职工 5 月单胎顺产。本年度参保职工月均工资已核定为 9,000 元，按 98 天计得 9,000 ÷ 30 × 98 = 29,400 元。工资取数截止月、跨期连续参保情况和工资差额另核。

| 复核点 | [回放证明](../../../CnLaw/Examples/GuangdongMaternityBase.lean) |
| --- | --- |
| 全国待遇入口与地方金额分别核对。上年记录缺失时，仅本年度新参保分支可能出金额 | `may_2025`、`no_prior_amount_iff` |
| 事件月在 2024 年 7 月至 2027 年 6 月内，且在首缴次月至停缴当月内（未停缴则无停缴上限）。本年核定月均工资与核定天数都须为正 | `new_amount_iff`、`new_amount_none_iff`、`contribution_months` |
| 本年核定记录不变时，新参保分支不依赖其他记录。工资增减 1 分，98 天津贴相应增减 49/15 分，保留分以下精度 | `new_amount_independent`、`wage_boundaries` |
| 既有单位的上年记录缺失、缴费工资总额为零或累计参保人次为零时，模型不出金额。跨年取数用不同的合成记录检验 | `prior_unusable`、`year_change` |

模型未算出金额时，应分别核查适用期、缴费段、天数和记录。该输出不能直接作为拒付依据。广东的替代基数只回答本地情形，全国线索仍待分地区复核。
