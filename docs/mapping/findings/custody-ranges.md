## 增加一项有期徒刑，哪些拘役月数从此选不到？

模块和命名空间为 `CnLaw.Findings.NationalAudit.CustodyRanges`。[刑法复核意见](https://github.com/lean-cn-law/lean-cn-law/issues/448#issuecomment-8036683713)建议区分裁量区间的移动和法官选点的差别。[本次证明](../../../CnLaw/Findings/NationalAudit/CustodyRanges.lean)从任意非空的拘役、普通有期徒刑两组宣告刑出发，比较先前只有拘役和同一判决另有有期徒刑时可以选择的月数。

### 九个月还能选吗？

设两罪单独各判拘役六个月。以下均指判决宣告以前的数罪，固定其余宣告刑。每行与第一行比较，月份按整月计。

| 另外认定的罪及其宣告刑 | 决定执行主刑的月数 | 能否选择九个月 |
| --- | --- | --- |
| 无 | 拘役 6 至 12 | 可以 |
| 一罪有期徒刑 6 个月 | 有期徒刑 6 | 不能，上限下降 6 个月 |
| 一罪有期徒刑 10 个月 | 有期徒刑 10 | 不能，但可选择更长的 10 个月 |
| 两罪各有期徒刑 6 个月 | 有期徒刑 6 至 12 | 可以 |
| 一罪有期徒刑 12 个月 | 有期徒刑 12 | 不能，原上限仍可达到 |

核验的问题是原先可选的某个月数，是否比新范围内**所有**选择都长。第二行里九个月就有这种情况。第四行可以先选十一、再选十，尽管后者较短，两个区间完全相同。

### 哪些输入使上限下降？

[刑法第 42、45、69、99 条](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_890f1333b6284c3cbb225c3cd2647c4b.html)（2023 年修正，2024 年 3 月 1 日施行）给出单罪范围、并罚规则和端点。每项拘役为 1 至 6 个月，普通有期徒刑为 6 至 180 个月。拘役组上限取总和与 12 的较小值。有期徒刑合计不满 420 个月时以 240 个月封顶，达到 420 个月时以 300 个月封顶。

- 原下限至多六个月，新下限至少六个月。上限下降当且仅当新增有期徒刑恰好一项、短于拘役总和且短于十二个月。拘役各项可以长短不同。
- 有期徒刑达到两项时，新上限至少十二个月。最大降幅六个月只发生在拘役合计至少十二个月、另有且只有一项六个月有期徒刑时。
- 这里的月数指决定执行的主刑期限。[最高法院法答网第三十八批第 1 问](https://www.court.gov.cn/zixun/xiangqing/504661.html)另论先行羁押折抵。实际关押时间、刑种整体轻重、漏罪、管制、附加刑及减刑另核。是否构成立法技术瑕疵仍待法学复核。

### 两种区间标准与修订意见

**强序**要求前一区间的上限不超过后一区间的下限。**弱序**只要求上下限分别不下降。对非空闭区间，弱序等价于每个原取值都能在新范围内找到不低于它的值，且每个新取值都能在原范围内找到不高于它的值。在两个区间内取相同相对位置，弱序保证后一个值不低于前一个。比较时分母取正，未作整数舍入。

[初筛补丁](../../../CnLaw/Findings/NationalAudit/CriminalProcedural.lean)取两组已选月数中的较长者。复核意见建议把它作为下限，再允许在两组合计与适用上限之间取较小者作为上限。按原帖算例，两组从六和六变成九和六，上限按 240 计时，区间从 6 至 12 变为 9 至 15，虽能挑出十一和十的逆序，两个端点都上升。对照模型以两组期限已依法选定、计量单位已统一、封顶值已给定为前提。它只核算建议的算术性质，等日折算和用哪个总和决定封顶值还需另定。该提议未纳入现行规则集。

### 复核索引

| 核查内容 | 证明 |
| --- | --- |
| 闭区间选点逆序与强序、端点弱序及相同相对位置 | `reversal_iff`, `endpoints_iff`, `fixed_position` |
| 空组和单项越界，衔接[分组检验](../../../CnLaw/Semantics/Criminal/GeneralProvisions/SentencingBridgesAndSpecialStatutes.lean)及[主刑执行计划](../../../CnLaw/Semantics/Criminal/Sentencing/PenaltyCombination.lean) | `compare_iff`, `unsupported_iff`, `fixed_choices`, `execution_plans` |
| 两个区间均非空，新增多项时的下界，上限下降充要条件、弱序和最大降幅 | `bounds`, `multiple_terms`, `ceiling_falls_iff`, `weak_failure_iff`, `maximum_drop` |
| 至少一对选择不缩短、存在一个原值超过全部新值的精确条件、419 与 420 个月两侧 | `not_every_choice_shortens`, `lost_choice_iff`, `examples`, `chosen_months` |
| 修订意见的独立地位、允许取值、两组期限和上限均不减时的弱序、交叠例 | `draft_not_current`, `draft_limits`, `draft_endpoints`, `draft_overlap` |

[证明关联](../../../data/defect_findings/custody_ranges.json)沿用候选编号 `eeb82cd763e3`。
