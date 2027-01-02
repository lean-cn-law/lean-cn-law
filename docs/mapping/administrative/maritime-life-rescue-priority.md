## 《海上交通安全法》第六十六条：生命救助权利与优先

《中华人民共和国海上交通安全法》（cn_04_005，2021-04-29 修订，2021-09-01 施行）第六十六条：海上遇险人员依法享有获得生命救助的权利。生命救助优先于环境和财产救助。

模块 `CnLaw.Semantics.Administrative.MaritimeTraffic.SearchRescueRightsAndDuties`，命名空间 `CnLaw.Semantics.Administrative.MaritimeTraffic.SearchRescueRightsAndDuties`。与既有 `MaritimeTraffic` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第66条（生命救助权利） | 海上遇险人员依法享有生命救助权利 ∧ 生命救助优先于环境和财产救助 → 第66条要求成立。 | `art66_life_rescue_priority_iff`, `art66_life_rescue_priority_negated_iff`, `art66_life_rescue_priority_edges` |

**未纳入本模块。** 遇险人员生命救助权利与救助优先顺位的具体认定，均由外部规范或事实核定。

**适用说明。** 第66条为两要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.MaritimeTraffic.SearchRescueRightsAndDuties`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.MaritimeTraffic.SearchRescueRightsAndDuties.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_005/articles/第066条.md`；全国覆盖登记见 [`data/semantic_coverage/maritime-life-rescue-priority.json`](../../../data/semantic_coverage/maritime-life-rescue-priority.json)。
