## 《刑法》第九十六条：违反国家规定的定义

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第九十六条：本法所称违反国家规定，是指违反全国人民代表大会及其常务委员会制定的法律和决定，国务院制定的行政法规、规定的行政措施、发布的决定和命令。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.ViolatingStateRegulationsCrime` · 命名空间 `CnLaw.Semantics.CriminalViolatingStateRegulations`。与既有总则模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第96条（违反国家规定） | 违反全国人民代表大会及其常务委员会制定的法律和决定 ∨ 违反国务院制定的行政法规、规定的行政措施、发布的决定和命令 → 属于违反国家规定。 | `art96_violating_state_regulations_iff`, `art96_violating_state_regulations_negated_iff`, `art96_violating_state_regulations_edges` |

**未纳入本模块。** “全国人民代表大会及其常务委员会制定的法律和决定”“国务院制定的行政法规、规定的行政措施、发布的决定和命令”的认定，具体规范文件的效力、位阶与适用，均由外部规范或事实核定。

**适用说明。** 第96条“违反国家规定”为两类范围择一（or）。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ViolatingStateRegulationsCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ViolatingStateRegulationsCrime.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第096条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-violating-state-regulations.json`](../../../data/semantic_coverage/criminal-violating-state-regulations.json)。
