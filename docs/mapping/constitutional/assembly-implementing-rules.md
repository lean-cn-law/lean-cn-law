## 《集会游行示威法》第三十五条：实施条例与实施办法的制定

《中华人民共和国集会游行示威法》（cn_02_015，2009-08-27 修正并施行）第三十五条分两款规定国务院公安部门制定实施条例报国务院批准施行，以及省级人大常委会制定实施办法。

模块 `CnLaw.Semantics.Constitutional.Assembly.ImplementingRules`，命名空间 `CnLaw.Semantics.Constitutional.Assembly.ImplementingRules`。与既有 `Assembly` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第35条第1款（实施条例） | 国务院公安部门制定实施条例 ∧ 报国务院批准施行 → 第1款要求成立。 | `art35_state_council_public_security_rules_iff`, `art35_state_council_public_security_rules_negated_iff`, `art35_state_council_public_security_rules_edges` |
| 第35条第2款（实施办法） | 省、自治区、直辖市人大常委会制定实施办法 → 第2款要求成立。 | `art35_provincial_measures_iff`, `art35_provincial_measures_negated_iff`, `art35_provincial_measures_edges` |

**未纳入本模块。** 国务院公安部门制定实施条例及报批、省级人大常委会制定实施办法的具体认定，均由外部事实或有权解释核定；“可以制定”为裁量性规范，由输入事实标明是否制定。

**适用说明。** 分款建模。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.Assembly.ImplementingRules`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/ImplementingRules.lean --check-downstream`（生成 8 个候选：8 有效、0 无效；拦截 8/8，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_015/articles/第035条.md`；全国覆盖登记见 [`data/semantic_coverage/assembly-implementing-rules.json`](../../../data/semantic_coverage/assembly-implementing-rules.json)。
