## 《集会游行示威法》第四条：行使权利的条件与界限

《中华人民共和国集会游行示威法》（cn_02_015，2009-08-27 修正并施行）第四条：公民在行使集会、游行、示威的权利的时候，必须遵守宪法和法律，不得反对宪法所确定的基本原则，不得损害国家的、社会的、集体的利益和其他公民的合法的自由和权利。

模块 `CnLaw.Semantics.Constitutional.Assembly.RightsConditionsAndLimits`，命名空间 `CnLaw.Semantics.Constitutional.Assembly.RightsConditionsAndLimits`。与既有 `Assembly` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第4条（行使权利的条件与界限） | 公民行使集会、游行、示威权利 ∧ 遵守宪法和法律 ∧ 不反对宪法基本原则 ∧ 不损害国家、社会、集体利益和其他公民合法自由和权利 → 第4条要求成立。 | `art4_rights_conditions_and_limits_iff`, `art4_rights_conditions_and_limits_negated_iff`, `art4_rights_conditions_and_limits_edges` |

**未纳入本模块。** 遵守宪法法律、反对基本原则及损害利益的认定，均由外部事实或有权解释核定。

**适用说明。** 第4条为四要件合取（含两项禁止性条件）。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.Assembly.RightsConditionsAndLimits`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/RightsConditionsAndLimits.lean --check-downstream`（生成 14 个候选：14 有效、0 无效；拦截 14/14，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_015/articles/第004条.md`；全国覆盖登记见 [`data/semantic_coverage/assembly-rights-conditions-limits.json`](../../../data/semantic_coverage/assembly-rights-conditions-limits.json)。
