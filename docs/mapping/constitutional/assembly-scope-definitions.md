## 《集会游行示威法》第二条：适用范围、定义与排除

《中华人民共和国集会游行示威法》（cn_02_015，2009-08-27 修正并施行）第二条分五款规定本法适用范围、集会、游行、示威的定义及不适用本法的活动。

模块 `CnLaw.Semantics.Constitutional.Assembly.ScopeAndDefinitions`，命名空间 `CnLaw.Semantics.Constitutional.Assembly.ScopeAndDefinitions`。与既有 `Assembly` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第2条第1款（适用地域） | 在中华人民共和国境内 ∧ 举行集会、游行、示威 → 适用本法。 | `art2_territorial_scope_iff`, `art2_territorial_scope_negated_iff`, `art2_territorial_scope_edges` |
| 第2条第2款（集会定义） | 聚集于露天公共场所 ∧ 发表意见、表达意愿 → 集会定义要求成立。 | `art2_assembly_definition_iff`, `art2_assembly_definition_negated_iff`, `art2_assembly_definition_edges` |
| 第2条第3款（游行定义） | 在公共道路、露天公共场所列队行进 ∧ 表达共同意愿 → 游行定义要求成立。 | `art2_procession_definition_iff`, `art2_procession_definition_negated_iff`, `art2_procession_definition_edges` |
| 第2条第4款（示威定义） | 在露天公共场所或者公共道路上以集会、游行、静坐等方式 ∧ 表达要求、抗议或者支持、声援等共同意愿 → 示威定义要求成立。 | `art2_demonstration_definition_iff`, `art2_demonstration_definition_negated_iff`, `art2_demonstration_definition_edges` |
| 第2条第5款（排除） | 属于文娱体育活动、正常宗教活动或者传统民间习俗活动之一 → 不适用本法。 | `art2_excluded_activities_iff`, `art2_excluded_activities_negated_iff`, `art2_excluded_activities_edges` |

**未纳入本模块。** 活动性质、地域、场所、意愿表达及排除情形中“正常”“传统”等具体认定，均由外部事实或有权解释核定。

**适用说明。** 分款建模。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.Assembly.ScopeAndDefinitions`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/ScopeAndDefinitions.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_015/articles/第002条.md`；全国覆盖登记见 [`data/semantic_coverage/assembly-scope-definitions.json`](../../../data/semantic_coverage/assembly-scope-definitions.json)。
