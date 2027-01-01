## 《专利法》第四十二条：专利权期限与期限补偿

《中华人民共和国专利法》（cn_03_003，2020-10-17 修正，2021-06-01 施行）第四十二条分三款规定：发明专利期限 20 年、实用新型 10 年、外观设计 15 年，均自申请日起计算；申请日满 4 年且实质审查请求日满 3 年后授权的发明专利权，应专利权人请求就授权过程中不合理延迟（非申请人引起）给予期限补偿；新药相关发明专利应请求给予补偿，补偿期限不超过 5 年，批准上市后总有效专利权期限不超过 14 年。

模块 `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentTermAndCompensation`，命名空间 `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentTermAndCompensation`。与既有 `PatentTerm` 等模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第42条第1款（发明） | 自申请日起计算 ∧ 期限年数 = 20 → 发明期限要求成立。 | `art42_invention_term_iff`, `art42_invention_term_negated_iff`, `art42_invention_term_edges` |
| 第42条第1款（实用新型） | 自申请日起计算 ∧ 期限年数 = 10 → 实用新型期限要求成立。 | `art42_utility_model_term_iff`, `art42_utility_model_term_negated_iff`, `art42_utility_model_term_edges` |
| 第42条第1款（外观设计） | 自申请日起计算 ∧ 期限年数 = 15 → 外观设计期限要求成立。 | `art42_design_term_iff`, `art42_design_term_negated_iff`, `art42_design_term_edges` |
| 第42条第2款 | 申请日满 4 年 ∧ 实审请求日满 3 年 ∧ 专利权人请求 ∧ 存在不合理延迟 ∧ 非申请人引起时，应给予期限补偿；前提不成立视为未触发。 | `art42_paragraph2_iff`, `art42_paragraph2_negated_iff`, `art42_paragraph2_edges` |
| 第42条第3款 | 新药在华获上市许可 ∧ 专利权人请求时，给予补偿 ∧ 补偿期限 ≤ 5 年 ∧ 批准上市后总有效专利权期限 ≤ 14 年。 | `art42_paragraph3_iff`, `art42_paragraph3_negated_iff`, `art42_paragraph3_edges` |

**未纳入本模块。** 申请日、实质审查请求日、上市许可及延迟成因的认定，由外部事实或有权解释核定；期限按整年精确 Nat 临界值 20/10/15、4/3、5/14 刻画。

**适用说明。** 第1款三个模型、第2、3款条件规范；模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentTermAndCompensation`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentTermAndCompensation.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_03_003/articles/第042条.md`；全国覆盖登记见 [`data/semantic_coverage/patent-term-compensation.json`](../../../data/semantic_coverage/patent-term-compensation.json)。
