## 《黑土地保护法》第十一条：黑土地保护科技支撑

《中华人民共和国黑土地保护法》（cn_07_021，2022-06-24 通过，2022-08-01 施行）第十一条分四款规定科技支撑能力建设与协同攻关、技术培训指导、鼓励相关主体开展技术服务及国际合作交流。

模块 `CnLaw.Semantics.Ecology.BlackSoil.ScienceAndTechnologySupport`，命名空间 `CnLaw.Semantics.BlackSoil.ScienceAndTechnologySupport`。与既有 `BlackSoil` 各模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第11条第1款 | 加强科技支撑能力 ∧ 科技创新重点支持 ∧ 鼓励协同攻关 ∧ 鼓励支持科研和成果推广 四项全部成立 → 第1款要求成立。 | `art11_paragraph1_iff`, `art11_paragraph1_negated_iff`, `art11_paragraph1_edges` |
| 第11条第2款 | 技术培训 ∧ 指导服务 两项均成立 → 第2款要求成立。 | `art11_paragraph2_iff`, `art11_paragraph2_negated_iff`, `art11_paragraph2_edges` |
| 第11条第3款 | 鼓励各类主体开展技术服务 ∧ 技术服务与黑土地保护相关 → 第3款要求成立。 | `art11_paragraph3_iff`, `art11_paragraph3_negated_iff`, `art11_paragraph3_edges` |
| 第11条第4款 | 支持国际合作 ∧ 支持国际交流 → 第4款要求成立。 | `art11_paragraph4_iff`, `art11_paragraph4_negated_iff`, `art11_paragraph4_edges` |

**未纳入本模块。** 科技支撑、培训指导、技术服务及国际合作的具体认定，由外部事实或有权解释核定；“等”为不穷尽列举。

**适用说明。** 模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；未定只在可能影响结果时传播、不塌陷为否定。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Ecology.BlackSoil.ScienceAndTechnologySupport`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/ScienceAndTechnologySupport.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_07_021/articles/第011条.md`；全国覆盖登记见 [`data/semantic_coverage/black-soil-science-technology-support.json`](../../../data/semantic_coverage/black-soil-science-technology-support.json)。
