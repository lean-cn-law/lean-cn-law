## 《刑法》第二百九十七条、第二百九十八条：非法携带武器、管制刀具、爆炸物参加集会、游行、示威罪；破坏集会、游行、示威罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百九十七条：违反法律规定，携带武器、管制刀具或者爆炸物参加集会、游行、示威的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利。第二百九十八条：扰乱、冲击或者以其他方法破坏依法举行的集会、游行、示威，造成公共秩序混乱的，处五年以下有期徒刑、拘役、管制或者剥夺政治权利。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.AssemblyWeaponsAndDisruptionCrime` · 命名空间 `CnLaw.Semantics.CriminalAssemblyWeaponsAndDisruption`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第二百九十七条（构成要件） | 违反法律规定 ∧（携带武器 ∨ 携带管制刀具 ∨ 携带爆炸物）∧ 参加集会、游行、示威 → 构成要件成立。 | `art297_carrying_weapons_to_assembly_elements_iff`, `art297_carrying_weapons_to_assembly_elements_negated_iff`, `art297_carrying_weapons_to_assembly_elements_edges` |
| 第297条有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制、剥夺政治权利不在本模型。 | `art297_fixed_term_bounds_iff`, `art297_fixed_term_bounds_negated_iff`, `art297_fixed_term_bounds_edges` |
| 第二百九十八条（构成要件） | （扰乱 ∨ 冲击 ∨ 以其他方法破坏）∧ 依法举行的集会、游行、示威 ∧ 造成公共秩序混乱 → 构成要件成立。 | `art298_disrupting_lawful_assembly_elements_iff`, `art298_disrupting_lawful_assembly_elements_negated_iff`, `art298_disrupting_lawful_assembly_elements_edges` |
| 第298条有期徒刑幅度 | 五年以下为 6 至 60 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制、剥夺政治权利不在本模型。 | `art298_fixed_term_bounds_iff`, `art298_fixed_term_bounds_negated_iff`, `art298_fixed_term_bounds_edges` |

**未纳入本模块。** “违反法律规定”“武器”“管制刀具”“爆炸物”“参加集会、游行、示威”“扰乱”“冲击”“以其他方法破坏”“依法举行”“造成公共秩序混乱”的认定，管制、拘役、剥夺政治权利的适用，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第297条构成要件为“违反法律规定 ∧（携带武器 ∨ 携带管制刀具 ∨ 携带爆炸物）∧ 参加集会、游行、示威”，第298条构成要件为“（扰乱 ∨ 冲击 ∨ 以其他方法破坏）∧ 依法举行的集会、游行、示威 ∧ 造成公共秩序混乱”；有期徒刑月数依第45条与第99条核定（6–36 / 6–60）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AssemblyWeaponsAndDisruptionCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/AssemblyWeaponsAndDisruptionCrime.lean --check-downstream`（本地 24 个候选变异全部有效且全部检出，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第297条.md`、`第298条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-assembly-weapons-and-disruption.json`](../../../data/semantic_coverage/criminal-assembly-weapons-and-disruption.json)。
