## 《体育法》第七十二条：职业体育发展体系与俱乐部治理

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第七十二条：国家完善职业体育发展体系，拓展职业体育发展渠道，支持运动员、教练员职业化发展，提高职业体育的成熟度和规范化水平。职业体育俱乐部应当健全内部治理机制，完善法人治理结构，充分发挥其市场主体作用。

模块 `CnLaw.Semantics.Administrative.Sports.ProfessionalSportsSystem`，命名空间 `CnLaw.Semantics.Administrative.Sports.ProfessionalSportsSystem`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第72条第1款 | 完善发展体系 ∧ 拓展发展渠道 ∧ 支持运动员教练员职业化 ∧ 提高成熟度规范化水平 → 第72条要求成立。 | `art72_professional_sports_system_iff`, `art72_professional_sports_system_negated_iff`, `art72_professional_sports_system_edges` |
| 第72条第2款（supporting） | 俱乐部健全内部治理机制 ∧ 完善法人治理结构 ∧ 发挥市场主体作用；条号款号由定理固定。 | `art72_professional_sports_system_iff`, `art72_supporting_provision` |

**未纳入本模块。** 发展体系、渠道、职业化、成熟度规范化及俱乐部治理的具体认定，均由外部规范或事实核定。

**适用说明。** 第72条为七要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.ProfessionalSportsSystem`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.ProfessionalSportsSystem.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第072条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-professional-sports-system.json`](../../../data/semantic_coverage/sports-professional-sports-system.json)。
