## 《红十字会法》第二十九条：国际红十字和红新月运动基本原则、日内瓦公约及附加议定书的定义

《中华人民共和国红十字会法》（cn_06_009，2017-02-24 修订，2017-05-08 施行）第二十九条分三款界定“国际红十字和红新月运动确立的基本原则”、“日内瓦公约”及日内瓦公约“附加议定书”。

模块 `CnLaw.Semantics.Social.RedCrossSociety.Definitions`，命名空间 `CnLaw.Semantics.Social.RedCrossSociety.Definitions`。与既有 `RedCrossSociety` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第29条第1款（基本原则定义） | 指向1986年日内瓦国际红十字大会第二十五次会议通过的“国际红十字和红新月运动章程” ∧ 确立人道、公正、中立、独立、志愿服务、统一和普遍七项基本原则 → 第1款定义要求成立。 | `art29_fundamental_principles_iff`, `art29_fundamental_principles_negated_iff`, `art29_fundamental_principles_edges` |
| 第29条第2款（日内瓦公约定义） | 指向中国批准的1949年8月12日日内瓦四公约 ∧ 即所列四项公约 → 第2款定义要求成立。 | `art29_geneva_conventions_iff`, `art29_geneva_conventions_negated_iff`, `art29_geneva_conventions_edges` |
| 第29条第3款（附加议定书定义） | 指向中国加入的1977年6月8日订立的附加议定书 ∧ 即所列保护国际性与非国际性武装冲突受难者两个附加议定书 → 第3款定义要求成立。 | `art29_additional_protocols_iff`, `art29_additional_protocols_negated_iff`, `art29_additional_protocols_edges` |

**未纳入本模块。** 会议文件指向、四项公约及两个附加议定书具体列举的认定，均由外部事实或有权解释核定。

**适用说明。** 分款建模。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Social.RedCrossSociety.Definitions`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/RedCrossSociety/Definitions.lean --check-downstream`（生成 18 个候选：18 有效、0 无效；拦截 18/18，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_06_009/articles/第029条.md`；全国覆盖登记见 [`data/semantic_coverage/red-cross-definitions.json`](../../../data/semantic_coverage/red-cross-definitions.json)。
