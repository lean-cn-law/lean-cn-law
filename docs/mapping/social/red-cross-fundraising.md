## 《红十字会法》第十九条：依法募捐与慈善法衔接

《中华人民共和国红十字会法》（cn_06_009，2017-02-24 修订，2017-05-08 施行）第十九条：红十字会可以依法进行募捐活动。募捐活动应当符合《中华人民共和国慈善法》的有关规定。

模块 `CnLaw.Semantics.Social.RedCrossSociety.Fundraising`，命名空间 `CnLaw.Semantics.Social.RedCrossSociety.Fundraising`。与既有 `RedCrossSociety` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第19条第一句（依法募捐） | 红十字会进行募捐活动 ∧ 依法进行 → 第19条依法募捐要求成立。 | `art19_lawful_fundraising_iff`, `art19_lawful_fundraising_negated_iff`, `art19_lawful_fundraising_edges` |
| 第19条第二句（慈善法衔接） | 进行募捐活动 ∧ 符合《中华人民共和国慈善法》有关规定 → 第19条慈善法衔接要求成立。 | `art19_charity_law_compliance_iff`, `art19_charity_law_compliance_negated_iff`, `art19_charity_law_compliance_edges` |

**未纳入本模块。** 募捐活动、依法进行及符合慈善法规定的具体认定，均由外部事实或有权解释核定；“可以依法进行”为裁量性规范，由输入事实标明是否进行。

**适用说明。** 分句建模，共用第19条完整引文。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Social.RedCrossSociety.Fundraising`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/RedCrossSociety/Fundraising.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_06_009/articles/第019条.md`；全国覆盖登记见 [`data/semantic_coverage/red-cross-fundraising.json`](../../../data/semantic_coverage/red-cross-fundraising.json)。
