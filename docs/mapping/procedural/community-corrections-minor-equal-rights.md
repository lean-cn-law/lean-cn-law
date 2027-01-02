## 《社区矫正法》第五十七条：未成年对象复学、升学、就业平等权与反歧视

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：未成年社区矫正对象在复学、升学、就业等方面依法享有与其他未成年人同等的权利，任何单位和个人不得歧视。有歧视行为的，应当由教育、人力资源和社会保障等部门依法作出处理。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.MinorEqualRights`，命名空间 `CnLaw.Semantics.CommunityCorrections.MinorEqualRights`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第57条第一句（复学、升学、就业平等权） | 在复学、升学、就业等方面 ∧ 依法享有与其他未成年人同等的权利 ∧ 任何单位和个人不得歧视 → 第57条第一句要求成立。 | `art57_equal_rights_iff`, `art57_equal_rights_negated_iff`, `art57_equal_rights_edges` |
| 第57条第二句（歧视行为处理） | 有歧视行为 ∧ 由教育、人力资源和社会保障等部门依法作出处理 → 第57条第二句要求成立。 | `art57_discrimination_handling_iff`, `art57_discrimination_handling_negated_iff`, `art57_discrimination_handling_edges` |

**未纳入本模块。** “复学、升学、就业等方面”“同等的权利”“歧视行为”“教育、人力资源和社会保障等部门”的认定，均由外部规范或事实核定。

**适用说明。** 第57条第一句为三要件合取，第二句为二要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.MinorEqualRights`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.MinorEqualRights.lean --check-downstream`（生成 16 个候选：16 有效、0 无效；拦截 16/16，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第057条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-minor-equal-rights.json`](../../../data/semantic_coverage/community-corrections-minor-equal-rights.json)。
