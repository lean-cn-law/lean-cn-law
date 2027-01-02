## 《体育法》第六十三条：中国奥林匹克委员会

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第六十三条：中国奥林匹克委员会是以发展体育和推动奥林匹克运动为主要任务的体育组织，代表中国参与国际奥林匹克事务。

模块 `CnLaw.Semantics.Administrative.Sports.ChineseOlympicCommittee`，命名空间 `CnLaw.Semantics.Administrative.Sports.ChineseOlympicCommittee`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第63条（中国奥委会） | 以发展体育和推动奥林匹克运动为主要任务的体育组织 ∧ 代表中国参与国际奥林匹克事务 → 第63条要求成立。 | `art63_chinese_olympic_committee_iff`, `art63_chinese_olympic_committee_negated_iff`, `art63_chinese_olympic_committee_edges` |

**未纳入本模块。** 组织主要任务与代表参与国际奥林匹克事务的具体认定，均由外部规范或事实核定。

**适用说明。** 第63条为两要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.ChineseOlympicCommittee`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.ChineseOlympicCommittee.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第063条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-chinese-olympic-committee.json`](../../../data/semantic_coverage/sports-chinese-olympic-committee.json)。
