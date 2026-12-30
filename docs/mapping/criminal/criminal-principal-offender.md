## 《刑法》第二十六条：主犯与犯罪集团

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二十六条：组织、领导犯罪集团进行犯罪活动的或者在共同犯罪中起主要作用的，是主犯。三人以上为共同实施犯罪而组成的较为固定的犯罪组织，是犯罪集团。对组织、领导犯罪集团的首要分子，按照集团所犯的全部罪行处罚。对于第三款规定以外的主犯，应当按照其所参与的或者组织、指挥的全部犯罪处罚。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.PrincipalOffenderCrime` · 命名空间 `CnLaw.Semantics.CriminalPrincipalOffender`。与既有总则模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第26条第一款（主犯） | 组织、领导犯罪集团进行犯罪活动 ∨ 在共同犯罪中起主要作用 → 主犯成立。 | `art26_principal_iff`, `art26_principal_negated_iff`, `art26_principal_edges` |
| 第26条第二款（犯罪集团） | 成员三人以上 ∧ 为共同实施犯罪而组成 ∧ 较为固定的犯罪组织 → 犯罪集团成立。 | `art26_criminal_group_iff`, `art26_criminal_group_negated_iff`, `art26_criminal_group_edges` |
| 第26条第三、四款（处罚范围） | 组织、领导犯罪集团的首要分子 → 按照集团所犯的全部罪行处罚；第三款规定以外的主犯 → 按照其所参与的或者组织、指挥的全部犯罪处罚；两档互斥。 | `art26_punishment_scope_tiers_iff`, `art26_punishment_scope_tiers_negated_iff`, `art26_punishment_scope_tiers_exclusive`, `art26_punishment_scope_tiers_edges` |

**未纳入本模块。** “组织、领导犯罪集团”“在共同犯罪中起主要作用”“较为固定的犯罪组织”“全部罪行”的认定，第27条至第29条（从犯、胁从犯、教唆犯），数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第26条第一款主犯为二类择一（or）；第二款犯罪集团为三要件合取（成员人数数值化为 ≥3）；第三、四款处罚范围分两档（两档互斥）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PrincipalOffenderCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PrincipalOffenderCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第026条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-principal-offender.json`](../../../data/semantic_coverage/criminal-principal-offender.json)。
