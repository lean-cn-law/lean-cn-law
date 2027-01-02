## 《刑法》第三十三条：主刑的种类

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三十三条：主刑的种类如下：（一）管制；（二）拘役；（三）有期徒刑；（四）无期徒刑；（五）死刑。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.PrincipalPunishmentsCrime` · 命名空间 `CnLaw.Semantics.CriminalPrincipalPunishments`。与既有总则模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第33条（主刑种类） | 属于管制、拘役、有期徒刑、无期徒刑、死刑之一的 → 属于主刑。 | `art33_principal_punishments_iff`, `art33_principal_punishments_negated_iff`, `art33_principal_punishments_edges` |

**未纳入本模块。** “管制”“拘役”“有期徒刑”“无期徒刑”“死刑”的认定，各主刑的期限、执行与适用条件，均由外部规范或事实核定。

**适用说明。** 第33条主刑为五种种类择一（or）。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PrincipalPunishmentsCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PrincipalPunishmentsCrime.lean --check-downstream`（生成 18 个候选：18 有效、0 无效；拦截 18/18，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第033条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-principal-punishments.json`](../../../data/semantic_coverage/criminal-principal-punishments.json)。
