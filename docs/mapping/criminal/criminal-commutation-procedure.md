## 《刑法》第七十九条：减刑程序

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第七十九条：对于犯罪分子的减刑，由执行机关向中级以上人民法院提出减刑建议书。人民法院应当组成合议庭进行审理，对确有悔改或者立功事实的，裁定予以减刑。非经法定程序不得减刑。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.CommutationProcedureCrime` · 命名空间 `CnLaw.Semantics.CriminalCommutationProcedure`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第79条（减刑建议、合议庭审理与裁定） | 执行机关向中级以上人民法院提出减刑建议书 ∧ 人民法院组成合议庭进行审理 ∧ 确有悔改或者立功事实 → 应当裁定予以减刑。 | `art79_commutation_procedure_iff`, `art79_commutation_procedure_negated_iff`, `art79_commutation_procedure_edges` |
| 第79条（非经法定程序不得减刑） | 经法定程序 → 减刑的法定程序要件成立；未经法定程序的不成立。 | `art79_legal_procedure_requirement_iff`, `art79_legal_procedure_requirement_negated_iff`, `art79_legal_procedure_requirement_edges` |

**未纳入本模块。** “执行机关”“中级以上人民法院”“确有悔改或者立功事实”“法定程序”的认定，第78条减刑条件与限度，均由外部规范或事实核定。

**适用说明。** 第79条减刑程序要件为三要件合取；法定程序要求为单要件适用条件。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.CommutationProcedureCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/CommutationProcedureCrime.lean --check-downstream`（生成 12 个候选：12 有效、0 无效；拦截 12/12，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第079条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-commutation-procedure.json`](../../../data/semantic_coverage/criminal-commutation-procedure.json)。
