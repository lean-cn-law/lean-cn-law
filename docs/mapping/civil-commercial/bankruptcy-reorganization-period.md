## 《企业破产法》第七十二条：重整期间

《中华人民共和国企业破产法》（cn_03_020，2006-08-27 通过，2007-06-01 施行）第七十二条：自人民法院裁定债务人重整之日起至重整程序终止，为重整期间。

模块 `CnLaw.Semantics.CivilCommercial.Bankruptcy.ReorganizationPeriod`，命名空间 `CnLaw.Semantics.Bankruptcy.ReorganizationPeriod`。与既有 `Bankruptcy` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第72条（重整期间） | 自人民法院裁定债务人重整之日起至重整程序终止为重整期间 → 第72条要求成立。 | `art72_reorganization_period_iff`, `art72_reorganization_period_negated_iff`, `art72_reorganization_period_edges` |

**未纳入本模块。** 重整裁定日与程序终止日的具体认定，均由外部规范或事实核定。

**适用说明。** 第72条为单一要件。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.Bankruptcy.ReorganizationPeriod`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.CivilCommercial.Bankruptcy.ReorganizationPeriod.lean --check-downstream`（生成 2 个候选：2 有效、0 无效；拦截 2/2，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/enterprise_bankruptcy_law.md` 第七十二条；全国覆盖登记见 [`data/semantic_coverage/bankruptcy-reorganization-period.json`](../../../data/semantic_coverage/bankruptcy-reorganization-period.json)。
