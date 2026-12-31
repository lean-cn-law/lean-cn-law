## 《刑法》第二百一十一条：单位犯本节之罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百一十一条：单位犯本节第二百零一条、第二百零三条、第二百零四条、第二百零七条、第二百零八条、第二百零九条规定之罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照各该条的规定处罚。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.UnitTaxCrimesCrime` · 命名空间 `CnLaw.Semantics.CriminalUnitTaxCrimes`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第211条（单位犯本节之罪） | 单位 ∧ 犯本节第201、203、204、207、208、209条规定之罪之一 → 对单位判处罚金，并对直接负责的主管人员和其他直接责任人员依照各该条的规定处罚。 | `art211_unit_crimes_iff`, `art211_unit_crimes_negated_iff`, `art211_unit_crimes_edges` |

**未纳入本模块。** “单位”“本节第201、203、204、207、208、209条规定之罪”“直接负责的主管人员和其他直接责任人员”的认定，各该条的构成要件与法定刑，均由外部规范或事实核定。

**适用说明。** 第211条单位犯本节之罪要件为二要件合取（所列各条已聚合为“本节所列之罪”要件）。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.UnitTaxCrimesCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/UnitTaxCrimesCrime.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第211条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-unit-tax-crimes.json`](../../../data/semantic_coverage/criminal-unit-tax-crimes.json)。
