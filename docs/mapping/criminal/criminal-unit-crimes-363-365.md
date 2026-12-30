## 《刑法》第三百六十六条：本节单位犯罪的处罚

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百六十六条：单位犯本节第三百六十三条、第三百六十四条、第三百六十五条规定之罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照各该条的规定处罚。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.UnitCrimesSection363To365` · 命名空间 `CnLaw.Semantics.CriminalUnitCrimesSection363To365`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第366条对第363条之罪（单位犯罪） | 单位 ∧ 犯第363条规定之罪 → 对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照第363条的规定处罚。 | `art366_unit_crime_363_iff`, `art366_unit_crime_363_negated_iff`, `art366_unit_crime_363_edges` |
| 第366条对第364条之罪（单位犯罪） | 单位 ∧ 犯第364条规定之罪 → 对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照第364条的规定处罚。 | `art366_unit_crime_364_iff`, `art366_unit_crime_364_negated_iff`, `art366_unit_crime_364_edges` |
| 第366条对第365条之罪（单位犯罪） | 单位 ∧ 犯第365条规定之罪 → 对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照第365条的规定处罚。 | `art366_unit_crime_365_iff`, `art366_unit_crime_365_negated_iff`, `art366_unit_crime_365_edges` |

**未纳入本模块。** 第363条、第364条、第365条各自的构成要件与法定刑不在本模块重复建模；“单位”“直接负责的主管人员和其他直接责任人员”的认定与罚金数额由外部规范或事实核定。

**适用说明。** 第366条为本节（制作、贩卖、传播淫秽物品罪）单位犯罪的处罚规定：对第363条、第364条、第365条之罪分别适用，对单位判处罚金并对直接责任人员依照各该条的规定处罚。三个模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.UnitCrimesSection363To365`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/UnitCrimesSection363To365.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第366条.md`、`第363条.md`、`第364条.md`、`第365条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-unit-crimes-363-365.json`](../../../data/semantic_coverage/criminal-unit-crimes-363-365.json)。
