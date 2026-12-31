## 《献血法》第二十一条：血站提供不符合标准血液的法律责任

《中华人民共和国献血法》（cn_04_032，1997-12-29 通过，1998-10-01 施行）第二十一条规定血站违反本法向医疗机构提供不符合国家标准血液的行政责令改正、情节严重时的限期整顿与行政处分及构成犯罪时的刑事责任。

模块 `CnLaw.Semantics.Administrative.BloodDonation.BloodStationLiability`，命名空间 `CnLaw.Semantics.Administrative.BloodDonation.BloodStationLiability`。与既有 `BloodDonation` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第21条一般责任（责令改正） | 血站违法 ∧ 向医疗机构提供不符合国家标准血液 ∧ 县级以上卫生行政部门责令改正 → 一般责任要求成立。 | `art21_correction_order_iff`, `art21_correction_order_negated_iff`, `art21_correction_order_edges` |
| 第21条情节严重责任（整顿与处分） | 上述违法提供行为 ∧ 情节严重造成传播或者有传播严重危险 ∧ 限期整顿 ∧ 对直接负责主管人员和其他直接责任人员依法给予行政处分 → 情节严重责任要求成立。 | `art21_serious_consequences_iff`, `art21_serious_consequences_negated_iff`, `art21_serious_consequences_edges` |
| 第21条刑事责任 | 上述违法提供行为 ∧ 情节严重 ∧ 构成犯罪 ∧ 依法追究刑事责任 → 刑事责任要求成立。 | `art21_criminal_liability_iff`, `art21_criminal_liability_negated_iff`, `art21_criminal_liability_edges` |

**未纳入本模块。** 违法行为、血液标准、情节严重、传播危险、行政处分与刑事责任的具体认定，均由外部事实或有权解释核定。

**适用说明。** 分句建模，共用第21条完整引文。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.BloodDonation.BloodStationLiability`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/BloodDonation/BloodStationLiability.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_032/articles/第021条.md`；全国覆盖登记见 [`data/semantic_coverage/blood-donation-station-liability.json`](../../../data/semantic_coverage/blood-donation-station-liability.json)。
