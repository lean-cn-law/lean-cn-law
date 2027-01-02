## 《献血法》第二十三条：卫生行政部门及其工作人员玩忽职守的责任

《中华人民共和国献血法》（cn_04_032，1997-12-29 通过，1998-10-01 施行）第二十三条：卫生行政部门及其工作人员在献血、用血的监督管理工作中，玩忽职守，造成严重后果，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，依法给予行政处分。

模块 `CnLaw.Semantics.Administrative.BloodDonation.SupervisionDerelictionLiability`，命名空间 `CnLaw.Semantics.Administrative.BloodDonation.SupervisionDerelictionLiability`。与既有 `BloodDonation` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第23条刑事责任 | 卫生行政部门及其工作人员 ∧ 玩忽职守 ∧ 造成严重后果 ∧ 构成犯罪 ∧ 依法追究刑事责任 → 刑事责任要求成立。 | `art23_dereliction_criminal_iff`, `art23_dereliction_criminal_negated_iff`, `art23_dereliction_criminal_edges` |
| 第23条行政处分 | 卫生行政部门及其工作人员 ∧ 玩忽职守 ∧ 造成严重后果 ∧ 尚不构成犯罪 ∧ 依法给予行政处分 → 行政处分要求成立。 | `art23_dereliction_administrative_iff`, `art23_dereliction_administrative_negated_iff`, `art23_dereliction_administrative_edges` |

**未纳入本模块。** 主体身份、玩忽职守、严重后果、构成犯罪与行政处分的具体认定，均由外部事实或有权解释核定。

**适用说明。** 分句建模，共用第23条完整引文。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.BloodDonation.SupervisionDerelictionLiability`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/BloodDonation/SupervisionDerelictionLiability.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_032/articles/第023条.md`；全国覆盖登记见 [`data/semantic_coverage/blood-donation-supervision-dereliction.json`](../../../data/semantic_coverage/blood-donation-supervision-dereliction.json)。
