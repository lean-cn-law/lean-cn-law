## 《献血法》第十二条：临床用血包装、储存、运输的卫生标准

《中华人民共和国献血法》（cn_04_032，1997-12-29 通过，1998-10-01 施行）第十二条：临床用血的包装、储存、运输，必须符合国家规定的卫生标准和要求。

模块 `CnLaw.Semantics.Administrative.BloodDonation.ClinicalBloodHygieneStandards`，命名空间 `CnLaw.Semantics.Administrative.BloodDonation.ClinicalBloodHygieneStandards`。与既有 `BloodDonation` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第12条（包装储存运输卫生标准） | 包装 ∧ 储存 ∧ 运输均符合国家规定的卫生标准和要求 → 第12条要求成立。 | `art12_clinical_blood_hygiene_standards_iff`, `art12_clinical_blood_hygiene_standards_negated_iff`, `art12_clinical_blood_hygiene_standards_edges` |

**未纳入本模块。** 包装、储存、运输是否符合国家卫生标准与要求的具体认定，均由外部事实或有权解释核定。

**适用说明。** 第12条为三环节合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.BloodDonation.ClinicalBloodHygieneStandards`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/BloodDonation/ClinicalBloodHygieneStandards.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_032/articles/第012条.md`；全国覆盖登记见 [`data/semantic_coverage/blood-donation-clinical-hygiene-standards.json`](../../../data/semantic_coverage/blood-donation-clinical-hygiene-standards.json)。
