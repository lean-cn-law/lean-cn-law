## 《电子签名法》第三十五条：政务活动和其他社会活动中使用电子签名数据电文的具体办法

《中华人民共和国电子签名法》（cn_03_019，2004-08-28 通过，2019-04-23 修正）第三十五条规定国务院或者国务院规定的部门可以依据本法制定政务活动和其他社会活动中使用电子签名、数据电文的具体办法。

模块 `CnLaw.Semantics.CivilCommercial.ElectronicSignature.GovernmentElectronicSignatureMeasures`，命名空间 `CnLaw.Semantics.CivilCommercial.ElectronicSignature.GovernmentElectronicSignatureMeasures`。与既有 `ElectronicSignature` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第35条（政务及社会活动具体办法） | 国务院或规定部门依据本法制定具体办法 → 第35条要求成立。 | `art35_government_measures_iff`, `art35_government_measures_negated_iff`, `art35_government_measures_edges` |

**未纳入本模块。** 制定主体、具体办法内容的认定，均由外部事实或有权解释核定；“可以”为授权性规范。

**适用说明。** 第35条为单一要件。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.GovernmentElectronicSignatureMeasures`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/GovernmentElectronicSignatureMeasures.lean --check-downstream`（生成 2 个候选：2 有效、0 无效；拦截 2/2，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_03_019/articles/第035条.md`；全国覆盖登记见 [`data/semantic_coverage/electronic-signature-government-measures.json`](../../../data/semantic_coverage/electronic-signature-government-measures.json)。
