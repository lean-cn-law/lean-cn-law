## 《船舶吨税法》第二十一条：用语含义

《中华人民共和国船舶吨税法》（cn_05_051，2017-12-27 通过，2018-07-01 施行）第二十一条：本法及所附《吨税税目税率表》下列用语的含义：净吨位，是指由船籍国（地区）政府签发或者授权签发的船舶吨位证明书上标明的净吨位。非机动船舶，是指自身没有动力装置，依靠外力驱动的船舶。非机动驳船，是指在船舶登记机关登记为驳船的非机动船舶。捕捞、养殖渔船，是指在中华人民共和国渔业船舶管理部门登记为捕捞船或者养殖船的船舶。拖船，是指专门用于拖（推）动运输船舶的专业作业船舶。吨税执照期限，是指按照公历年、日计算的期间。

模块 `CnLaw.Semantics.Economic.TonnageTax.Definitions`，命名空间 `CnLaw.Semantics.Economic.TonnageTax.Definitions`。与既有 `TonnageTax` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第21条（用语含义） | 六项用语法定含义（净吨位、非机动船舶、非机动驳船、捕捞养殖渔船、拖船、吨税执照期限）均成立 → 第21条要求成立。 | `art21_definitions_iff`, `art21_definitions_negated_iff`, `art21_definitions_edges` |

**未纳入本模块。** 各项用语含义的具体认定，均由外部规范或事实核定。

**适用说明。** 第21条为六项定义合取校验。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Economic.TonnageTax.Definitions`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Economic.TonnageTax.Definitions.lean --check-downstream`（生成 22 个候选：22 有效、0 无效；拦截 22/22，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_051/articles/第021条.md`；全国覆盖登记见 [`data/semantic_coverage/tonnage-tax-definitions.json`](../../../data/semantic_coverage/tonnage-tax-definitions.json)。
