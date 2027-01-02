## 《电子签名法》第二十五条：信息产业主管部门具体管理办法与监督管理

《中华人民共和国电子签名法》（cn_03_019，2004-08-28 通过，2019-04-23 修正）第二十五条规定国务院信息产业主管部门依照本法制定电子认证服务业具体管理办法，并对电子认证服务提供者依法实施监督管理。

模块 `CnLaw.Semantics.CivilCommercial.ElectronicSignature.SupervisionAndMeasures`，命名空间 `CnLaw.Semantics.CivilCommercial.ElectronicSignature.SupervisionAndMeasures`。与既有 `ElectronicSignature` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第25条（管理办法与监管） | 制定具体管理办法 ∧ 依法实施监督管理 → 第25条要求成立。 | `art25_supervision_and_measures_iff`, `art25_supervision_and_measures_negated_iff`, `art25_supervision_and_measures_edges` |

**未纳入本模块。** 具体管理办法及监督管理的具体认定，均由外部事实或有权解释核定。

**适用说明。** 第25条为两要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.SupervisionAndMeasures`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/SupervisionAndMeasures.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_03_019/articles/第025条.md`；全国覆盖登记见 [`data/semantic_coverage/electronic-signature-supervision-measures.json`](../../../data/semantic_coverage/electronic-signature-supervision-measures.json)。
