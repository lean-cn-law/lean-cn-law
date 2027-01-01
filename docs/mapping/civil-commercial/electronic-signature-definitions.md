## 《电子签名法》第二条：电子签名与数据电文的定义

《中华人民共和国电子签名法》（cn_03_019，2004-08-28 通过，2019-04-23 修正）第二条界定电子签名与数据电文。

模块 `CnLaw.Semantics.CivilCommercial.ElectronicSignature.Definitions`，命名空间 `CnLaw.Semantics.CivilCommercial.ElectronicSignature.Definitions`。与既有 `ElectronicSignature` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第2条第1款（电子签名定义） | 电子形式所含所附 ∧ 识别签名人身份 ∧ 表明认可内容 → 定义要求成立。 | `art2_electronic_signature_definition_iff`, `art2_electronic_signature_definition_negated_iff`, `art2_electronic_signature_definition_edges` |
| 第2条第2款（数据电文定义） | 电子光学磁或类似手段生成发送接收储存的信息 → 定义要求成立。 | `art2_data_message_definition_iff`, `art2_data_message_definition_negated_iff`, `art2_data_message_definition_edges` |

**未纳入本模块。** 电子形式、识别身份、认可内容及生成手段的具体认定，均由外部事实或有权解释核定。

**适用说明。** 分款建模。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.Definitions`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/Definitions.lean --check-downstream`（生成 12 个候选：12 有效、0 无效；拦截 12/12，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_03_019/articles/第002条.md`；全国覆盖登记见 [`data/semantic_coverage/electronic-signature-definitions.json`](../../../data/semantic_coverage/electronic-signature-definitions.json)。
