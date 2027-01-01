## 《电子签名法》第三十四条：电子签名人、依赖方、认证证书、制作数据与验证数据的定义

《中华人民共和国电子签名法》（cn_03_019，2004-08-28 通过，2019-04-23 修正）第三十四条界定电子签名人、电子签名依赖方、电子签名认证证书、电子签名制作数据及电子签名验证数据五项用语。

模块 `CnLaw.Semantics.CivilCommercial.ElectronicSignature.Terms`，命名空间 `CnLaw.Semantics.CivilCommercial.ElectronicSignature.Terms`。与既有 `ElectronicSignature` 模块及另案第2条定义模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第34条（五项用语含义） | 五项用语含义均符合本条定义 → 第34条要求成立；任一项不符合的不成立。 | `art34_terms_iff`, `art34_terms_negated_iff`, `art34_terms_edges` |

**未纳入本模块。** 五项用语的具体认定，均由外部事实或有权解释核定。

**适用说明。** 第34条五项定义合取建模，引文含完整列举项。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.Terms`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/Terms.lean --check-downstream`（生成 18 个候选：18 有效、0 无效；拦截 18/18，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_03_019/articles/第034条.md`；全国覆盖登记见 [`data/semantic_coverage/electronic-signature-terms.json`](../../../data/semantic_coverage/electronic-signature-terms.json)。
