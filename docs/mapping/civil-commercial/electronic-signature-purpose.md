## 《电子签名法》第一条：立法目的

《中华人民共和国电子签名法》（cn_03_019，2004-08-28 通过，2019-04-23 修正，原施行日期见第三十六条）第一条规定三项目的：规范电子签名行为、确立电子签名的法律效力、维护有关各方的合法权益。

模块 `CnLaw.Semantics.CivilCommercial.ElectronicSignature.Purpose`，命名空间 `CnLaw.Semantics.CivilCommercial.ElectronicSignature.Purpose`。与既有 `ElectronicSignature` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第1条（三项目的） | 规范行为 ∧ 确立法律效力 ∧ 维护合法权益 → 第1条目的要求成立。 | `art1_purpose_iff`, `art1_purpose_negated_iff`, `art1_purpose_edges` |

**未纳入本模块。** 三项目的的具体认定，均由外部事实或有权解释核定。

**适用说明。** 第1条为三项目的合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.Purpose`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/Purpose.lean --check-downstream`（生成 9 个候选：9 有效、0 无效；拦截 9/9，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_03_019/articles/第001条.md`；全国覆盖登记见 [`data/semantic_coverage/electronic-signature-purpose.json`](../../../data/semantic_coverage/electronic-signature-purpose.json)。
