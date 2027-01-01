## 《电子签名法》第八条：审查数据电文证据真实性应考虑的因素

《中华人民共和国电子签名法》（cn_03_019，2004-08-28 通过，2019-04-23 修正）第八条规定审查数据电文作为证据的真实性应考虑生成储存传递方法可靠性、内容完整性方法可靠性、鉴别发件人方法可靠性及其他相关因素。

模块 `CnLaw.Semantics.CivilCommercial.ElectronicSignature.AuthenticityFactors`，命名空间 `CnLaw.Semantics.CivilCommercial.ElectronicSignature.AuthenticityFactors`。与既有 `ElectronicSignature` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第8条（真实性因素） | 生成储存传递方法可靠 ∧ 内容完整性方法可靠 ∧ 鉴别发件人方法可靠 ∧ 其他相关因素 → 第8条要求成立。 | `art8_authenticity_factors_iff`, `art8_authenticity_factors_negated_iff`, `art8_authenticity_factors_edges` |

**未纳入本模块。** 各方法可靠性及其他相关因素的具体认定，均由外部事实或有权解释核定。

**适用说明。** 第8条为四项合取，引文含完整列举项。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.AuthenticityFactors`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/AuthenticityFactors.lean --check-downstream`（生成 14 个候选：14 有效、0 无效；拦截 14/14，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_03_019/articles/第008条.md`；全国覆盖登记见 [`data/semantic_coverage/electronic-signature-authenticity-factors.json`](../../../data/semantic_coverage/electronic-signature-authenticity-factors.json)。
