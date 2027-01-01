## 《电子签名法》第三十二条：伪造、冒用、盗用他人电子签名的刑事责任与民事责任

《中华人民共和国电子签名法》（cn_03_019，2004-08-28 通过，2019-04-23 修正）第三十二条规定伪造、冒用、盗用他人电子签名构成犯罪的依法追究刑事责任，给他人造成损失的依法承担民事责任。

模块 `CnLaw.Semantics.CivilCommercial.ElectronicSignature.UnauthorizedSignatureUse`，命名空间 `CnLaw.Semantics.CivilCommercial.ElectronicSignature.UnauthorizedSignatureUse`。与既有 `ElectronicSignature` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第32条（三类行为） | 伪造、冒用、盗用他人电子签名任一成立 → 行为成立。 | `art32_unauthorized_use_iff`, `art32_unauthorized_use_negated_iff`, `art32_unauthorized_use_edges` |
| 第32条（刑事责任） | 未构成犯罪 ∨ 构成犯罪时依法追究刑事责任 → 刑责要求成立。 | `art32_criminal_liability_iff`, `art32_criminal_liability_negated_iff`, `art32_criminal_liability_edges` |
| 第32条（民事责任） | 未造成损失 ∨ 依法承担民事责任 → 民责要求成立。 | `art32_civil_liability_iff`, `art32_civil_liability_negated_iff`, `art32_civil_liability_edges` |

**未纳入本模块。** 三类行为、犯罪构成、损失及民事责任的具体认定，均由外部事实或有权解释核定。

**适用说明。** 分行为、刑事责任、民事责任建模。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.UnauthorizedSignatureUse`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/UnauthorizedSignatureUse.lean --check-downstream`（生成 22 个候选：22 有效、0 无效；拦截 22/22，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_03_019/articles/第032条.md`；全国覆盖登记见 [`data/semantic_coverage/electronic-signature-unauthorized-use.json`](../../../data/semantic_coverage/electronic-signature-unauthorized-use.json)。
