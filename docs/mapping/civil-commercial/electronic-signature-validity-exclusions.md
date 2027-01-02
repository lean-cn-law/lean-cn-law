## 《电子签名法》第三条：约定使用电子签名的法律效力与不适用文书

《中华人民共和国电子签名法》（cn_03_019，2004-08-28 通过，2019-04-23 修正）第三条规定当事人可以约定使用或不使用电子签名、数据电文；约定使用的文书不得仅因采用电子形式而否定法律效力；人身关系、停止公用事业服务及法律行政法规规定的其他情形不适用前款。

模块 `CnLaw.Semantics.CivilCommercial.ElectronicSignature.FormalValidityAndExclusions`，命名空间 `CnLaw.Semantics.CivilCommercial.ElectronicSignature.FormalValidityAndExclusions`。与既有 `ElectronicSignature` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第3条第1款（约定使用） | 当事人可以约定使用或不使用电子签名、数据电文 → 第1款要求成立。 | `art3_agreement_to_use_iff`, `art3_agreement_to_use_negated_iff`, `art3_agreement_to_use_edges` |
| 第3条第2款（不得仅因形式否定效力） | 未约定使用 ∨ 不因电子形式而仅因此否定法律效力 → 第2款要求成立。 | `art3_effect_not_denied_iff`, `art3_effect_not_denied_negated_iff`, `art3_effect_not_denied_edges` |
| 第3条第3款（排除文书） | 属于三项排除文书之一 → 前款规定不适用要求成立。 | `art3_exclusions_iff`, `art3_exclusions_negated_iff`, `art3_exclusions_edges` |

**未纳入本模块。** 约定使用、形式否定及三类排除文书的具体认定，均由外部事实或有权解释核定。

**适用说明。** 分款建模，第3款引文含完整列举项。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.FormalValidityAndExclusions`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/FormalValidityAndExclusions.lean --check-downstream`（生成 18 个候选：18 有效、0 无效；拦截 18/18，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_03_019/articles/第003条.md`；全国覆盖登记见 [`data/semantic_coverage/electronic-signature-validity-exclusions.json`](../../../data/semantic_coverage/electronic-signature-validity-exclusions.json)。
