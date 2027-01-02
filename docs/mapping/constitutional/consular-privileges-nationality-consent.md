## 《领事特权与豁免条例》第二条：领事官员国籍与任命同意

《中华人民共和国领事特权与豁免条例》（cn_02_019，1990-10-30 通过并施行）第二条规定领事官员应当具有派遣国国籍；委派具有中国或第三国国籍的人或派遣国在中国永久居留的人须征得中国主管机关同意；中国主管机关可以随时撤销同意。

模块 `CnLaw.Semantics.Constitutional.ConsularPrivileges.NationalityAndConsent`，命名空间 `CnLaw.Semantics.Constitutional.ConsularPrivileges.NationalityAndConsent`。与既有 `ConsularPrivileges` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第2条第一句（国籍要求） | 领事官员具有派遣国国籍 → 要求成立。 | `art2_nationality_iff`, `art2_nationality_negated_iff`, `art2_nationality_edges` |
| 第2条第二句（同意要求） | 不属于特定国籍或永居情形 ∨ 已征得中国主管机关同意 → 要求成立；属该情形未征得同意的不成立。 | `art2_consent_iff`, `art2_consent_negated_iff`, `art2_consent_edges` |
| 第2条第三句（撤销权） | 中国主管机关可以随时撤销同意 → 要求成立。 | `art2_revocation_iff`, `art2_revocation_negated_iff`, `art2_revocation_edges` |

**未纳入本模块。** 国籍、永久居留、中国主管机关同意及撤销的具体认定，均由外部事实或有权解释核定；“可以”为裁量性规范。

**适用说明。** 分句建模，共用第2条完整引文。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.NationalityAndConsent`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/NationalityAndConsent.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_019/articles/第002条.md`；全国覆盖登记见 [`data/semantic_coverage/consular-privileges-nationality-consent.json`](../../../data/semantic_coverage/consular-privileges-nationality-consent.json)。
