## 《外交特权与豁免条例》第二条：使馆外交人员国籍原则与同意、撤销

《中华人民共和国外交特权与豁免条例》（cn_02_011，1986-09-05 通过并施行）第二条规定使馆外交人员原则上应具有派遣国国籍，委派中国或第三国国籍人员须征得中国主管机关同意，中国主管机关可随时撤销同意。

模块 `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.DiplomaticPersonnelNationality`，命名空间 `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.DiplomaticPersonnelNationality`。与既有 `DiplomaticPrivileges` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第2条第一句（国籍原则） | 使馆外交人员原则上具有派遣国国籍 → 国籍原则要求成立。 | `art2_nationality_principle_iff`, `art2_nationality_principle_negated_iff`, `art2_nationality_principle_edges` |
| 第2条第二句（同意要求） | 委派中国或者第三国国籍人员 ∧ 征得中国主管机关同意 → 同意要求成立。 | `art2_third_state_national_consent_iff`, `art2_third_state_national_consent_negated_iff`, `art2_third_state_national_consent_edges` |
| 第2条第三句（撤销权） | 中国主管机关可以随时撤销此项同意 → 撤销权要求成立。 | `art2_revocation_of_consent_iff`, `art2_revocation_of_consent_negated_iff`, `art2_revocation_of_consent_edges` |

**未纳入本模块。** 国籍归属、委派行为、同意及撤销的具体认定，均由外部事实或有权解释核定；“可以撤销”为裁量性规范，由输入事实标明是否撤销。

**适用说明。** 分句建模，共用第2条完整引文。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.DiplomaticPersonnelNationality`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/DiplomaticPersonnelNationality.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_011/articles/第002条.md`；全国覆盖登记见 [`data/semantic_coverage/diplomatic-privileges-personnel-nationality.json`](../../../data/semantic_coverage/diplomatic-privileges-personnel-nationality.json)。
