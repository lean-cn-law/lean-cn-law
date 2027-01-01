## 《专利法》第五十一条：开放许可的实施、年费减免与许可类型限制

《中华人民共和国专利法》（cn_03_003，2020-10-17 修正，2021-06-01 施行）第五十一条分三款规定开放许可使用的通知缴费与获得许可、年费减免以及普通许可协商与独占、排他许可限制。

模块 `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentOpenLicenseImplementation`，命名空间 `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentOpenLicenseImplementation`。与既有 `PatentOpenLicense`、`PatentOpenLicenseDeclarations` 等模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第51条第1款 | 有意愿实施开放许可专利时，须书面通知 ∧ 按公告方式标准支付许可费 ∧ 获得实施许可；无意愿视为未触发。 | `art51_paragraph1_iff`, `art51_paragraph1_negated_iff`, `art51_paragraph1_edges` |
| 第51条第2款 | 开放许可实施期间，对专利权人缴纳年费相应给予减免；非实施期间视为未触发。 | `art51_paragraph2_iff`, `art51_paragraph2_negated_iff`, `art51_paragraph2_edges` |
| 第51条第3款 | 可协商给予普通许可 ∧ 不得给予独占许可 ∧ 不得给予排他许可 → 第3款要求成立。 | `art51_paragraph3_iff`, `art51_paragraph3_negated_iff`, `art51_paragraph3_edges` |

**未纳入本模块。** 意向、书面通知、许可费支付、年费减免及许可类型的具体认定，由外部事实或有权解释核定。

**适用说明。** 第1、2款为条件规范 `condition.not.or consequence`，第3款为强克莱尼合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentOpenLicenseImplementation`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentOpenLicenseImplementation.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_03_003/articles/第051条.md`；全国覆盖登记见 [`data/semantic_coverage/patent-open-license-implementation.json`](../../../data/semantic_coverage/patent-open-license-implementation.json)。
