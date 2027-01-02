## 《电子签名法》第三十六条：施行日期

《中华人民共和国电子签名法》（cn_03_019，2004-08-28 通过，2019-04-23 修正，文本保留原施行日期条款）第三十六条：本法自2005年4月1日起施行。

模块 `CnLaw.Semantics.CivilCommercial.ElectronicSignature.Commencement`，命名空间 `CnLaw.Semantics.CivilCommercial.ElectronicSignature.Commencement`。与既有 `ElectronicSignature` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第36条（施行日期） | 施行日期为2005-04-01 ∧ 本法自2005年4月1日起施行 → 第36条要求成立。 | `art36_commencement_iff`, `art36_commencement_negated_iff`, `art36_commencement_edges` |

**未纳入本模块。** 施行日期与施行事实的具体认定，均由外部事实或有权解释核定；施行日期按条文原文（2005-04-01），本模块采用合并版源身份 cn_03_019/2019-04-23。

**适用说明。** 采用 `CnLaw.Kernel.TimePeriod.Ymd` 精确公历日期，非法日期失败关闭。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.Commencement`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/Commencement.lean --check-downstream`（生成 14 个候选：14 有效、0 无效；拦截 14/14，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_03_019/articles/第036条.md`；全国覆盖登记见 [`data/semantic_coverage/electronic-signature-commencement.json`](../../../data/semantic_coverage/electronic-signature-commencement.json)。
