## 《刑法》第十六条：不可抗力与意外事件

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第十六条：行为在客观上虽然造成了损害结果，但是不是出于故意或者过失，而是由于不能抗拒或者不能预见的原因所引起的，不是犯罪。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.IrresistibleOrUnforeseeableCauseCrime` · 命名空间 `CnLaw.Semantics.CriminalIrresistibleOrUnforeseeableCause`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第16条（不可抗力与意外事件） | 行为在客观上造成了损害结果 ∧ 不是出于故意或者过失 ∧ 由于不能抗拒或者不能预见的原因所引起的 → 不是犯罪。 | `art16_no_crime_iff`, `art16_no_crime_negated_iff`, `art16_no_crime_edges` |

**未纳入本模块。** “不能抗拒”“不能预见”“故意或者过失”的认定，第14条故意犯罪与第15条过失犯罪的要件，均由外部规范或事实核定。

**适用说明。** 第16条不构成犯罪要件为三要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.IrresistibleOrUnforeseeableCauseCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.IrresistibleOrUnforeseeableCauseCrime.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第016条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-irresistible-or-unforeseeable-cause.json`](../../../data/semantic_coverage/criminal-irresistible-or-unforeseeable-cause.json)。
