## 《刑法》第三十七条：免予刑事处罚

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三十七条：对于犯罪情节轻微不需要判处刑罚的，可以免予刑事处罚，但是可以根据案件的不同情况，予以训诫或者责令具结悔过、赔礼道歉、赔偿损失，或者由主管部门予以行政处罚或者行政处分。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.ExemptionFromPunishmentCrime` · 命名空间 `CnLaw.Semantics.CriminalExemptionFromPunishment`。与既有总则模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第37条（免予刑事处罚） | 犯罪情节轻微 ∧ 不需要判处刑罚 → 可以免予刑事处罚。 | `art37_exemption_iff`, `art37_exemption_negated_iff`, `art37_exemption_edges` |

**未纳入本模块。** “犯罪情节轻微”“不需要判处刑罚”的认定，“可以”的裁量，训诫、责令具结悔过、赔礼道歉、赔偿损失或者由主管部门予以行政处罚或者行政处分等非刑罚处置措施，均由外部规范或事实核定。

**适用说明。** 第37条“可以免予刑事处罚”要件为二要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**缺陷台账线索说明。** `--lookup` 提示的 2 条线索分别涉及公司法第三十七条第二款与防沙治沙法第三十七条第一款，并非刑法第37条自身的冲突模型，本模型未予以抹除。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ExemptionFromPunishmentCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ExemptionFromPunishmentCrime.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第037条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-exemption-from-punishment.json`](../../../data/semantic_coverage/criminal-exemption-from-punishment.json)。
