## 《刑法》第二百八十九条：聚众“打砸抢”的定罪处罚

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百八十九条：聚众“打砸抢”，致人伤残、死亡的，依照本法第二百三十四条、第二百三十二条的规定定罪处罚。毁坏或者抢走公私财物的，除判令退赔外，对首要分子，依照本法第二百六十三条的规定定罪处罚。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.SmashingAndLootingCrime` · 命名空间 `CnLaw.Semantics.CriminalSmashingAndLooting`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第289条第一句（致人伤残、死亡） | 聚众“打砸抢” ∧ 致人伤残、死亡 → 依照第234条、第232条的规定定罪处罚。 | `art289_injury_referral_iff`, `art289_injury_referral_negated_iff`, `art289_injury_referral_edges` |
| 第289条第二句（毁坏或者抢走公私财物） | 聚众“打砸抢” ∧ 毁坏或者抢走公私财物 ∧ 首要分子 → 除判令退赔外，依照第263条的规定定罪处罚。 | `art289_property_referral_iff`, `art289_property_referral_negated_iff`, `art289_property_referral_edges` |

**未纳入本模块。** “聚众‘打砸抢’”“致人伤残、死亡”“毁坏或者抢走公私财物”“首要分子”的认定，第234条、第232条、第263条的构成要件与量刑，均由外部规范或事实核定。

**适用说明。** 第289条第一句为二要件合取，转致第234条、第232条；第二句为三要件合取，转致第263条。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SmashingAndLootingCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/SmashingAndLootingCrime.lean --check-downstream`（生成 16 个候选：16 有效、0 无效；拦截 16/16，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第289条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-smashing-and-looting.json`](../../../data/semantic_coverage/criminal-smashing-and-looting.json)。
