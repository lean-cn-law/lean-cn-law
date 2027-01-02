## 《献血法》第十七条：对献血成绩显著单位与个人的奖励

《中华人民共和国献血法》（cn_04_032，1997-12-29 通过，1998-10-01 施行）第十七条：各级人民政府和红十字会对积极参加献血和在献血工作中做出显著成绩的单位和个人，给予奖励。

模块 `CnLaw.Semantics.Administrative.BloodDonation.RewardsForDonation`，命名空间 `CnLaw.Semantics.Administrative.BloodDonation.RewardsForDonation`。与既有 `BloodDonation` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第17条（奖励） | 属于积极参加献血或者做出显著成绩的单位和个人 ∧ 各级人民政府和红十字会给予奖励 → 第17条要求成立。 | `art17_rewards_for_donation_iff`, `art17_rewards_for_donation_negated_iff`, `art17_rewards_for_donation_edges` |

**未纳入本模块。** 奖励对象资格、显著成绩及奖励主体的具体认定，均由外部事实或有权解释核定。

**适用说明。** 第17条为两要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.BloodDonation.RewardsForDonation`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/BloodDonation/RewardsForDonation.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_032/articles/第017条.md`；全国覆盖登记见 [`data/semantic_coverage/blood-donation-rewards.json`](../../../data/semantic_coverage/blood-donation-rewards.json)。
