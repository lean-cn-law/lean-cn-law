## 《体育法》第七十八条：社会力量发展体育事业与捐赠赞助

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第七十八条：国家鼓励社会力量发展体育事业，鼓励对体育事业的捐赠和赞助，保障参与主体的合法权益。通过捐赠财产等方式支持体育事业发展的，依法享受税收优惠等政策。

模块 `CnLaw.Semantics.Administrative.Sports.SocialForcesDonations`，命名空间 `CnLaw.Semantics.Administrative.Sports.SocialForcesDonations`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第78条第1款 | 鼓励社会力量发展体育事业 ∧ 鼓励捐赠赞助 ∧ 保障参与主体合法权益 → 第78条要求成立。 | `art78_social_forces_donations_iff`, `art78_social_forces_donations_negated_iff`, `art78_social_forces_donations_edges` |
| 第78条第2款（supporting） | 通过捐赠财产等方式支持体育事业发展依法享受税收优惠等政策；条号款号由定理固定。 | `art78_social_forces_donations_iff`, `art78_supporting_provision` |

**未纳入本模块。** 社会力量、捐赠赞助、权益保障与税收优惠的具体认定，均由外部规范或事实核定；“等”为开放式列举。

**适用说明。** 第78条为四要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.SocialForcesDonations`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SocialForcesDonations.lean --check-downstream`（生成 16 个候选：16 有效、0 无效；拦截 16/16，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第078条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-social-forces-donations.json`](../../../data/semantic_coverage/sports-social-forces-donations.json)。
