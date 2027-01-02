## 《体育法》第八十四条：公共体育场地设施开放办法、优惠与补助

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第八十四条：公共体育场地设施管理单位应当公开向社会开放的办法，并对未成年人、老年人、残疾人等实行优惠。免费和低收费开放的体育场地设施，按照有关规定享受补助。

模块 `CnLaw.Semantics.Administrative.Sports.PublicVenueOpening`，命名空间 `CnLaw.Semantics.Administrative.Sports.PublicVenueOpening`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第84条第1款 | 公开向社会开放的办法 ∧ 对未成年人、老年人、残疾人等实行优惠 → 第84条要求成立。 | `art84_public_venue_opening_iff`, `art84_public_venue_opening_negated_iff`, `art84_public_venue_opening_edges` |
| 第84条第2款（supporting） | 免费和低收费开放的体育场地设施按照有关规定享受补助；条号款号由定理固定。 | `art84_public_venue_opening_iff`, `art84_supporting_provision` |

**未纳入本模块。** 开放办法、优惠对象与补助的具体认定，均由外部规范或事实核定；“等”为开放式列举。

**适用说明。** 第84条为三要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.PublicVenueOpening`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.PublicVenueOpening.lean --check-downstream`（生成 12 个候选：12 有效、0 无效；拦截 12/12，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第084条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-public-venue-opening.json`](../../../data/semantic_coverage/sports-public-venue-opening.json)。
