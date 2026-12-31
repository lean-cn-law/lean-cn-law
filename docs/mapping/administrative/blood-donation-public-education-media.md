## 《献血法》第五条：献血宣传教育与新闻媒介公益宣传

《中华人民共和国献血法》（cn_04_032，1997-12-29 通过，1998-10-01 施行）第五条分两款规定各级人民政府的献血宣传教育职责与新闻媒介的社会公益性宣传职责。

模块 `CnLaw.Semantics.Administrative.BloodDonation.PublicEducationAndMedia`，命名空间 `CnLaw.Semantics.Administrative.BloodDonation.PublicEducationAndMedia`。与既有 `BloodDonation` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第5条第1款（政府宣传教育） | 各级政府采取措施 ∧ 广泛宣传献血意义 ∧ 普及献血科学知识 ∧ 开展预防控制经血液途径传播疾病教育 → 第1款要求成立。 | `art5_public_education_iff`, `art5_public_education_negated_iff`, `art5_public_education_edges` |
| 第5条第2款（新闻媒介公益宣传） | 新闻媒介 ∧ 开展献血社会公益性宣传 → 第2款要求成立。 | `art5_media_publicity_iff`, `art5_media_publicity_negated_iff`, `art5_media_publicity_edges` |

**未纳入本模块。** 政府措施、宣传与教育内容及新闻媒介公益宣传的具体认定，均由外部事实或有权解释核定。

**适用说明。** 分款建模。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.BloodDonation.PublicEducationAndMedia`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/BloodDonation/PublicEducationAndMedia.lean --check-downstream`（生成 20 个候选：20 有效、0 无效；拦截 20/20，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_032/articles/第005条.md`；全国覆盖登记见 [`data/semantic_coverage/blood-donation-public-education-media.json`](../../../data/semantic_coverage/blood-donation-public-education-media.json)。
