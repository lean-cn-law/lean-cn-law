## 《社区矫正法》第三十条：失去联系的查找、配合协助与后续处理

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：社区矫正对象失去联系的，社区矫正机构应当立即组织查找，公安机关等有关单位和人员应当予以配合协助。查找到社区矫正对象后，应当区别情形依法作出处理。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.LostContact`，命名空间 `CnLaw.Semantics.CommunityCorrections.LostContact`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第30条第一句（组织查找） | 社区矫正对象失去联系 ∧ 立即组织查找 → 第30条第一句组织查找要求成立。 | `art30_search_iff`, `art30_search_negated_iff`, `art30_search_edges` |
| 第30条第一句（配合协助） | 社区矫正对象失去联系 ∧ 公安机关等有关单位和人员予以配合协助 → 第30条第一句配合协助要求成立。 | `art30_cooperation_iff`, `art30_cooperation_negated_iff`, `art30_cooperation_edges` |
| 第30条第二句（查找后处理） | 查找到社区矫正对象 ∧ 区别情形依法作出处理 → 第30条第二句要求成立。 | `art30_handling_after_finding_iff`, `art30_handling_after_finding_negated_iff`, `art30_handling_after_finding_edges` |

**未纳入本模块。** “失去联系”“立即组织查找”“公安机关等有关单位和人员”“区别情形依法作出处理”的认定，均由外部规范或事实核定。

**适用说明。** 第30条三组规则均为二要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.LostContact`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.LostContact.lean --check-downstream`（生成 18 个候选：18 有效、0 无效；拦截 18/18，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第030条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-lost-contact.json`](../../../data/semantic_coverage/community-corrections-lost-contact.json)。
