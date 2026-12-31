## 《社区矫正法》第六十三条：施行日期

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：本法自2020年7月1日起施行。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.EffectiveDate`，命名空间 `CnLaw.Semantics.CommunityCorrections.EffectiveDate`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第63条（施行日期） | 有效公历日期不早于 2020-07-01 → 施行日起成立；早于 → 否定；无效日期 → 未决。边界：2020-06-30 否定、2020-07-01 成立、2020-02-30 未决。 | `art63_effective_on_date_established_iff`, `art63_effective_on_date_negated_iff`, `art63_effective_date_boundary` |

**未纳入本模块。** “2020年7月1日”的公历日期校验由 `Ymd` 模型给出；过渡适用与历史案件溯及力另核。本模型不构成统一登记的 `TemporalValidity.Directive`。

**适用说明。** 第63条使用 `Ymd` 公历日期边界模型（生效日 2020-07-01，含当日）。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），无效日期保持未决。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.EffectiveDate`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.EffectiveDate.lean --check-downstream`（生成 9 个候选：9 有效、0 无效；拦截 9/9，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第063条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-effective-date.json`](../../../data/semantic_coverage/community-corrections-effective-date.json)。
