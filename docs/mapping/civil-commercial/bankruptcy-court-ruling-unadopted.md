## 《企业破产法》第六十五条：债权人会议未通过事项的法院裁定

《中华人民共和国企业破产法》（cn_03_020，2006-08-27 通过，2007-06-01 施行）第六十五条：本法第六十一条第一款第八项、第九项所列事项，经债权人会议表决未通过的，由人民法院裁定。本法第六十一条第一款第十项所列事项，经债权人会议二次表决仍未通过的，由人民法院裁定。对前两款规定的裁定，人民法院可以在债权人会议上宣布或者另行通知债权人。

模块 `CnLaw.Semantics.CivilCommercial.Bankruptcy.CourtRulingOnUnadoptedMatters`，命名空间 `CnLaw.Semantics.Bankruptcy.CourtRulingOnUnadoptedMatters`。与既有 `Bankruptcy` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第65条第1款 | 第61条第1款第八、九项事项表决未通过 ∧ 由人民法院裁定 → 第65条第1款要求成立。 | `art65_unadopted_items89_iff`, `art65_unadopted_items89_negated_iff`, `art65_unadopted_items89_edges` |
| 第65条第2款 | 第61条第1款第十项事项二次表决仍未通过 ∧ 由人民法院裁定 → 第65条第2款要求成立。 | `art65_unadopted_item10_iff`, `art65_unadopted_item10_negated_iff`, `art65_unadopted_item10_edges` |
| 第65条第3款 | 前两款裁定 ∧ 法院在债权人会议上宣布或者另行通知债权人 → 第65条第3款要求成立。 | `art65_ruling_notice_iff`, `art65_ruling_notice_negated_iff`, `art65_ruling_notice_edges` |

**未纳入本模块。** 相关事项范围、未通过/二次未通过、法院裁定及宣布或通知方式的具体认定，均由外部规范或事实核定。

**适用说明。** 第65条分三款核验，均为两要件合取。三处模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.Bankruptcy.CourtRulingOnUnadoptedMatters`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.CivilCommercial.Bankruptcy.CourtRulingOnUnadoptedMatters.lean --check-downstream`（生成 18 个候选：18 有效、0 无效；拦截 18/18，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/enterprise_bankruptcy_law.md` 第六十五条；全国覆盖登记见 [`data/semantic_coverage/bankruptcy-court-ruling-unadopted.json`](../../../data/semantic_coverage/bankruptcy-court-ruling-unadopted.json)。
