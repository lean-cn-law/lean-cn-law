## 《企业破产法》第六十四条：债权人会议决议通过、撤销请求与约束力

《中华人民共和国企业破产法》（cn_03_020，2006-08-27 通过，2007-06-01 施行）第六十四条：债权人会议的决议，由出席会议的有表决权的债权人过半数通过，并且其所代表的债权额占无财产担保债权总额的二分之一以上。但是，本法另有规定的除外。债权人认为债权人会议的决议违反法律规定，损害其利益的，可以自债权人会议作出决议之日起十五日内，请求人民法院裁定撤销该决议，责令债权人会议依法重新作出决议。债权人会议的决议，对于全体债权人均有约束力。

模块 `CnLaw.Semantics.CivilCommercial.Bankruptcy.CreditorsMeetingResolutionEffects`，命名空间 `CnLaw.Semantics.Bankruptcy.CreditorsMeetingResolutionEffects`。与既有 `Bankruptcy` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第64条第1款 | 出席有表决权债权人过半数通过 ∧ 所代表债权额占无财产担保债权总额二分之一以上 → 第64条第1款要求成立。 | `art64_resolution_adoption_iff`, `art64_resolution_adoption_negated_iff`, `art64_resolution_adoption_edges` |
| 第64条第2款 | 认为决议违法损害利益 ∧ 十五日内请求撤销 ∧ 法院裁定撤销并责令重新决议 → 第64条第2款要求成立。 | `art64_resolution_revocation_iff`, `art64_resolution_revocation_negated_iff`, `art64_resolution_revocation_edges` |
| 第64条第3款 | 债权人会议决议对全体债权人均有约束力 → 第64条第3款要求成立。 | `art64_binding_effect_iff`, `art64_binding_effect_negated_iff`, `art64_binding_effect_edges` |

**未纳入本模块。** 过半数、债权额比例、违法损害主张、十五日期限、撤销重新决议及约束力的具体认定，均由外部规范或事实核定；“本法另有规定的除外”例外不在本模型。

**适用说明。** 第64条分三款核验；主模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.Bankruptcy.CreditorsMeetingResolutionEffects`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.CivilCommercial.Bankruptcy.CreditorsMeetingResolutionEffects.lean --check-downstream`（生成 18 个候选：18 有效、0 无效；拦截 18/18，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/enterprise_bankruptcy_law.md` 第六十四条；全国覆盖登记见 [`data/semantic_coverage/bankruptcy-creditors-resolution-effects.json`](../../../data/semantic_coverage/bankruptcy-creditors-resolution-effects.json)。
