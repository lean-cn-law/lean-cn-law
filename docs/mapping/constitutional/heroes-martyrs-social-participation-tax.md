## 《英雄烈士保护法》第二十条：社会力量参与英雄烈士保护与捐赠税收优惠

《中华人民共和国英雄烈士保护法》（cn_02_045，2018-04-27 通过，2018-05-01 施行）第二十条规定国家鼓励支持自然人、法人和非法人组织以公益活动方式参与英雄烈士保护，捐赠财产用于英雄烈士保护的依法享受税收优惠。

模块 `CnLaw.Semantics.Constitutional.HeroesMartyrs.SocialParticipationAndTaxPreference`，命名空间 `CnLaw.Semantics.Constitutional.HeroesMartyrs.SocialParticipationAndTaxPreference`。与既有 `HeroesMartyrs` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第20条第1款（社会参与） | 鼓励支持公益活动方式参与 ∧ 参与英雄烈士保护工作 → 第1款要求成立。 | `art20_social_participation_iff`, `art20_social_participation_negated_iff`, `art20_social_participation_edges` |
| 第20条第2款（捐赠税收优惠） | 未捐赠用于保护 ∨ 依法享受税收优惠 → 第2款要求成立。 | `art20_donation_tax_preference_iff`, `art20_donation_tax_preference_negated_iff`, `art20_donation_tax_preference_edges` |

**未纳入本模块。** 公益活动方式、参与保护、捐赠及税收优惠的具体认定，均由外部事实或有权解释核定。

**适用说明。** 分款建模。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.SocialParticipationAndTaxPreference`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/SocialParticipationAndTaxPreference.lean --check-downstream`（生成 12 个候选：12 有效、0 无效；拦截 12/12，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_045/articles/第020条.md`；全国覆盖登记见 [`data/semantic_coverage/heroes-martyrs-social-participation-tax.json`](../../../data/semantic_coverage/heroes-martyrs-social-participation-tax.json)。
