## 《刑法》第十七条：刑事责任年龄

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第十七条：已满十六周岁的人犯罪，应当负刑事责任。已满十四周岁不满十六周岁的人，犯故意杀人、故意伤害致人重伤或者死亡、强奸、抢劫、贩卖毒品、放火、爆炸、投放危险物质罪的，应当负刑事责任。已满十二周岁不满十四周岁的人，犯故意杀人、故意伤害罪，致人死亡或者以特别残忍手段致人重伤造成严重残疾，情节恶劣，经最高人民检察院核准追诉的，应当负刑事责任。对依照前三款规定追究刑事责任的不满十八周岁的人，应当从轻或者减轻处罚。因不满十六周岁不予刑事处罚的，责令其父母或者其他监护人加以管教；在必要的时候，依法进行专门矫治教育。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.AgeOfCriminalResponsibilityCrime` · 命名空间 `CnLaw.Semantics.CriminalAgeOfCriminalResponsibility`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第17条第一款（已满十六周岁） | 犯罪 ∧ 已满十六周岁（16 ≤ 年龄） → 应当负刑事责任。 | `art17_para1_iff`, `art17_para1_negated_iff`, `art17_para1_edges` |
| 第17条第二款（已满十四不满十六） | 犯八类罪之一 ∧ 14 ≤ 年龄 < 16 → 应当负刑事责任。 | `art17_para2_iff`, `art17_para2_negated_iff`, `art17_para2_edges` |
| 第17条第三款（已满十二不满十四） | 犯故意杀人、故意伤害罪 ∧ 致人死亡或者以特别残忍手段致人重伤造成严重残疾 ∧ 情节恶劣 ∧ 经最高人民检察院核准追诉 ∧ 12 ≤ 年龄 < 14 → 应当负刑事责任。 | `art17_para3_iff`, `art17_para3_negated_iff`, `art17_para3_edges` |
| 第17条第四款（不满十八周岁） | 依照前三款规定追究刑事责任 ∧ 年龄 < 18 → 应当从轻或者减轻处罚。 | `art17_para4_iff`, `art17_para4_negated_iff`, `art17_para4_edges` |
| 第17条第五款（责令管教） | 不予刑事处罚 ∧ 年龄 < 16 → 责令其父母或者其他监护人加以管教。 | `art17_para5_discipline_order_iff`, `art17_para5_discipline_order_negated_iff`, `art17_para5_discipline_order_edges` |
| 第17条第五款（专门矫治教育） | 不予刑事处罚 ∧ 年龄 < 16 ∧ 在必要的时候 → 依法进行专门矫治教育。 | `art17_para5_special_correction_iff`, `art17_para5_special_correction_negated_iff`, `art17_para5_special_correction_edges` |

**未纳入本模块。** “故意杀人、故意伤害致人重伤或者死亡、强奸、抢劫、贩卖毒品、放火、爆炸、投放危险物质罪”“特别残忍手段”“严重残疾”“情节恶劣”“最高人民检察院核准追诉”“父母或者其他监护人”“必要的时候”的认定，均由外部规范或事实核定。

**适用说明。** 第17条按年龄区间（整数周岁）与条件合取核验各款法律后果：16 ≤ 年龄；14 ≤ 年龄 < 16；12 ≤ 年龄 < 14；年龄 < 18；年龄 < 16。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AgeOfCriminalResponsibilityCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.AgeOfCriminalResponsibilityCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第017条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-age-of-criminal-responsibility.json`](../../../data/semantic_coverage/criminal-age-of-criminal-responsibility.json)。
