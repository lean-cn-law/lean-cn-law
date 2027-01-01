## 《英雄烈士保护法》第二十一条：英雄烈士抚恤优待制度与定期走访慰问

《中华人民共和国英雄烈士保护法》（cn_02_045，2018-04-27 通过，2018-05-01 施行）第二十一条规定抚恤优待制度、遗属在教育就业养老住房医疗等方面优待及水平适应提高，以及有关部门和地方人民政府定期走访慰问。

模块 `CnLaw.Semantics.Constitutional.HeroesMartyrs.PensionAndPreferentialTreatment`，命名空间 `CnLaw.Semantics.Constitutional.HeroesMartyrs.PensionAndPreferentialTreatment`。与既有 `HeroesMartyrs` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第21条第1款（抚恤优待） | 实行制度 ∧ 遗属享受教育就业养老住房医疗等优待 ∧ 水平适应逐步提高 → 第1款要求成立。 | `art21_pension_and_preference_iff`, `art21_pension_and_preference_negated_iff`, `art21_pension_and_preference_edges` |
| 第21条第2款（走访慰问） | 关心生活情况 ∧ 每年定期走访慰问 → 第2款要求成立。 | `art21_care_and_visits_iff`, `art21_care_and_visits_negated_iff`, `art21_care_and_visits_edges` |

**未纳入本模块。** 抚恤优待制度、遗属各类优待、水平适应提高及走访慰问的具体认定，均由外部事实或有权解释核定。

**适用说明。** 分款建模。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.PensionAndPreferentialTreatment`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/PensionAndPreferentialTreatment.lean --check-downstream`（生成 16 个候选：16 有效、0 无效；拦截 16/16，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_045/articles/第021条.md`；全国覆盖登记见 [`data/semantic_coverage/heroes-martyrs-pension-preference.json`](../../../data/semantic_coverage/heroes-martyrs-pension-preference.json)。
