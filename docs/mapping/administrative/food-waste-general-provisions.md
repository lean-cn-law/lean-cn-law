## 《反食品浪费法》第一条至第六条：总则与职责（按章批次）

《中华人民共和国反食品浪费法》（cn_04_074，2021-04-29 通过并施行）第一条至第六条：立法目的与宪法依据、食品与食品浪费定义、节约反对浪费及原则倡导、各级政府职责与年度公布、国务院有关部门职责、机关等单位公务活动用餐规范与节俭义务。

模块 `CnLaw.Semantics.Administrative.FoodWaste.GeneralProvisions`，命名空间 `CnLaw.Semantics.FoodWaste.GeneralProvisions`。与既有 `Enforcement`、`MediaDuties` 模块不重复；本 PR 按章/专题批次一次覆盖第 1–6 条。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第1条 | 八项立法目的与根据宪法制定全部成立 → 第1条要求成立。 | `art1_iff`, `art1_negated_iff`, `art1_edges` |
| 第2条第1款 | 食品指《食品安全法》规定的食品 ∧ 包括供人食用或饮用食物 → 食品定义成立。 | `art2_food_iff`, `art2_food_negated_iff`, `art2_food_edges` |
| 第2条第2款 | 对可安全食用或饮用食品未按功能目的合理利用 ∧ 包括废弃及数量减少或质量下降等 → 食品浪费定义成立。 | `art2_waste_iff`, `art2_waste_negated_iff`, `art2_waste_edges` |
| 第3条第1款 | 厉行节约 ∧ 反对浪费 → 第3条第1款要求成立。 | `art3_saving_iff`, `art3_saving_negated_iff`, `art3_saving_edges` |
| 第3条第2款 | 四项原则 ∧ 技术经济可行合理措施 ∧ 防止和减少食品浪费 → 第3条第2款要求成立。 | `art3_principles_iff`, `art3_principles_negated_iff`, `art3_principles_edges` |
| 第3条第3款 | 倡导文明健康节约资源保护环境消费方式 ∧ 提倡简约适度绿色低碳生活方式 → 第3条第3款要求成立。 | `art3_consumption_iff`, `art3_consumption_negated_iff`, `art3_consumption_edges` |
| 第4条第1款 | 六项各级政府反食品浪费职责全部成立 → 第1款要求成立。 | `art4_leadership_iff`, `art4_leadership_negated_iff`, `art4_leadership_edges` |
| 第4条第2款 | 每年公布情况 ∧ 提出加强措施 ∧ 持续推动全社会反食品浪费 → 第2款要求成立。 | `art4_disclosure_iff`, `art4_disclosure_negated_iff`, `art4_disclosure_edges` |
| 第5条第1–5款 | 发展改革、商务、市场监管、粮食和物资储备及有关部门五款职责分别合取成立 → 第5条各款要求成立。 | `art5_development_iff` 等五组定理 |
| 第6条第1款 | 细化公务活动用餐规范 ∧ 加强管理 ∧ 带头节约 ∧ 反对浪费 → 第1款要求成立。 | `art6_official_iff`, `art6_official_negated_iff`, `art6_official_edges` |
| 第6条第2款 | 公务活动需要用餐时，节俭安排数量形式 ∧ 不超过规定标准；无需用餐视为未触发。 | `art6_dining_iff`, `art6_dining_negated_iff`, `art6_dining_edges` |

**未纳入本批。** 第 7 条及以后按后续专题批次处理；各项职责与定义的具体认定，由外部事实或有权解释核定；第 1 条为立法目的，第 3 条原则/倡导、第 5 条部门职责以外部核定为准。

**适用说明。** 本批 15 个模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；第 6 条第 2 款的条件规范采用 `condition.not.or consequence`。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.FoodWaste.GeneralProvisions`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/FoodWaste/GeneralProvisions.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部分款引文逐字核对自 `corpus/national/cn_04_074/articles/第001条.md` 至 `第006条.md`；全国覆盖登记见 [`data/semantic_coverage/food-waste-general-provisions.json`](../../../data/semantic_coverage/food-waste-general-provisions.json)。
