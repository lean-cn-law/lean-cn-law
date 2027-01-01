## 《反食品浪费法》第二十四至二十七条、第三十一、三十二条：厨余垃圾减量、营养支持、举报、地方办法与施行（专题批次）

《中华人民共和国反食品浪费法》（cn_04_074，2021-04-29 通过并施行）本批覆盖第 24 条厨余垃圾源头减量、第 25 条营养状况监测与知识普及、第 26 条政府支持/政府采购/税收政策三款、第 27 条举报与处理、第 31 条地方具体办法及第 32 条施行（公布日 2021-04-29）。

模块 `CnLaw.Semantics.Administrative.FoodWaste.FinalProvisions`，命名空间 `CnLaw.Semantics.FoodWaste.FinalProvisions`。与既有模块及前三批次不重复；本批次完成后反食品浪费法 32/32 条均有开放 PR 覆盖。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第24条 | 产生厨余垃圾时须依法履行源头减量义务；不产生视为未触发。 | `art24_iff`, `art24_negated_iff`, `art24_edges` |
| 第25条 | 营养状况监测 ∧ 营养知识普及 ∧ 引导科学饮食习惯 ∧ 减少不健康饮食疾病风险 → 第25条要求成立。 | `art25_iff`, `art25_negated_iff`, `art25_edges` |
| 第26条第1款 | 县级以上政府采取措施 ∧ 支持防止食品浪费科研技术开发 → 第1款要求成立。 | `art26_support_iff`, `art26_support_negated_iff`, `art26_support_edges` |
| 第26条第2款 | 政府采购商品服务 ∧ 有利于防止食品浪费 → 第2款要求成立。 | `art26_procurement_iff`, `art26_procurement_negated_iff`, `art26_procurement_edges` |
| 第26条第3款 | 国家实行税收政策 ∧ 有利于防止食品浪费 → 第3款要求成立。 | `art26_tax_iff`, `art26_tax_negated_iff`, `art26_tax_edges` |
| 第27条 | 发现食品浪费有权举报 ∧ 接到举报部门机关及时依法处理 → 第27条要求成立。 | `art27_iff`, `art27_negated_iff`, `art27_edges` |
| 第31条 | 根据具体情况和实际需要 ∧ 制定本地方反食品浪费具体办法 → 第31条要求成立。 | `art31_iff`, `art31_negated_iff`, `art31_edges` |
| 第32条 | 合法公历日期 ≥ 2021-04-29（公布日）→ 施行；早于为未施行；非法日期未定。 | `art32_iff`, `art32_negated_iff`, `art32_edges` |

**未纳入本批。** 厨余垃圾减量、营养监测、采购税收、举报处理及地方办法的具体认定，由外部事实或有权解释核定；第32条采用 `Ymd` 精确公历日期（公布日 2021-04-29，元数据与发布信息）。

**适用说明。** 本批 8 个模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；第24条条件规范采用 `condition.not.or consequence`。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.FoodWaste.FinalProvisions`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/FoodWaste/FinalProvisions.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_074/articles/第024、025、026、027、031、032条.md`；全国覆盖登记见 [`data/semantic_coverage/food-waste-final-provisions.json`](../../../data/semantic_coverage/food-waste-final-provisions.json)。
