## 《刑法》第八十七条：追诉期限

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第八十七条：犯罪经过下列期限不再追诉：（一）法定最高刑为不满五年有期徒刑的，经过五年；（二）法定最高刑为五年以上不满十年有期徒刑的，经过十年；（三）法定最高刑为十年以上有期徒刑的，经过十五年；（四）法定最高刑为无期徒刑、死刑的，经过二十年。如果二十年以后认为必须追诉的，须报请最高人民检察院核准。第四十五条有期徒刑期限为法定最高刑月数区间的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.LimitationPeriodCrime` · 命名空间 `CnLaw.Semantics.CriminalLimitationPeriod`。与既有总则模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第87条第一至三项（法定最高刑为有期徒刑） | 法定最高刑月数在 6–180 之间时：<60 → 5 年；60–119 → 10 年；120–180 → 15 年。 | `art87_fixed_term_limitation_iff`, `art87_fixed_term_limitation_negated_iff`, `art87_fixed_term_limitation_edges` |
| 第87条第四项（法定最高刑为无期徒刑、死刑） | 追诉期限为 20 年；“二十年以后认为必须追诉的，须报请最高人民检察院核准”不在本模型。 | `art87_life_or_death_limitation_iff`, `art87_life_or_death_limitation_negated_iff`, `art87_life_or_death_limitation_edges` |

**未纳入本模块。** “法定最高刑”的确定、“经过”年数的计算、核准追诉、第88条追诉期限延长与第89条追诉期限起算与中断，均由外部规范或事实核定。

**适用说明。** 第87条第一至三项将法定最高刑有期徒刑月数划分为 <60、60–119、120–180 三段，分别对应追诉期限 5、10、15 年；第四项无期徒刑、死刑对应 20 年。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.LimitationPeriodCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/LimitationPeriodCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第087条.md`、`第045条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-limitation-period.json`](../../../data/semantic_coverage/criminal-limitation-period.json)。
