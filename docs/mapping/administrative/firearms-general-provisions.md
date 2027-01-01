## 《枪支管理法》第一条、第二条、第三条、第五条：总则与公务用枪配备（第一章批次）

《中华人民共和国枪支管理法》（cn_04_030，2015-04-24 修正并施行）第一章第 1、2、3、5 条：立法目的、适用范围（含军队武警民兵装备枪支特别规定）、严格管制与禁止行为及检举保护奖励、公务用枪配备范围与具体办法制定。

模块 `CnLaw.Semantics.Administrative.FirearmsControl.GeneralProvisions`，命名空间同。与既有 `FirearmsControl.Permits`、`ManufactureCustody`、`EntryExit`、`Oversight`、`Penalties` 模块不重复；第 4、6–15、19、20、23 条等主干已有覆盖不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第1条 | 加强枪支管理 ∧ 维护社会治安秩序 ∧ 保障公共安全 → 第1条要求成立。 | `art1_iff`, `art1_negated_iff`, `art1_edges` |
| 第2条第1款 | 在中国境内 ∧ 属于枪支管理适用本法 → 第1款要求成立。 | `art2_paragraph1_iff`, `art2_paragraph1_negated_iff`, `art2_paragraph1_edges` |
| 第2条第2款 | 国务院中央军委另有规定 ∧ 军队武警民兵装备枪支适用有关规定 → 第2款要求成立。 | `art2_paragraph2_iff`, `art2_paragraph2_negated_iff`, `art2_paragraph2_edges` |
| 第3条第1款 | 严格管制枪支 ∧ 禁止违法持有制造买卖运输出租出借 → 第1款要求成立。 | `art3_paragraph1_iff`, `art3_paragraph1_negated_iff`, `art3_paragraph1_edges` |
| 第3条第2款 | 严厉惩处违法犯罪 ∧ 单位个人有检举义务 ∧ 保护检举人奖励有功人员 → 第2款要求成立。 | `art3_paragraph2_iff`, `art3_paragraph2_negated_iff`, `art3_paragraph2_edges` |
| 第5条第1–3款 | 列举执法司法人员及重要单位专职守护押运人员确有必要使用枪支时可配备公务用枪（条件规范两款）；具体办法由国务院公安部门会同有关机关按严格控制原则制定并报国务院批准 → 各款要求成立。 | `art5_paragraph1_iff`, `art5_paragraph2_iff`, `art5_paragraph3_iff` 等 |

**未纳入本批。** 第 16–18、21、22、24、39–42、45–50 条留待后续章/专题批次；枪支管理、违法犯罪、检举及配备必要性等由外部事实或有权解释核定；第 5 条第 1、2 款“可以”为授权性规范。

**适用说明。** 本批 8 个模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；第 5 条第 1、2 款采用 `condition.not.or consequence`。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.FirearmsControl.GeneralProvisions`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/FirearmsControl/GeneralProvisions.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_030/articles/第001、002、003、005条.md`；全国覆盖登记见 [`data/semantic_coverage/firearms-general-provisions.json`](../../../data/semantic_coverage/firearms-general-provisions.json)。
