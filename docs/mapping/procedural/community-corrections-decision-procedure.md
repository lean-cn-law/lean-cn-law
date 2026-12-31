## 《社区矫正法》第十九条：决定的条件、程序与教育告知义务

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：社区矫正决定机关判处管制、宣告缓刑、裁定假释、决定或者批准暂予监外执行，应当按照刑法、刑事诉讼法等法律规定的条件和程序进行。社区矫正决定机关应当对社区矫正对象进行教育，告知其在社区矫正期间应当遵守的规定以及违反规定的法律后果，责令其按时报到。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.DecisionProcedure`，命名空间 `CnLaw.Semantics.CommunityCorrections.DecisionProcedure`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第19条第一款（决定条件与程序） | （判处管制 ∨ 宣告缓刑 ∨ 裁定假释 ∨ 决定或者批准暂予监外执行）∧ 按照刑法、刑事诉讼法等法律规定的条件和程序进行 → 第19条第一款要求成立。 | `art19_decision_procedure_iff`, `art19_decision_procedure_negated_iff`, `art19_decision_procedure_edges` |
| 第19条第二款（教育、告知与责令报到） | 对社区矫正对象进行教育 ∧ 告知其应当遵守的规定以及违反规定的法律后果 ∧ 责令其按时报到 → 第19条第二款要求成立。 | `art19_education_notification_iff`, `art19_education_notification_negated_iff`, `art19_education_notification_edges` |

**未纳入本模块。** “按照刑法、刑事诉讼法等法律规定的条件和程序”“社区矫正期间应当遵守的规定”“违反规定的法律后果”“按时报到”的认定，均由外部规范或事实核定。

**适用说明。** 第19条第一款为四类决定择一与程序要件合取；第二款为三要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.DecisionProcedure`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.DecisionProcedure.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第019条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-decision-procedure.json`](../../../data/semantic_coverage/community-corrections-decision-procedure.json)。
