## 《社区矫正法》第十七条：社区矫正执行地的确定

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：社区矫正决定机关判处管制、宣告缓刑、裁定假释、决定或者批准暂予监外执行时应当确定社区矫正执行地。社区矫正执行地为社区矫正对象的居住地。社区矫正对象在多个地方居住的，可以确定经常居住地为执行地。社区矫正对象的居住地、经常居住地无法确定或者不适宜执行社区矫正的，社区矫正决定机关应当根据有利于社区矫正对象接受矫正、更好地融入社会的原则，确定执行地。本法所称社区矫正决定机关，是指依法判处管制、宣告缓刑、裁定假释、决定暂予监外执行的人民法院和依法批准暂予监外执行的监狱管理机关、公安机关。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.ExecutionPlace`，命名空间 `CnLaw.Semantics.CommunityCorrections.ExecutionPlace`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第17条第一款（确定执行地义务） | （判处管制 ∨ 宣告缓刑 ∨ 裁定假释 ∨ 决定或者批准暂予监外执行）∧ 确定社区矫正执行地 → 义务成立。 | `art17_execution_place_duty_iff`, `art17_execution_place_duty_negated_iff`, `art17_execution_place_duty_edges` |
| 第17条第二款（居住地与经常居住地） | 有居住地 ∨ （在多个地方居住 ∧ 有经常居住地）→ 执行地可确定为居住地或经常居住地。 | `art17_residence_rules_iff`, `art17_residence_rules_negated_iff`, `art17_residence_rules_edges` |
| 第17条第三款（按原则确定执行地） | 居住地、经常居住地无法确定或者不适宜 ∧ 根据有利于社区矫正对象接受矫正、更好地融入社会的原则 ∧ 确定执行地 → 要求成立。 | `art17_residual_determination_iff`, `art17_residual_determination_negated_iff`, `art17_residual_determination_edges` |
| 第17条第四款（决定机关范围） | 人民法院 ∨ 监狱管理机关 ∨ 公安机关 → 属于本法所称社区矫正决定机关。 | `art17_decision_authority_scope_iff`, `art17_decision_authority_scope_negated_iff`, `art17_decision_authority_scope_edges` |

**未纳入本模块。** “居住地”“经常居住地”“多个地方居住”“不适宜执行社区矫正”“有利于社区矫正对象接受矫正、更好地融入社会的原则”“人民法院”“监狱管理机关”“公安机关”的认定，均由外部规范或事实核定。

**适用说明。** 第17条四款分别刻画确定执行地义务、居住地/经常居住地资格、无法确定或不适宜时的原则确定义务、决定机关范围。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.ExecutionPlace`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.ExecutionPlace.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第017条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-execution-place.json`](../../../data/semantic_coverage/community-corrections-execution-place.json)。
