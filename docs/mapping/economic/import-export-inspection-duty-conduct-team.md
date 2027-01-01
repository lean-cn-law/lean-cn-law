## 《进出口商品检验法》第二十九条：依法履职、队伍建设、培训考核与职业道德

《中华人民共和国进出口商品检验法》（cn_05_008，2021-04-29 修正并施行）第二十九条规定依法履职四项要求、队伍建设与人员素质、定期培训考核及工作人员职业道德四项要求。

模块 `CnLaw.Semantics.Economic.ImportExportInspection.DutyConductAndTeamBuilding`，命名空间 `CnLaw.Semantics.Economic.ImportExportInspection.DutyConductAndTeamBuilding`。与既有 `ImportExportInspection` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第29条第1款（依法履职） | 遵守法律 ∧ 维护国家利益 ∧ 依法定职权程序执法 ∧ 接受监督 → 第1款要求成立。 | `art29_lawful_performance_iff`, `art29_lawful_performance_negated_iff`, `art29_lawful_performance_edges` |
| 第29条第2款第一句（队伍建设） | 加强队伍建设 ∧ 人员具有良好政治业务素质 → 要求成立。 | `art29_team_building_iff`, `art29_team_building_negated_iff`, `art29_team_building_edges` |
| 第29条第2款第二句（培训考核） | 定期接受培训考核 ∧ 考核合格方可上岗 → 要求成立。 | `art29_training_assessment_iff`, `art29_training_assessment_negated_iff`, `art29_training_assessment_edges` |
| 第29条第3款（职业道德） | 忠于职守 ∧ 文明服务 ∧ 遵守职业道德 ∧ 不滥用职权谋私 → 第3款要求成立。 | `art29_conduct_iff`, `art29_conduct_negated_iff`, `art29_conduct_edges` |

**未纳入本模块。** 遵守法律、维护国家利益、执法监督、队伍建设、培训考核及职业道德的具体认定，均由外部事实或有权解释核定。

**适用说明。** 分款及分句建模。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性，也不消除该法既有缺陷台账线索。

**验证。** `lake build CnLaw.Semantics.Economic.ImportExportInspection.DutyConductAndTeamBuilding`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/DutyConductAndTeamBuilding.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_008/articles/第029条.md`；全国覆盖登记见 [`data/semantic_coverage/import-export-inspection-duty-conduct-team.json`](../../../data/semantic_coverage/import-export-inspection-duty-conduct-team.json)。
