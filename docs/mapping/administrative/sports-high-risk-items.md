## 《体育法》第一百零五条：高危险性体育项目经营

《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）第一百零五条：经营高危险性体育项目，应当符合下列条件，并向县级以上地方人民政府体育行政部门提出申请：（一）相关体育设施符合国家标准；（二）具有达到规定数量的取得相应国家职业资格证书或者职业技能等级证书的社会体育指导人员和救助人员；（三）具有相应的安全保障、应急救援制度和措施。县级以上地方人民政府体育行政部门应当自收到申请之日起三十日内进行实地核查，并作出批准或者不予批准的决定。予以批准的，应当发给许可证；不予批准的，应当书面通知申请人并说明理由。国务院体育行政部门会同有关部门制定、调整高危险性体育项目目录并予以公布。

模块 `CnLaw.Semantics.Administrative.Sports.HighRiskSportsItems`，命名空间 `CnLaw.Semantics.Administrative.Sports.HighRiskSportsItems`。与既有 `Sports` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第105条第1款 | 设施符合国家标准 ∧ 规定数量持证指导人员和救助人员 ∧ 安全保障与应急救援制度和措施 ∧ 向体育行政部门申请 → 第105条要求成立。 | `art105_high_risk_sports_items_iff`, `art105_high_risk_sports_items_negated_iff`, `art105_high_risk_sports_items_edges` |
| 第105条第2、3款（supporting） | 三十日内实地核查并决定 ∧ 批准发证或不予批准书面通知说明理由 ∧ 制定调整并公布高危项目目录；条号款号由定理固定。 | `art105_high_risk_sports_items_iff`, `art105_supporting_provisions` |

**未纳入本模块。** 高危项目条件、申请、三十日时限、决定与目录的具体认定，均由外部规范或事实核定。

**适用说明。** 第105条为七要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Sports.HighRiskSportsItems`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.HighRiskSportsItems.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_025/articles/第105条.md`；全国覆盖登记见 [`data/semantic_coverage/sports-high-risk-items.json`](../../../data/semantic_coverage/sports-high-risk-items.json)。
