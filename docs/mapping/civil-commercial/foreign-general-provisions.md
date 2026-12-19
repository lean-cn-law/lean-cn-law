## 涉外民事关系法律适用法第一章：一般规定（`CnLaw/Semantics/CivilCommercial/ForeignRelated/GeneralProvisions.lean`）

依据 `corpus/foreign_related_civil_law.md` 第 2 至 10 条与第 51 条（2010-10-28 通过，2011-04-01 施行）。第 1 条为立法目的，不构造判断。最密切联系、法律是否允许选择、是否存在强制性规定、外国法适用是否损害社会公共利益、外国不同区域及其最密切联系区域、外国法能否查明及该国有无规定、新法与旧法是否不一致，以及第 51 条之外已经核定的原适用结果均由外部核定；本模块只固定选择结构、覆盖关系与新旧法适用接口。第 51 条只规定不一致时适用本法，不判断旧法条文的具体冲突；一致时本条不触发（`laterLawOverride` 返回 `none`），不新选旧法，也不补选本法，只原样保留外部既定结果 `established`。该结果由第 51 条以外的规则核定，不是本条对旧法的授权；旧法的时际适用须另核（例如《民法典》第 1260 条自 2021-01-01 起废止《民法通则》《继承法》），旧法已不可用时 `established` 为 `none`。模型以 `article51Text` 绑定第 51 条法源，作为 `statuteModel` 的辅助法源；主法源第 2 条只承载适用顺序规则。

| 条款与边界 | 可执行定义 | 全称定理 |
|---|---|---|
| 第 2 条：其他法律特别规定优先，其次本法规定，皆无规定时适用最密切联系法 | `applicableLaw` | `applicableLaw_special`, `applicableLaw_this`, `applicableLaw_closest`, `applicableLaw_gap_iff`, `applicableLaw_some_iff`, `applicableLaw_special_priority` |
| 第 3 条：法律允许且以明示方式作出的选择产生所选择的准据法 | `expressChoice` | `expressChoice_iff`, `expressChoice_no_permission`, `expressChoice_not_express` |
| 第 4 条：强制性规定存在时直接适用中国法，越过当事人选择 | `mandatoryOverride` | `mandatoryOverride_iff`, `mandatory_beats_choice` |
| 第 5 条：适用外国法损害社会公共利益时改适用中国法 | `publicOrderOverride` | `publicOrderOverride_iff`, `publicOrder_beats_foreign` |
| 第 6 条：外国法律区域不同的，适用最密切联系区域法，否则适用该国法 | `multiRegionLaw` | `multiRegionLaw_closest`, `multiRegionLaw_same`, `multiRegionLaw_singleRegion`, `multiRegionLaw_iff` |
| 第 7 条：诉讼时效适用相关涉外民事关系应当适用的法律 | `limitationLaw` | `limitationLaw_eq` |
| 第 8 条：定性适用法院地法律 | `characterizationLaw` | `characterizationLaw_eq` |
| 第 9 条：适用的外国法律不包括该国的法律适用法（不承认反致） | `excludeRenvoi` | `excludeRenvoi_eq`, `excludeRenvoi_body` |
| 第 10 条：当事人选择外国法时负提供义务；查明且该国有规定时适用外国法，否则适用中国法 | `partyProvisionDuty`, `lawAfterAscertainment` | `partyProvisionDuty_iff`, `lawAfterAscertainment_useForeign`, `lawAfterAscertainment_unascertained`, `lawAfterAscertainment_noProvision`, `lawAfterAscertainment_iff` |
| 第 51 条：所列旧法规定与本法不一致时，适用本法；一致时本条不触发，仅保留第 51 条之外已核定的原适用结果 `established`（旧法不可用时为 `none`） | `laterLawOverride`, `laterLawPriority` | `laterLawOverride_inconsistent`, `laterLawOverride_consistent`, `laterLawPriority_inconsistent`, `laterLawPriority_consistent`, `laterLawPriority_iff`, `laterLawPriority_consistent_external_this`, `laterLawPriority_consistent_external_controls`, `laterLawPriority_consistent_old_unavailable`, `laterLawPriority_inconsistent_old_unavailable` |

上表共登记本模块 35 条公开定理。强制性规定的识别标准、社会公共利益损害、最密切联系、外国不同区域的划分、外国法的查明程序及第 51 条之外原适用结果的核定均留作外部事实与裁量，不由本模块判定。一致时本条不强制返回旧法标签：`laterLawPriority_consistent_external_this` 与 `laterLawPriority_consistent_external_controls` 显示结果随外部既定结果而定，`laterLawPriority_consistent_old_unavailable` 给出旧法不可用时保持 `none` 的对照。

旧法不可用时的对照另见 `reports/outdated_references.json`：该扫描依《民法典》第 1260 条把第 51 条所引《民法通则》《继承法》登记为待法学复核的废止法律引用（`needs_legal_review`），不据此正面认定旧法可用；模型在 `established = none` 时不补选旧法或本法，并仅把旧法是否仍可用留作外部核定。
