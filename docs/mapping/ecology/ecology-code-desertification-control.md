## 生态环境法典 · 防沙治沙核心规则（第906、911—914、917、918条）

[《中华人民共和国生态环境法典》](https://raw.githubusercontent.com/lexifina/china-law/8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f/法律/生态环境法典/第0906条.md)（全国目录 `cn_07_001`，2026-08-15 施行）。本批引文逐字取自仓库锚点 `lexifina/china-law@8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f` 的 `法律/生态环境法典/第0906条.md` 至 `第0919条.md`，不使用已废止的《防沙治沙法》条文替代。

模块 `CnLaw.Semantics.Ecology.EcologicalCode.DesertificationControl`，命名空间 `CnLaw.Semantics.Ecology.EcologicalCode.DesertificationControl`，覆盖分片 `data/semantic_coverage/ecology-code-desertification-control.json`。

本批围绕可判定义务、禁令、但书和公权力限制组织，事实状态统一使用三值 `FactStatus`：已否定的条件不因其他未定事实转为成立；证据不足保持未定；否定结论只排除所问法定条件，不推出许可。

| 条款 | 核验问题与结论 | 定理 |
| --- | --- | --- |
| 906.2 | 沙化土地包括已经沙化的土地和具有明显沙化趋势的土地，二者有一即属于沙化土地；尚未实际沙化但具有明显沙化趋势的土地也落入范围。两类均不成立才排除；趋势是否明显由外部核定。 | `sandified_iff`、`tendency_alone_is_sandified`、`neither_sandified_nor_tendency`、`tendency_unknown_stays_undetermined` |
| 911.2 | 防风固沙林网、林带非抚育更新性质的采伐一律不得批准；即便属抚育更新性质，对林木更新困难地区已有的林网林带也不得批准采伐。抚育更新采伐前应在附近预先形成接替林网和林带：以同一事件序列中形成严格早于采伐为准，紧前序位满足，同时或采伐后形成违反，序位缺失保持未定。非抚育更新采伐不适用预先形成义务；已预先形成也不能解除更新困难地区已有林网林带的批准禁止。 | `felling_approval_prohibited_iff`、`non_tending_felling_never_approved`、`difficult_existing_belt_never_approved`、`unknown_felling_kind_pending`、`replacement_breach_iff`、`immediate_prior_formation_satisfies`、`simultaneous_formation_breaches`、`later_formation_breaches`、`unknown_formation_order_pending`、`non_tending_no_replacement_breach`、`preformation_does_not_cure_difficult_area_ban` |
| 912.1 | 禁止在沙化土地上砍挖灌木、药材及其他固沙植物，但书限于法律、行政法规另有规定。土地依第906条第2款包括已经沙化和具有明显沙化趋势的土地。法律或行政法规但书任一成立即不落入本款禁止；但书依据未定时不得径认违反；地方性法规、规章不属于本款明列但书。 | `cut_dig_prohibited_iff`、`statutory_exception_defeats_ban`、`law_exception_defeats_ban_with_unknown_regulation`、`unknown_exception_not_established`、`tendency_land_triggers_cut_dig_ban` |
| 913.2 | 对县级以上地方人民政府，沙漠边缘地带、林地、草原任一地点均不得批准开垦耕地；地点属性未定时保持未定。已经开垦且对生态产生不良影响的，应当有计划地组织退耕还林还草；未产生不良影响的，不触发本款退耕义务；批准禁止本身不推出既有开垦必须退耕。 | `reclamation_approval_banned_iff`、`no_listed_site_no_approval_ban`、`unknown_site_pending`、`return_duty_iff`、`return_breach_iff`、`reclaimed_without_adverse_impact_no_return_duty`、`unknown_adverse_impact_pending`、`performed_return_no_breach`、`approval_ban_does_not_by_itself_require_return` |
| 914.2 | 沙化土地封禁保护区范围内分别禁止破坏植被、安置移民，以及未经批准进行铁路、公路等建设活动。三项分别判断：区外均不触发；建设活动已获批准仅排除第三项，不解除破坏植被禁止；批准状态未定时“未经批准”保持未定。 | `closure_vegetation_ban_iff`、`closure_resettlement_ban_iff`、`closure_unapproved_construction_ban_iff`、`outside_closure_area_no_prohibition`、`approval_does_not_license_vegetation_damage`、`unknown_construction_approval_pending`、`unapproved_construction_in_area_prohibited` |
| 917.1 | “已经沙化的”修饰范围按两项未核验候选读法并列：读法A同时限定国有土地和农民集体所有土地（两类主体均以土地已经沙化为触发条件）；读法B仅限定国有土地，承包经营权人直接列入义务主体。两候选 status 均为 unverified，均 non-current。共识模型仅在两读法一致时取共同结果：土地已经沙化时两读法一致确认义务，未采取措施才构成履行欠缺；土地未沙化且主体为承包经营权人时两读法冲突，义务及未采取措施的履行欠缺均保持未定，不选定读法B为现行唯一规则，不将争点定性为立法缺陷。 | `governance_readingA_duty_iff`、`governance_readingA_breach_iff`、`governance_readingB_duty_iff`、`governance_readingB_breach_iff`、`governance_candidates_unverified`、`governance_readings_disagree`、`governance_consensus_duty_iff`、`governance_consensus_breach_iff`、`governance_consensus_duty_negated_iff`、`state_owned_user_without_sandification_no_duty`、`state_owned_user_unknown_sandification_pending`、`collective_unsandified_consensus_results`、`collective_contractor_sandified_consensus` |
| 918 | 在沙化土地范围内从事种植、养殖、旅游、风电、光伏发电等生产经营活动的，应当采取措施防止土地沙化；沙化土地范围沿用第906条第2款。明列五类与“等生产经营活动”开放尾部均触发义务；义务内容为采取措施，不要求实际发生土地沙化才构成违反；已采取措施不构成履行欠缺；措施是否充分由外部核定。 | `prevention_duty_iff`、`prevention_breach_iff`、`tendency_area_production_triggers_prevention`、`measures_taken_no_breach`、`other_production_activity_counts`、`unknown_prevention_measures_pending`、`outside_sandified_land_no_prevention_duty` |

本批未形式化第907—910、915、916、919条的倡导性、规划组织性、“鼓励”或“可以组织”条款；第916条鼓励公益治沙与第919条地方政府可以组织自愿集中治理均不解释为私人或政府的强制义务，不在本批添加条文没有的禁止或义务。

### 待法学复核点

1. **第917条第1款主体范围（interpretiveGap 候选）**：“使用已经沙化的国有土地的使用权人和农民集体所有土地的承包经营权人”中，“已经沙化的”是否同时限定农民集体所有土地存在文义范围争点。模型将读法A（同时限定两类土地）与读法B（仅限定国有土地）并列作为两项 `status := .unverified` 的候选解释，均不视为现行有权解释；`governance_candidates_unverified` 与 `governance_readings_disagree` 显式呈现两者非现行且存在分歧，`governanceConsensus` 仅在读法一致时取共同结果，冲突或未定时保持未定。土地未沙化且主体为承包经营权人时，不直接认定义务成立或履行欠缺，也不将争点定性为 legislativeDefect。
2. **第912条第1款但书层级与开放概念**：“法律、行政法规另有规定的除外”仅列两类规范层级；“其他固沙植物”为开放尾部。具体规范是否属于法律或行政法规、植物是否属于其他固沙植物由外部核定；未发现地方性法规、规章当然落入但书。
3. **第911条第2款时序与批准限制的关系**：模块将“对……采伐之前”解释为接替林网林带形成序位严格早于采伐，不将其提前为批准要件；“附近”“接替”的面积与质量要求由外部核定。批准禁止与预先形成义务分模型呈现，避免把预先形成当作批准禁止的解除条件。
4. **第913条第2款开放概念**：“有计划地组织”和“对生态产生不良影响”由外部核定；既有开垦是否违法、是否当然退耕不在本款模型内直接推定。
5. **第914条第2款开放建设活动**：“铁路、公路等建设活动”以外部核定的建设活动事实表达；批准仅排除第三项“未经批准”要件，不排除破坏植被和安置移民两项禁止。
6. **第918条行为范围与义务标准**：“等生产经营活动”以开放尾部值表示；防止土地沙化的措施是否充分、是否达到实际防止效果由外部核定，模型只区分是否已采取措施。

上述模型为作者形式化与法源绑定成果，尚未完成独立逐条原文对照、独立法学复核或全仓 CI 验证；不宣称已确认任何立法缺陷。反例与边界定理用于检验对法条的误读，不代替个案事实认定或处罚/许可决定。
