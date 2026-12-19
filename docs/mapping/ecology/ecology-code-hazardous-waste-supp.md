## 生态环境法典 · 危险废物污染防治补充规则

[《中华人民共和国生态环境法典》](https://ecro.mee.gov.cn/fgbz/fl/202604/t20260416_1148993.html)（`cn_07_001`，2026-08-15 施行，第 1242 条）第 528–545 条危险废物污染防治分编中，既有 `HazardousWaste` 专题尚未覆盖的可判定条款。所引条文逐字取自固定镜像 `lexifina/china-law@8cfb75cfc5` 的 `法律/生态环境法典/第0531条.md` 至 `第0542条.md`，并与全国骨架 `CnLawNational/S/Ecology/S001` 的条号、款号核对。

既有 `HazardousWaste` 专题已覆盖第 528、533 条第 2 款、534、535 条第 3 款、536 条第 2 款、537 条第 2 款、538、543、544 条第 3–4 款；本模块不重复这些条款，而补充第 **531、532 条第 1–3 款、533 条第 1 款、535 条第 1–2 款、536 条第 1 款、539、540、541、542 条**，共 9 个条号、78 条公开定理。

模块及命名空间 `CnLaw.Semantics.Ecology.EcologicalCode.HazardousWasteSupp`。每次核查同一单位、同一批危险废物、同一设施场所或同一应急情形，按已证实、已否定、未核定记录。`undetermined` 不推定为违法，也不推定为合法；行政机关未获核定事实时亦不推定为越权。

| 条款 | 可核验的判断 | 定理 |
| --- | --- | --- |
| 531 | 危险废物的容器、包装物，或者用于收集、贮存、运输、利用、处置危险废物的设施、场所，未按照规定设置识别标志的，设置义务未履行。两类对象均非适用范围时不触发；已设置且符合规定时不触发；标志是否合规未核定时保留未决。 | `identification_sign_breach_iff`、`identification_sign_compliant`、`identification_sign_out_of_scope`、`identification_sign_open` |
| 532.1 | 产生危险废物的单位未制定管理计划、未建立台账或未如实记录、未通过国家危险废物信息管理系统向所在地生态环境主管部门申报法定资料的，分别构成义务未履行。非产生单位不触发；管理计划、台账记录、申报三项分别核定。 | `generator_plan_breach_iff`、`generator_ledger_breach_iff`、`generator_report_breach_iff`、`generator_reporting_compliant`、`generator_reporting_non_generator`、`generator_reporting_open` |
| 532.2 | 管理计划缺少减少产生量和降低危害性措施，或者缺少贮存、利用、处置措施之一的，计划内容义务未履行；未报所在地生态环境主管部门备案的，备案义务未履行。 | `generator_plan_content_breach_iff`、`generator_plan_filing_breach_iff`、`generator_plan_compliant`、`generator_plan_open` |
| 532.3 | 已取得排污许可证的产生单位执行排污许可管理制度的衔接存在两种并列读法：读法一（一般管理义务继续并行）与读法二（持证后改依排污许可管理制度）。两读法在“持证、未履行一般管理义务但已执行排污许可制度”场景下结论相反；模型不预设优先，均以未核验候选保留。 | `permit_cumulative_breach_iff`、`permit_substitution_breach_iff`、`permit_holder_compliant_both`、`permit_readings_disagree`、`permit_readings_disagree_on` |
| 533.1 | 产生危险废物的单位实施贮存、利用、处置任一行为，未符合国家规定要求或者未符合生态环境保护标准要求的，合规义务未履行。非产生单位、未实施任一行为均不触发；两项要求分别核定。 | `generator_handling_breach_iff`、`generator_handling_compliant`、`generator_handling_not_applicable`、`generator_handling_no_handling`、`generator_handling_open` |
| 535.1（分类） | 收集或者贮存危险废物未按照危险废物特性分类进行的，分类义务未履行。本句未限定为经营活动单位，模型不将主体限缩为经营单位；不涉及收集、贮存时不触发。 | `classification_breach_iff`、`classification_compliant`、`classification_not_applicable`、`classification_open` |
| 535.1（混合禁令） | 在收集、贮存、运输或者处置任一环节混合性质不相容且未经安全性处置的危险废物的，触及禁令。已安全性处置或者性质不相容被否定的，不触发禁令；安全性处置未核定时保留未决。 | `incompatible_mixing_ban_iff`、`safety_disposal_excludes_mixing_ban`、`compatible_waste_not_banned`、`incompatible_mixing_open` |
| 535.2（防护） | 贮存危险废物未采取符合国家生态环境保护标准的防护措施的，防护义务未履行。未贮存不触发；措施是否达标未核定时保留未决。 | `storage_protection_breach_iff`、`storage_protection_compliant`、`storage_protection_not_applicable`、`storage_protection_open` |
| 535.2（混入禁令） | 将危险废物混入非危险废物中贮存的，触及禁令；该句无但书。仅混入而未贮存或者未实施混入均不触发；是否贮存混入物未核定时保留未决。 | `nonhazardous_mixing_ban_iff`、`nonhazardous_mixing_ban_not_stored`、`nonhazardous_mixing_ban_no_mixing`、`nonhazardous_mixing_ban_open` |
| 536.1 | 转移危险废物未按照国家规定填写、运行危险废物电子或者纸质转移联单的，联单义务未履行。电子与纸质联单为择一路径，任一合规路径成立即不触发；国家规定要求被否定或者两条路径均被否定时触发；路径未核定时保留未决。 | `transfer_manifest_breach_iff`、`transfer_manifest_electronic_compliant`、`transfer_manifest_paper_compliant`、`transfer_manifest_not_applicable`、`transfer_manifest_open` |
| 539（单位） | 属于产生、收集、贮存、运输、利用、处置危险废物六类活动之一的单位，未依法制定意外事故防范措施和应急预案，或者未向所在地生态环境主管部门和其他负有固体废物污染防治监督管理职责的部门备案的，分别构成违反。非六类单位不触发。 | `emergency_plan_breach_iff`、`emergency_filing_breach_iff`、`emergency_preparedness_compliant`、`emergency_preparedness_non_unit`、`emergency_preparedness_open` |
| 539（监督检查） | 生态环境主管部门或者其他负有固体废物污染防治监督管理职责的部门，在其职责范围内未进行监督检查的，监督检查职责未履行。机关不属法定范围或事项超出职责范围的不触发。 | `supervision_breach_iff`、`supervision_compliant`、`supervision_out_of_scope`、`supervision_open` |
| 540 | 因事故或者其他突发性事件造成危险废物严重污染的单位，未立即采取有效措施消除或者减轻污染危害、未及时通报可能受到污染危害者、未向所在地生态环境主管部门和有关部门报告、或者未接受调查处理的，分别构成相应义务未履行。四项义务分别核定，均以共同触发事实为前提。 | `hazardous_pollution_trigger_iff`、`pollution_response_measures_breach_iff`、`pollution_response_notification_breach_iff`、`pollution_response_report_breach_iff`、`pollution_response_investigation_breach_iff`、`pollution_response_compliant`、`pollution_response_no_trigger`、`pollution_response_open` |
| 541（报告与措施） | 发生或者有证据证明可能发生危险废物严重污染并威胁居民生命财产安全时，法定主管部门未立即向本级人民政府和上一级人民政府有关部门报告的，报告职责未履行；有关人民政府未采取防止或者减轻危害的有效措施的，应急措施职责未履行。 | `emergency_condition_iff`、`emergency_report_breach_iff`、`government_measures_breach_iff`、`emergency_reporting_compliant` |
| 541（责令停止权限） | 有关人民政府根据实际需要，可以责令停止导致或者可能导致环境污染事故的作业。政府主体、作业风险与实际需要三项条件齐备时为有权责令；已发出责令而欠缺任一条件的，构成越权责令；未责令不构成义务违反；“可以”裁量属性保留。 | `stop_order_authorized_iff`、`stop_order_ultra_vires_iff`、`stop_order_lawful_when_authorized`、`stop_order_not_issued_not_ultra_vires`、`stop_order_boundaries` |
| 542 | 重点危险废物集中处置设施、场所退役前，运营单位未按照国家规定采取污染防治措施的，措施义务未履行；退役费用未预提、未列入投资概算或者生产成本、或者未专用于该设施场所退役的，费用预提与专项使用义务未履行。非重点设施场所、非运营单位或非退役前阶段不触发；投资概算与生产成本为择一路径。 | `decommissioning_subject_iff`、`decommissioning_measures_breach_iff`、`decommissioning_costs_breach_iff`、`decommissioning_compliant`、`decommissioning_not_applicable`、`decommissioning_open`、`decommissioning_cost_route_edges` |

**解释分歧与读法并列**

第 532 条第 3 款“产生危险废物的单位已经取得排污许可证的，执行排污许可管理制度的规定”存在两种衔接读法：读法一将第 1–2 款一般管理义务与排污许可管理制度作为并行要求；读法二认为持证产生单位改依排污许可管理制度，一般管理义务不再并行。两种读法分别以 `permitSystemCumulative`、`permitSystemSubstitution` 建模，并以 `Interpretation.Candidate` 标注 `.unverified`；`permit_readings_disagree` 与 `permit_readings_disagree_on` 证明同一“持证、未履行一般管理义务但已执行排污许可制度”事实下两读法结论相反。模块不擅自择一，不将其定性为立法缺陷，交由法学复核。

**建模边界**

- 第 531 条“按照规定”的识别标志具体样式、内容与设置规范，第 533 条第 1 款“国家规定和生态环境保护标准”、第 532 条管理计划与申报资料的具体口径，均属开放标准或外部规范，模型仅保留外部核定接口。
- 第 532 条第 1 款的台账记录义务拆分为“已建立台账”与“如实记录”两项，任一项被否定即未满足；管理计划、台账、申报分别核定。第 3 款仅判断持证产生单位的衔接义务，不判断许可证核发与排污许可内容。
- 第 535 条第 1 款分类义务未限定主体为经营活动单位，模型不将第 535 条第 3 款的经营单位限制前移；混合禁令将“性质不相容”与“未经安全性处置”作为并列要素，未改写为绝对禁止。第 2 款混入非危险废物贮存禁令无但书。
- 第 536 条第 1 款仅判断转移联单义务；第 536 条第 2 款跨省转移批准由既有 `HazardousWaste` 专题覆盖。电子联单与纸质联单为择一路径。
- 第 539 条前段六类单位义务与后段主管部门监督检查职责分别建模；备案对象合并为一项外部核定事实；监督检查以机关身份与职责范围均成立为触发。
- 第 540 条“立即”“及时”“有效措施”及“严重污染”均由外部核定；“向所在地生态环境主管部门和有关部门报告”作为报告义务整体核定。
- 第 541 条将“发生或者有证据证明可能发生危险废物严重污染”与“威胁居民生命财产安全”作为并列紧急要件；责令停止权限以第 2 句自身文义的三项要件建模，不将第 1 句紧急状态增设为额外前提，也不将“可以”责令停止建模为义务。
- 第 542 条仅建模前两句运营单位污染防治措施义务与退役费用预提、列支、专项使用义务；第三句“具体提取和管理办法”由国务院财政部门、价格主管部门会同生态环境主管部门制定，属行政规范制定权限，未编码为私人义务。

**未纳入本批的条款**

第 529 条（国家危险废物名录、鉴别标准与方法、全过程信息化监管）、第 530 条（省级政府集中处置设施规划与区域合作）、第 537 条第 1 款（运输防污染措施与危险货物运输管理）、第 545 条（重大传染病疫情等突发事件统筹协调）属名录与标准制定、规划、运输技术规范或应急体制安排，未在本模块编码为个别私人义务或确定性私人禁令；第 542 条第三句具体办法制定权限亦未编码。既有 `HazardousWaste` 与其它专题已覆盖条款不重复建模。

**待法学复核点**

1. 第 532 条第 3 款两种衔接读法的取舍，以及持证产生单位是否仍须并行履行第 1–2 款管理计划、台账、申报与备案义务。
2. 第 531 条“按照规定”所指识别标志规范的具体载体与内容；第 533 条第 1 款“国家规定和生态环境保护标准”的适用口径。
3. 第 535 条第 1 款第 1 句是否适用于产生单位自行贮存，抑或限于经营活动单位；第 2 句“性质不相容而未经安全性处置”中安全性处置的对象与证明标准。
4. 第 535 条第 2 款“将危险废物混入非危险废物中贮存”是否以混入后实际贮存为独立要件，抑或混入行为本身即足。
5. 第 536 条第 1 款电子与纸质转移联单的择一关系，以及“填写、运行”是否须同时完成；第 1 款义务主体是否及于移出方、承运方或接受方。
6. 第 539 条备案对象“所在地生态环境主管部门和其他负有固体废物污染防治监督管理职责的部门”是否要求向两类部门均备案，抑或向其中之一即可；后段监督检查“各自职责范围内”的判断。
7. 第 540 条“立即”“及时”的时限、“有效措施”的充分性及严重污染的认定标准。
8. 第 541 条第 1 句“发生或者有证据证明可能发生危险废物严重污染、威胁居民生命财产安全”的语法结构（严重污染与威胁是否并列要件），以及第 2 句责令停止权限是否以第 1 句紧急状态为共同语境。
9. 第 542 条“退役前”阶段的起算点、退役费用“预提”与“列入投资概算或者生产成本”的关系，以及非重点设施场所是否参照适用。

**本地自检记录（作者侧）**

以下仅为本地执行结果，不构成独立法学复核或 CI 通过声明：

- `lake build CnLaw.Semantics.Ecology.EcologicalCode.HazardousWasteSupp`：构建成功（23 jobs），本模块无告警。
- `python3 scripts/semantic_coverage.py --law-id cn_07_001 --articles 528 545`：本模块登记第 531、532、533、535、536、539、540、541、542 条共 9 个条号、78 条公开定理。
- 12 处 `@[legal_source]` 引文逐条与 `_verify_new/src/第0531条.md` 至 `第0542条.md` 对应段落比对一致。
- 公理审计、语义架构门禁与文件卫生结果见仓库根目录 `DSH_RESULT.md`。
