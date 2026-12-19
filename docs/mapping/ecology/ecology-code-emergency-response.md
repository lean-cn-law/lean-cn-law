## 突发生态环境事件应对：第120–126条

[《中华人民共和国生态环境法典》](https://ecro.mee.gov.cn/fgbz/fl/202604/t20260416_1148993.html)（`cn_07_001`）于 2026-03-12 通过、2026-08-15 施行。本专题覆盖第一编“突发生态环境事件应对”第120–126条，所引原文逐字核对固定镜像 `lexifina/china-law@8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f` 的 `法律/生态环境法典/第0120条.md` 至 `第0126条.md`，并与生态环境部公布文本对照；第118条分级标准、第119条责任体系仅作背景。第137–146条信息公开另见既有专题，本文件不重复。

模块 `CnLaw.Semantics.Ecology.EcologicalCode.EmergencyResponse`，命名空间 `CnLaw.Semantics.Ecology.EcologicalCode.EmergencyResponse`。

| 条款 | 判断与边界 | 定理 |
| --- | --- | --- |
| 120 | 生态环境、应急管理及“等有关部门”均须落实密切配合、信息共享、协调联动、共同应对四项。其他部门是否属于“等有关部门”须外部核定；该条只设协同职责，不授予单独指挥、处罚或许可权限。 | `coordination_iff` |
| 121(1) | 企业、事业单位和其他生产经营者同时负完善风险防控措施、开展隐患排查、及时消除隐患三项义务。证据未核时保持未定；未履行该义务不直接推出处罚。 | `riskPrevention_iff` |
| 121(2) | 应急准备段分别核对储备物资装备、定期演练、做好应急准备；事故响应段在“发生或者可能发生”任一成立时触发，立即处理、切断或控制污染源、防止危害扩大、通报可能受害者、向有关部门报告、接受调查处理六项并列。可能发生与已经发生择一即可，不折算固定时限。 | `emergencyPreparation_iff`, `incidentResponse_iff`, `possible_incident_triggers` |
| 122 | 在自然灾害、事故灾难、公共卫生事件任一应急处置过程中，各级人民政府及其有关部门、企业事业单位和其他生产经营者均须采取必要措施，避免或者减少对生态环境的危害。三类事件不限于突发生态环境事件本身；避免或减少的选择关系与“避免优先”读法并列保留，均未核验。 | `harmReduction_iff`, `harmCandidates_disagree_and_pending` |
| 123(1) | 国务院须组织制定并组织实施国家预案；县级以上地方人民政府须制定本行政区域预案并按照规定备案。条文未明示备案接收机关，向上一级人民政府备案与向生态环境主管部门备案作为两项候选读法并列，均未核验，不设默认路线。 | `planSubjects_complete`, `nationalPlan_iff`, `localPlan_iff`, `localPlanCandidates_disagree_and_pending` |
| 123(2) | 企业事业单位和其他生产经营者须按国家规定制定预案，并报生态环境等有关部门备案；“按照”“备案”事实分别认定。 | `enterprisePlan_iff` |
| 124(1) | 县级以上人民政府须建立监测预警机制、制定预警方案；生态环境受到损害且可能影响公众健康和生态安全时，依法及时发布预警信息并启动应急措施。依法发布的权限依据按“本章自身授权”与“须另有其他法律授权”两项候选读法并列，均未核验。 | `monitoringWarning_iff`, `warningBasisCandidates_disagree_and_pending` |
| 124(2) | 生态环境主管部门须收集、分析和研判风险信息；经研判可能发生时向本级人民政府提出预警信息发布建议。主管部门在章内不因此取得直接发布预警的权限；其他法律另有授权的另核。 | `riskJudgment_iff`, `ecology_department_warning_boundary` |
| 125(1) | 涉及或者可能涉及相邻行政区域时，事发地人民政府及其生态环境主管部门须及时通报相邻行政区域同级人民政府及其生态环境主管部门；两种触发任一成立，两个对象均须覆盖。 | `crossBorderScope_iff`, `crossBorderNotice_iff` |
| 125(2) | 接到通报的人民政府须按国家规定及时启动应急响应并采取应急联动措施；接到通报为前提，国家规定与及时标准不折算固定时限。 | `receivingResponse_iff` |
| 126(1) | 应急处置结束后，有关人民政府须立即组织评估生态环境影响和损失，并及时公布评估结果。“有关人民政府”按仅限事发地人民政府与包括其他有关人民政府两项候选读法并列，均未核验。 | `postEventAssessment_iff`, `assessmentCandidates_disagree_and_pending` |
| 126(2) | 评估结果须作为调查处理、损害赔偿、生态修复等的重要依据；“等”保留开放范围，其他用途由外部核定。 | `assessmentUse_iff` |

**公权力与私人边界。** 本章公权力职责与权限逐项列入 `chapterBasis`，并按“法无授权不可为”设置“其他法律另有授权”的外部依据：未明示主体—事项组合且无其他法律依据时，不得以本章为依据行使（`publicAuthority_iff`、`public_authority_requires_basis`、`private_public_power_requires_other_law`）。对私人主体，本章只设积极义务，没有禁止规范；按“法无禁止皆可为”设置“其他法律另有禁止”的外部限制（`privatePermitted_iff`），第121–123条积极义务不因此免除。两项均为审查口径，不是本章明文条文；不存在具体冲突的，不据此认定立法缺陷。

**读法与证据状态。** 上述四项候选分歧均以 `Interpretation.Candidate` 并列，状态为 `unverified`，均不进入现行规则集；定理只证两项读法在合成事实上结论相反，不宣布任一解释已获采纳。事实未核定或证据冲突时使用 `FactStatus.undetermined`，不从“未证明”推出“不存在”或“已违反”。本法源未纳入独立固定全文核验库，逐字引文以固定镜像锚点为准；规范对照与法学复核仍待独立审查。
