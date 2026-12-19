# 道路交通法：车道、行人与信号设施（T03 批次）

## 范围与法源

本批覆盖《中华人民共和国道路交通安全法》（2021 年修正，`cn_04_044`）第 25–37、39–41、58–66 条（共 25 条）与《中华人民共和国道路交通安全法实施条例》（2017 年修订）第 29–37、39–44、71–77 条（共 22 条），全部复用 T01 的三值 `Fact` 认识模型与 T02 的公共接口，不修改 T01/T02 既有文件。

## 模块与核心定理映射

| 模块 | 覆盖条文 | 核心语义与代表定理 |
| --- | --- | --- |
| `CnLaw.Semantics.Administrative.RoadTraffic.Lanes` | 法 35–37、39–41；条例 44 | 右侧通行、分道通行、专用车道排他、交通管理与交通管制、快慢车道借道超车与变道保护（`dedicated_exclusion`、`control_power_iff`、`notice_iff`、`lane_count_iff`、`borrowing_preserves_protection`） |
| `CnLaw.Semantics.Administrative.RoadTraffic.Pedestrian` | 法 61–66；条例 74–77 | 行人行走与过街层级、特殊人群带领与盲人避让、铁路道口通行、行人与乘车人禁止行为及列队每横列不超过 2 人（`facility_excludes_crosswalk_fallback`、`rail_fallback_iff`、`row_too_wide_iff`） |
| `CnLaw.Semantics.Administrative.RoadTraffic.Indications` | 法 25–27；条例 29–32、39–43 | 统一交通信号分类、设置标准与限制性变更公告、人行横道/车道/方向/闪光黄灯/铁路道口信号含义及与法 65 的联动（`restrictive_change_notice`、`unattended_requires_advance`、`red_options_iff`、`lane_no_simultaneous_permission_and_ban`、`rail_permission_iff`、`red_crosswalk_pair`、`red_rail_blocks_fallback`） |
| `CnLaw.Semantics.Administrative.RoadTraffic.Works` | 法 31–32、39；条例 35 | 非交通占用禁令、工程施工双前置同意、施工防护与完工验收、养护绕行/临时通道二选一、封路提前 5 日公告与法 39 一般公告对照（`reopening_iff`、`additional_consent`、`detour_alternatives`、`notice_boundary`、`emergency_does_not_cancel_general_trigger`） |
| `CnLaw.Semantics.Administrative.RoadTraffic.Facilities` | 法 28–30、33–34；条例 33–34、36–37 | 设施保护与视距遮挡、规划隐患报告、损毁警示修复与“前款”跨款引用解析、城市道路泊位施划主体差异、四类场所门前设施与危险路段防护（`police_response_iff`、`warning_preserves_repair`、`municipal_marking_iff`、`regulation_implies_law`、`marking_scope_difference_iff`、`improvement_iff`、`facility_citations_resolve`） |
| `CnLaw.Semantics.Administrative.RoadTraffic.NonMotorUse` | 法 58–60；条例 71–73 | 电动自行车与轮椅车非机动车道内 15 km/h 限速与借道适用边界、非机动车停放与载物毫米上限、12/16 周岁驾驶年龄与 2 人以上骑行、畜力车离开拴系与 4 米窄路禁超车（`speed_violation_iff`、`borrowing_scope_boundary`、`no_parking_place_iff`、`bicycle_lateral_breach`、`underage_iff`、`multiple_riders_iff`、`joint_compliance_iff`、`narrow_road_iff`） |
| `CnLaw.Semantics.Administrative.RoadTraffic.WalkingAcceptance` | 法 61–66；条例 74–77 | 行人过街设施与人行横道在法 62 与条例 75 下的精确路径差异（`choice_difference`、`choice_inclusion`）、特殊人群带领与铁路兜底（`escort_cases`、`rail_cases`）及禁止行为与列队宽度全称验收（`conduct_cases`、`formation_cases`） |
| `CnLaw.Semantics.Administrative.RoadTraffic.LaneAcceptance` | 法 35–37、39–41；条例 44 | 分道与专用车道违背（`role_space`、`dedicated_iff`）、列举与兜底管理措施及提前公告时序（`management_iff`、`notice_order`）、交通管制事由（`control_iff`）及借用快速车道与专用车道禁入的假设性重叠（`borrowing_overlap_iff`） |

## 建模边界与不作主张之处

- 各模块均仅按条文字面触发独立判定，不以单条否定结果推出整体合规。
- 实施条例第 35 条第 2 款紧急封路豁免仅针对“提前 5 日”规则，不自动取消道交法第 39 条直接决定的提前公告触发（`emergency_does_not_cancel_general_trigger`），两条款由各自法定主体分别评估。
- 道交法第 58 条 15 km/h 限速在字面上限定于“在非机动车道内行驶时”，借用相邻机动车道期间不触发该字面条件（`borrowing_scope_boundary`），不由此推定借道期间不受其他限速或安全规范约束。
- 实施条例第 75 条下行人过街设施优先于人行横道，与道交法第 62 条“人行横道或者过街设施”并列措辞的精确差异已在 `choice_difference` 中刻画。
