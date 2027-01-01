# 道路交通法：速度、车距和高速通行

## 范围与法源

本专题覆盖《中华人民共和国道路交通安全法》（2021 年修正，`cn_04_044`）第 42–43、67–69 条（共 5 条）与《中华人民共和国道路交通安全法实施条例》（2017 年修订）第 45–46、78–85 条（共 10 条），复用 `Borrowing` 的三值 `Fact` 认识模型与 `Lanes` 接口。

## 模块与核心定理映射

| 模块 | 覆盖条文 | 核心语义与代表定理 |
| --- | --- | --- |
| [`Following`](../../../CnLaw/Semantics/Administrative/RoadTraffic/Following.lean) | 法 43 | 同车道紧急制动安全距离与四项禁止超车情形（`distance_insufficient_iff`、`measured_gap_at_or_above_iff`、`oncoming_meeting_suffices`、`emergency_task_is_required_for_item_three`） |
| [`Speed`](../../../CnLaw/Semantics/Administrative/RoadTraffic/Speed.lean) | 法 42；条例 45–46 | 标志/标线限速、无标志标线默认时速（30/40/50/70 km/h）、五类特殊情形 30/15 km/h 与 50 米能见度边界（`at_or_below_ceiling_iff`、`within_two_candidate_ceilings_iff`、`visibility_condition_iff`、`marking_disables_default_limits`） |
| [`Expressway`](../../../CnLaw/Semantics/Administrative/RoadTraffic/Expressway.lean) | 条例 78–81 | 高速车型最高速（120/100/80）、分车道最低速（110/100/90/60）、匝道进出、常规车距（含恰好 100 km/h 未规定端点）与三级低能见度规则（`speed_range_iff`、`ordinary_gap_boundary`、`poor_visibility_retains_high_speed_gap`、`visibility_tiers_iff`） |
| [`ExpresswayAccess`](../../../CnLaw/Semantics/Administrative/RoadTraffic/ExpresswayAccess.lean) | 法 67、69；条例 82–85 | 高速禁入主体与设计时速 70 km/h、120 km/h 标志上限、禁止拦截检查、五项禁行与应急车道例外、城市快速路参照适用（`design_speed_prohibition_iff`、`posted_ceiling_prohibition_iff`、`emergency_lane_use_depends_on_emergency`） |
| [`ExpresswayIncident`](../../../CnLaw/Semantics/Administrative/RoadTraffic/ExpresswayIncident.lean) | 法 68 | 高速故障准用第 52 条跨条引用解析（`decide +kernel`）、150 米以外警示标志、人员转移至右侧路肩/应急车道、救援车/清障车拖曳（`incident_citations_resolve`、`warning_distance_iff`、`towing_trigger_iff`） |
| [`SpeedReview`](../../../CnLaw/Semantics/Administrative/RoadTraffic/SpeedReview.lean) | 法 42–43、68；条例 44–46、79、81–82、85 | 夜间仅标线双定性义务（`night_marking`）、路口借道与禁超车独立性（`junction_borrowing`）、驶离降速时序（`exit_order`）、恰好 50 米能见度下条例 46(3) 与 81(2) 精确数值分歧（`special_weather_difference`）及城市快速路车距跳变（`section_reference`、`urban_gap_switch`） |
| [`HighwayAcceptance`](../../../CnLaw/Semantics/Administrative/RoadTraffic/HighwayAcceptance.lean) | 法 67–69；条例 78–85 | 低能见度分档车距与累计车距差异（`reading_difference`、`equality_gap`、`fast_gap_agreement`）、车道上下限兼容性（`compatible_lane`）、低能见度暂停常规 60 km/h 下限（`retained_minimum`）、拦截检查例外与故障广义警示对照（`inspection_exception`、`warning_difference`、`breakdown_response`） |

## 建模边界与不作主张之处

- 所有速度以米/小时（`m/h`）、能见度与车距以毫米（`mm`）精确整数表示，不引入浮点舍入。
- 实施条例第 80 条在恰好每小时 100 公里处保留为 `.exact100Unspecified`，不擅自归入“超过”或“低于”任一分支。
- `special_weather_difference`（恰好 50 米能见度、30–40 km/h）与 `reading_difference`（低能见度 50–100 m 车距分档与累计读法差异）仅刻画条文字面边界，不裁决执法或司法优先顺序。
- 实施条例第 85 条第 1 款将本节规则参照适用于城市快速路，道交法第 67–69 条的法律条款仍按字面限定于高速公路（`Road.expresswayScope`）。

## 道路交通安全法登记定理

| 法条 | 核验问题 | 命名空间 | 定理 |
| --- | --- | --- | --- |
| 42 | 夜间限速标线与安全车速、减速义务 | `CnLaw.Semantics.RoadTrafficSpeedReview` | `night_marking` |
| 43 | 同车道跟车距离不足的条件 | `CnLaw.Semantics.RoadTrafficFollowing` | `distance_insufficient_iff` |
| 67 | 其他机动车的设计最高时速门槛 | `CnLaw.Semantics.RoadTrafficExpresswayAccess` | `design_speed_prohibition_iff` |
| 68 | 专用救援车或清障车的使用条件 | `CnLaw.Semantics.RoadTrafficExpresswayIncident` | `towing_trigger_iff` |
| 69 | 高速公路拦截检查的紧急公务例外 | `CnLaw.Semantics.RoadTrafficHighwayAcceptance` | `inspection_exception` |
