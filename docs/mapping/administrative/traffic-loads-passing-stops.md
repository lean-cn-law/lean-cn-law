# 道路交通法：载运、故障、会车与临停

## 范围与法源

本专题覆盖《中华人民共和国道路交通安全法》（2021 年修正，`cn_04_044`）第 45–46、48–56 条（共 11 条）与《中华人民共和国道路交通安全法实施条例》（2017 年修订）第 47–50、53–67 条（共 19 条），复用 `Borrowing`、`Facilities`、`Indications` 与高速限速模块的既有接口。

## 模块与核心定理映射

| 模块 | 覆盖条文 | 核心语义与代表定理 |
| --- | --- | --- |
| [`Loads`](../../../CnLaw/Semantics/Administrative/RoadTraffic/Loads.lean) | 法 48–51；条例 54–55、83、85 | 载物质量/毫米高度/客车行李架上限、满员客车免票儿童 10% 上限、城市快速路货车附载作业人员重叠与摩托车禁载人（`ground_limit_iff`、`rack_breach_iff`、`full_coach_difference_iff`、`urban_expressway_overlap`、`truck_cap_boundary`） |
| [`Towing`](../../../CnLaw/Semantics/Administrative/RoadTraffic/Towing.lean) | 条例 56、61；法 67、68(2) | 挂车牵引条件、挂车禁载人的两种读法与小客车 700 kg 边界、软连接 4–10 m 开区间与制动失效硬连接、转向/照明/信号失效专用清障车要求（`trailer_carrying_people_forbidden`、`noncaravan_limit_iff`、`soft_distance_iff`、`failed_brakes_require_rigid`、`no_unlit_tow`、`specialist_necessary`） |
| [`Warnings`](../../../CnLaw/Semantics/Administrative/RoadTraffic/Warnings.lean) | 法 52；条例 57–60 | 故障与事故 50–100 m vs 高速 150 m 以外单标志不可兼得、九类转向灯方向、雾天双闪与近距禁远光/夜间交替远近光并行（`no_single_sign`、`expressway_distance_priority`、`fog_hazards_retained`、`beam_overlap`、`beam_pair_iff`） |
| [`Passing`](../../../CnLaw/Semantics/Administrative/RoadTraffic/Passing.lean) | 法 45；条例 47–50、53 | 排队缓行交替通行与每车道一辆蕴含、超车信号与让路、窄坡障碍会车双向先行冲突、150 m 改近光灯及掉头字面析取 vs 体系协调（`zipper_implies_alternation`、`no_horn_signal_iff`、`slope_overlap_iff`、`switch_threshold_iff`、`isolated_or_overlap`、`reconciled_excludes_ban`） |
| [`Special`](../../../CnLaw/Semantics/Administrative/RoadTraffic/Special.lean) | 法 53–55；条例 66–67 | 特种车辆紧急任务四项豁免与前款引用解析（`decide +kernel`）、受阻警报器三项禁鸣并行、清扫作业车不得逆行、拖拉机禁行与居住区低速避让（`siren_overlap_iff`、`emergency_exemption_iff`、`lane_exception_preserves_direction`、`tractor_expressway_consistency`、`local_posted_iff`） |
| [`Stops`](../../../CnLaw/Semantics/Administrative/RoadTraffic/Stops.lean) | 法 46、56；条例 62–65 | 铁路道口兜底、漫水路桥三态完整刻画、渡口待渡与上下船低速的五项三值事实、人行道禁停准用第 33 条引用解析（`decide +kernel`）、50 m 地标与 30 m 设施禁停边界、连续驾驶 4 小时/休息 20 分钟秒级边界及禁鸣区重叠（`rail_fallback_iff`、`flooded_passage_yes_iff`、`flooded_passage_no_iff`、`flooded_passage_unknown_iff`、`ferry_compliance_yes_iff`、`ferry_compliance_no_iff`、`ferry_compliance_unknown_iff`、`narrow_ban_iff`、`facility_ban_iff`、`facility_exception_preserves_landmark`、`rest_breach_iff`、`horn_overlap_iff`） |
| [`MotorReview`](../../../CnLaw/Semantics/Administrative/RoadTraffic/MotorReview.lean) | 条例 48、55–57、61–63、66 | 上/下坡障碍侧会车对照、故障拖曳与临时作业人员/挂车冲突、转向灯提前开启时序、未停稳开车门并行及 4 小时短休累加对照（`descending_overlap_iff`、`worker_during_recovery`、`trailer_during_recovery`、`timing_iff`、`roadside_overlap`、`short_break_difference`） |
| [`SpeedAcceptance`](../../../CnLaw/Semantics/Administrative/RoadTraffic/SpeedAcceptance.lean) | 法 42–43；条例 45–50 | 标志/默认/特殊限速全称验收、超车驶回严格时序、窄坡障碍双向先行严格次序不可满足及掉头/倒车多地点特征验收（`speed_duties`、`road_defaults`、`special_grounds`、`passing_order`、`slope_pair_iff`、`strict_order_impossible`、`turn_clear`、`reverse_clear`） |

## 建模边界与不作主张之处

- 所有长度/距离以毫米（`mm`）、质量以克（`g`）、驾驶与休息时长以秒（`s`）精确整数表示，不引入浮点舍入。
- 窄坡障碍双向先行冲突（`slope_overlap_iff`、`strict_order_impossible`）、高速单纯事故 150 m 延展（`distanceRule`）、城市快速路货车附载临时作业人员重叠（`urban_expressway_overlap`）及 4 小时短休累加对照（`short_break_difference`）均仅刻画字面触发或显式解释开关，不裁决执法或司法优先顺序。
- 掉头规则同时保留实施条例第 49 条第 2 款孤立析取（`literalUTurnPermission`）与体系协调读法（`harmonizedUTurnPermission`），两者均保留不得妨碍正常行驶车辆和行人通行的义务。
- 条例第 56 条把“挂车不得载人”写在第（二）项。主模型按广义读法约束所有可牵引车型，对照只约束小型载客汽车。货车牵引一辆设备合标、载质量与货车相等且载人的挂车时，广义读法不通过，窄义读法通过本条检查。例中换为小型载客汽车，二者均不通过，车型未知则均待核（`passenger_scope_split`）。单项通过不推出允许通行。表中法第 51 条属模块涉及范围，本次未单列覆盖登记。

## 道路交通安全法登记定理

| 法条 | 核验问题 | 命名空间 | 定理 |
| --- | --- | --- | --- |
| 45 | 每车道一辆依次通行蕴含交替通行 | `CnLaw.Semantics.RoadTrafficPassing` | `zipper_implies_alternation` |
| 46 | 铁路道口无信号且无人管理的条件 | `CnLaw.Semantics.RoadTrafficStops` | `rail_fallback_iff` |
| 48 | 公路法转引与安全影响的区分 | `CnLaw.Semantics.RoadTrafficLoads` | `highway_referral_independent` |
| 49 | 满载客车免票儿童计数差异 | `CnLaw.Semantics.RoadTrafficLoads` | `full_coach_difference_iff` |
| 50 | 货运机动车载客禁令与确需附载作业人员时的保护义务 | `CnLaw.Semantics.RoadTrafficLoads` | `freight_passenger_and_worker_iff` |
| 52 | 故障需停车排除时的双闪、移车、警示与报警条件 | `CnLaw.Semantics.RoadTrafficWarnings` | `breakdown_duty_iff` |
| 53 | 紧急任务车辆的豁免条件 | `CnLaw.Semantics.RoadTrafficSpecial` | `emergency_exemption_iff` |
| 54 | 作业车辆的分道例外与逆行限制 | `CnLaw.Semantics.RoadTrafficSpecial` | `lane_exception_preserves_direction` |
| 55 | 拖拉机的高速公路禁入规则 | `CnLaw.Semantics.RoadTrafficSpecial` | `tractor_expressway_consistency` |
| 56 | 临停妨碍车辆或行人通行与独立地点禁停条件 | `CnLaw.Semantics.RoadTrafficStops` | `combined_stop_ban_iff` |
