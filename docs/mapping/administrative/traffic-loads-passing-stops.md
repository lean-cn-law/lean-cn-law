# 道路交通法：载运、故障、会车与临停（T06 批次）

## 范围与法源

本批覆盖《中华人民共和国道路交通安全法》（2021 年修正，`cn_04_044`）第 45–46、48–56 条（共 11 条）与《中华人民共和国道路交通安全法实施条例》（2017 年修订）第 47–50、53–67 条（共 19 条），复用 T01、T03 与 T05 既有接口，不修改 T01–T05 既有文件。

## 模块与核心定理映射

| 模块 | 覆盖条文 | 核心语义与代表定理 |
| --- | --- | --- |
| `CnLaw.Semantics.Administrative.RoadTraffic.Loads` | 法 48–51；条例 54–55、83、85 | 载物质量/毫米高度/客车行李架上限、满员客车免票儿童 10% 上限、城市快速路货车附载作业人员重叠与摩托车禁载人（`ground_limit_iff`、`rack_breach_iff`、`full_coach_difference_iff`、`urban_expressway_overlap`、`truck_cap_boundary`） |
| `CnLaw.Semantics.Administrative.RoadTraffic.Towing` | 条例 56、61；法 67、68(2) | 挂车牵引条件与小客车 700 kg 边界、软连接 4–10 m 开区间与制动失效硬连接、转向/照明/信号失效专用清障车要求（`noncaravan_limit_iff`、`soft_distance_iff`、`failed_brakes_require_rigid`、`no_unlit_tow`、`specialist_necessary`） |
| `CnLaw.Semantics.Administrative.RoadTraffic.Warnings` | 法 52；条例 57–60 | 故障与事故 50–100 m vs 高速 150 m 以外单标志不可兼得、九类转向灯方向、雾天双闪与近距禁远光/夜间交替远近光并行（`no_single_sign`、`expressway_distance_priority`、`fog_hazards_retained`、`beam_overlap`、`beam_pair_iff`） |
| `CnLaw.Semantics.Administrative.RoadTraffic.Passing` | 法 45；条例 47–50、53 | 排队缓行交替通行与每车道一辆蕴含、超车信号与让路、窄坡障碍会车双向先行冲突、150 m 改近光灯及掉头字面析取 vs 体系协调（`zipper_implies_alternation`、`no_horn_signal_iff`、`slope_overlap_iff`、`switch_threshold_iff`、`isolated_or_overlap`、`reconciled_excludes_ban`） |
| `CnLaw.Semantics.Administrative.RoadTraffic.Special` | 法 53–55；条例 66–67 | 特种车辆紧急任务四项豁免与前款引用解析（`decide +kernel`）、受阻警报器三项禁鸣并行、清扫作业车不得逆行、拖拉机禁行与居住区低速避让（`siren_overlap_iff`、`emergency_exemption_iff`、`lane_exception_preserves_direction`、`tractor_expressway_consistency`、`local_posted_iff`） |
| `CnLaw.Semantics.Administrative.RoadTraffic.Stops` | 法 46、56；条例 62–65 | 铁路道口兜底、人行道禁停准用第 33 条引用解析（`decide +kernel`）、50 m 地标与 30 m 设施禁停边界、连续驾驶 4 小时/休息 20 分钟秒级边界及禁鸣区重叠（`rail_fallback_iff`、`narrow_ban_iff`、`facility_ban_iff`、`facility_exception_preserves_landmark`、`rest_breach_iff`、`horn_overlap_iff`） |
| `CnLaw.Semantics.Administrative.RoadTraffic.MotorReview` | 条例 48、55–57、61–63、66 | 上/下坡障碍侧会车对照、故障拖曳与临时作业人员/挂车冲突、转向灯提前开启时序、未停稳开车门并行及 4 小时短休累加对照（`descending_overlap_iff`、`worker_during_recovery`、`trailer_during_recovery`、`timing_iff`、`roadside_overlap`、`short_break_difference`） |
| `CnLaw.Semantics.Administrative.RoadTraffic.SpeedAcceptance` | 法 42–43；条例 45–50 | 标志/默认/特殊限速全称验收、超车驶回严格时序、窄坡障碍双向先行严格次序不可满足及掉头/倒车多地点特征验收（`speed_duties`、`road_defaults`、`special_grounds`、`passing_order`、`slope_pair_iff`、`strict_order_impossible`、`turn_clear`、`reverse_clear`） |

## 建模边界与不作主张之处

- 所有长度/距离以毫米（`mm`）、质量以克（`g`）、驾驶与休息时长以秒（`s`）精确整数表示，不引入浮点舍入。
- 窄坡障碍双向先行冲突（`slope_overlap_iff`、`strict_order_impossible`）、高速单纯事故 150 m 延展（`distanceRule`）、城市快速路货车附载临时作业人员重叠（`urban_expressway_overlap`）及 4 小时短休累加对照（`short_break_difference`）均仅刻画字面触发或显式解释开关，不裁决执法或司法优先顺序。
- 掉头规则同时保留实施条例第 49 条第 2 款孤立析取（`literalUTurnPermission`）与体系协调读法（`harmonizedUTurnPermission`），两者均保留不得妨碍正常行驶车辆和行人通行的义务。
