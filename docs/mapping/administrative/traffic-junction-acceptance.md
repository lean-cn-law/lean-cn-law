# 道路交通法：路口与非机动车验收

## 范围与法源

本专题在借道、路口、车道与设施语义模型之上，完成交叉路口、信号设施与非机动车全套规则的验收与跨条文对照，涉及《中华人民共和国道路交通安全法》（2021 年修正，`cn_04_044`）第 25–28、38、57–60 条与《中华人民共和国道路交通安全法实施条例》（2017 年修订）第 38–43、51–52、68–74、77 条，并新登记道交法第 26、28 条的实质语义覆盖。

## 模块与核心定理映射

| 模块 | 覆盖条文 | 核心验收与代表定理 |
| --- | --- | --- |
| [`JunctionReview`](../../../CnLaw/Semantics/Administrative/RoadTraffic/JunctionReview.lean) | 条例 38–40、51–52、68–69、71–72、74、77 | 条例 38(2) 机动车灯兜底与行人色义（`fallback_iff`、`pedestrian_entry_iff`）、红灯中心线等候与车行道停留并行（`centre_wait_iff`）、圆饼红灯右转与本车道红灯并行（`red_lane_pair_iff`）、第 72 条“在道路上”前提（`rider_age_scope`、`rider_scope`）、机动车/非机动车左转中心点异侧（`centre_sides`）、条例 39/40 完整刻画（`crosswalk_complete`、`lane_complete`） |
| [`CycleAcceptance`](../../../CnLaw/Semantics/Administrative/RoadTraffic/CycleAcceptance.lean) | 法 57–60；条例 70–73 | 非机动车安全规定与分道/靠右（`lane_and_safety`、`speed_reference`）、条例 70(1) 横过违背与不便使用兜底重叠（`crossing_breaches`、`crossing_overlap`）、条例 70(2) 借道与 `Borrowing` 模型逐项对齐（`borrowing_iff`、`return_iff`、`pilot_alignment`）、毫米载物上限全称刻画（`cargo_limits`）、第 72/73 条与法 60 验收（`conduct72`、`cart60_iff`、`cart73_iff`） |
| [`MotorJunctionAcceptance`](../../../CnLaw/Semantics/Administrative/RoadTraffic/MotorJunctionAcceptance.lean) | 条例 38、51、52 | 绿灯放行与不妨碍直行（`green_release`）、圆饼红灯右转与方向红灯区分（`red_right`）、导向车道与右转排队（`guide_and_queue`、`right_queue_iff`）、第 51(3) 转向灯/夜间近光灯三种范围变体（`lighting_scope`、`left_lighting`）、第 51(7) 相对方向右让左独立性敏感分析（`opposing_scope`）及无灯控路口第 52 条验收（`gate52`、`direct52`） |
| [`CycleJunctionAcceptance`](../../../CnLaw/Semantics/Administrative/RoadTraffic/CycleJunctionAcceptance.lean) | 条例 68、69 | 条例 68/69 共享四项义务门控（`shared_scope`）、停止位置与本车道右转分支（`stop_positions`、`right_branches`）、条例 69(2) “慢行或者停车瞭望”句法歧义对照（`lookout_difference`）、同车道右转与停止信号并行（`same_rider`）及无控路口互让不可满足严格次序（`unresolved_iff`、`strict_order_impossible`） |
| [`SignalAcceptance`](../../../CnLaw/Semantics/Administrative/RoadTraffic/SignalAcceptance.lean) | 法 25–28、38；条例 41–43 | 全国统一信号与设施设置标准验收（`national_scope`、`installation_iff`、`change_iff`）、红绿黄灯基本含义（`colour_meanings`）、铁路道口防护（`rail_protection_iff`）、单位与个人擅自干预及路侧遮挡禁令（`intervention_iff`、`placement_iff`）、法 38 三级通行依据与路口对齐（`direction_iff`、`junction_alignment`、`compliance38`）及闪光黄灯/铁路道口信号验收（`arrows_complete`、`warning_iff`、`rail_complete`） |

## 建模边界与不作主张之处

- 所有并行触发结果（如 `centre_wait_iff`、`red_lane_pair_iff`、`right_queue_iff`、`crossing_overlap`）均仅说明两项条文字面触发同时成立，不裁决行政实务或司法中的最终优先顺序。
- 实施条例第 51(3) 的 `LightingScope` 变体、第 51(7) 的 `opposing51` 独立性开关及第 69(2) 的 `lookout69` 句法对照仅用于定位解释分歧的精确输入，不选定唯一有拘束力的解释。
- 实施条例第 38(2) 机动车信号灯兜底未导入第 39 条人行横道信号灯的“已进入继续通过或中心线等候”例外，该差异作为独立边界保留。

## 道路交通安全法登记定理

| 法条 | 核验问题 | 命名空间 | 定理 |
| --- | --- | --- | --- |
| 26 | 红绿黄灯的基本含义 | `CnLaw.Semantics.RoadTrafficSignalAcceptance` | `colour_meanings` |
| 28 | 擅自干预交通信号的适用范围 | `CnLaw.Semantics.RoadTrafficSignalAcceptance` | `intervention_iff` |
