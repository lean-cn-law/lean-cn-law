## 机动车变更登记时，哪些情况还须交验车辆？

模块 `CnLaw.Semantics.Administrative.RoadTraffic.VehicleProcedure`，命名空间 `CnLaw.Semantics.Administrative.RoadTraffic.VehicleProcedure`。

[《道路交通安全法实施条例》第二章第一节，2017 年 10 月 7 日修订](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_92d27a3736be4585af2357930349374c.html) · [锁定原文](../../../corpus/road_traffic_safety_law_impl.md#L21-L121) · [Lean](../../../CnLaw/Semantics/Administrative/RoadTraffic/VehicleProcedure.lean)

换发动机时，既要交验车辆，也要交安检合格证明。因质量问题由制造厂更换整车时，这两项中只要求交验车辆。所有人住所跨辖区迁移时，第 6 条第 2 款没有要求这两项额外手续。三种情形仍须提交共同材料。

| 条款 | 核对条件 | 定理 |
| --- | --- | --- |
| 4 | 注册、变更、转移、抵押和注销共五类登记。 | `registration_exhaustive` |
| 5(1, 3) | 初领号牌和行驶证核对住所地。非免检车型另查合格证明缺失。 | `initial_office_iff`、`initial_proof_missing_iff` |
| 6 | 区分交验、附加安检证明及辖区内迁居等备案。迁入迁出仍属变更。 | `change_requirements`、`change_contrast`、`filing_required_iff` |
| 7(2) | 转移登记须交验车辆，并有当事人身份、转移证明、登记证书和行驶证四类材料。 | `transfer_file_iff` |
| 8 | 所有人抵押时核对该车登记机关。 | `mortgage_office_iff` |
| 9 | 强制报废通知按期满前两个公历月定位，月份序号不足时不截断为零。灭失注销另查身份证明和交回登记证书。 | `notice_exact`、`notice_origin`、`loss_cancellation_iff` |
| 10 | 材料齐全有效仍须排查法定机关依法查封或扣押。任一项确定成立即阻却登记，另一项可以待核。 | `registration_bar_iff`、`on_site_duty_iff`、`seizure_controls` |
| 11 | 补发按收到申请起算，档案核实不重置起点。比较第 15 日和第 16 日，缺少日数保留待核。 | `replacement_deadline`、`replacement_boundary` |
| 12 | 税务部门、保险机构在交管办公场所集中办理相关事项的许可。 | `central_service_iff` |
| 13(1, 3) | 分别检查指定车型后部放大牌号和车身标识或广告影响安全驾驶。 | `rear_number_breach_iff`、`marking_breach_iff` |
| 14 | “用于公路营运的”只限制载客汽车，还是也限制重型载货汽车和半挂牵引车？在分步实施已适用且后两类车辆不用于公路营运时，前一读法肯定、后一读法否定。两种候选解释（`passengerQualifier`、`allVehiclesQualifier`）均待核实，仅在分步实施已适用时比较候选主张。`recorderScope` 对全部 81 组输入分别刻画肯定、否定和其余待核状态。 | `recorder_status_iff`、`recorder_qualifier`、`recorder_phase` |
| 15(1) | 安检机构实施检验时未遵守国家检验标准。 | `test_standard_breach_iff` |
| 16 | 在注册后各整月对应日逐档证明五类车辆的全部间隔，不推断月内日期。分别核对 48、60、72、120、180 月及其后一月。营运机动车同一规定期限内已检合格的，另查不再重复检验。 | `interval_range`、`inspection_bands`、`interval_endpoints`、`no_repeat_iff` |
| 17 | 已注册车辆行驶证登记内容与实车不符或未依规提供交强险凭证，任一项足以不予通过。排除这两项仍不能推定合格。 | `refuse_pass_iff`、`refusal_with_unknown` |
| 18 | 核对四类特种车、标志图案或警报器灯具事项及国务院公安部门的制定权限。 | `equipment_rule_scope_iff` |

以上只核对所列条件。第 16 条输出该版条例中的间隔月数，不推算个车到期日或后续改革下的实际上线安排。第 14 条保留两种读法，未据此判定个车违法。事实待核与明确否定分别处理。
