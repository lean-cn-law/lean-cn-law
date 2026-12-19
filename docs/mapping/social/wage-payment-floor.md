---

## 工资分配、最低工资与工资支付保障

[《中华人民共和国劳动法》](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/201912/t20191219_1309776.html) · cn_06_010 · 2018 年修正版自 2018-12-29 施行 · 核对日 2026-12-18

固定镜像 `corpus/labor_law.md` 载明 1994-07-05 通过、2018-12-29 修正并施行。本专题只取第46、48、50、51、91条，所引原文均为该镜像中的条文本句。

模块与命名空间 `CnLaw.Semantics.Social.WagePaymentFloor.WageGuarantees`

| 条款 | 前提、结论与边界 | 定理 |
| --- | --- | --- |
| 46.1 | 同一可比工资事项同工且报酬差别无正当依据，才确认违反同工同酬。同工不成立或差别有依据时明确否定（不违反），即使另一项未核实亦然；只有两者均无明确否定且至少一项未核实时才未定。不把“同工同酬”读成一切工资绝对相等。 | `equal_pay_iff`, `equal_pay_negated_iff`, `equal_pay_undetermined_iff`, `equal_pay_boundaries` |
| 48.1 | 最低工资具体标准由省、自治区、直辖市人民政府规定并报国务院备案；列举映射为省、自治区、直辖市三类。列明主体制定而确定未备案时确认程序违反，已备案不违反，未核实未定；未给主体（不属列明范围或不明，输入 none）时无论备案状态为已备案、未备案还是未核实，均为未定。 | `procedure_boundaries`, `procedure_unknown`, `procedure_established_iff`, `procedure_negated_iff`, `procedure_undetermined_iff` |
| 48.2 | 实付工资低于当地有效最低工资标准即违反；等于或高于标准不违反（“不得低于”含等于，多付 1、2 及以上均不违反，不会转为未定）。标准或实付额不明时未定。只比较同一工资期间，不判断哪些项目计入最低工资。 | `minimum_wage_strict_iff`, `minimum_wage_negated_iff`, `minimum_wage_undetermined_iff`, `minimum_wage_not_below`, `minimum_wage_trichotomy`, `minimum_wage_boundaries` |
| 50 | 未以货币形式、未按月支付、未支付给劳动者本人、存在克扣或无故拖欠，任一确认即违反；全部排除才不违反；只有在无任何一项确认触发且至少一项未核实时才未定。五项均为肯定事实，克扣与无故拖欠须另有证据，不能以“未证明合法”替代。 | `payment_violation_iff`, `payment_negated_iff`, `payment_undetermined_iff`, `payment_form_boundaries`, `payment_unknown_boundaries` |
| 51 | 法定休假日、婚丧假、依法参加社会活动三类期间任一成立即属应支付工资范围，与是否已付无关（义务列不因事后支付而消失）；在范围内且确定未支付工资才确认违反；已付则违反列为否。三类均不成立时本款不适用。 | `paid_leave_scope_iff`, `paid_leave_obligation_iff`, `paid_leave_obligation_negated_iff`, `paid_leave_obligation_undetermined_iff`, `paid_leave_obligation_independent_of_payment`, `paid_leave_violation_established_iff`, `paid_leave_violation_negated_iff`, `paid_leave_violation_undetermined_iff`, `paid_leave_boundaries`, `paid_leave_unknown_boundaries` |
| 91 | 第（一）至（四）项任一侵害情形成立，即触发劳动行政部门责令支付工资报酬、经济补偿；是否并处赔偿金为裁量事项，模型输出的是裁量入口而非必罚结论。四项全排除才不触发；无任何一项确认成立且至少一项未决时才未定。 | `remedy_trigger_iff`, `remedy_trigger_negated_iff`, `remedy_trigger_undetermined_iff`, `remedy_damages_track_trigger`, `remedy_boundaries` |

第48条第1款将标准数额留给省级人民政府并按第49条因素确定，本专题不核数额是否适当，也不模型化第49条。第50条的代扣代缴等合法扣除、拖欠的正当理由另属《工资支付暂行规定》等规范，模型不代为判定；明显低于最低工资、拒付加班工资等分别见他处。第44条延长工作时间的 150%、200%、300% 工资标准及第41条加班上限已有既有专题（`CnLaw.Semantics.Social.LaborContract.Overtime` 与 `OvertimeHoursCap`），本专题不重复纳入，也不从第51条推出加班工资标准。第46条第2款、第48条第1款前段的原则性表述未模型化。

第91条四个列举项各自以条文原句作支撑引用；模型只核触发条件与责令支付职责，不计算工资报酬、经济补偿金额，不判断劳动行政部门是否行使赔偿金裁量，不处理第90条违法延长工时等其他责任。条文抽取结果与模型的独立对照、法学复核均待开展。

三态取值说明：明确确认（是）为 `.established`，明确否定（否）为 `.negated`，未核实为 `.undetermined`。条文中的“任一”“全部”按强三值逻辑处理：合取中出现明确否定即为否定，析取中出现明确确认即为确认；“未定”只保留在没有明确否定（合取）或没有明确确认（析取）而仍有未核实项的格子。上述各条的 `*_negated_iff` 与 `*_undetermined_iff` 定理逐格给出三态分界。
