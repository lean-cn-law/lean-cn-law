## 发现事故隐患后，谁应报告、谁可撤离、何时可以停电？

[《中华人民共和国安全生产法》](https://www.mem.gov.cn/fw/flfgbz/fg/202107/t20210716_416558.shtml)（`cn_06_016`）自 2002-11-01 施行，[2021-06-10 修正内容自 2021-09-01 生效](https://www.mem.gov.cn/hd/gzly/lyhf/202110/t20211013_399934.shtml)。[2026-11-06 修改决定](https://www.sh.msa.gov.cn/hsfg/content.jspx?cid=5FF7C5BF513041BEE0630B4F0AC65B5F)自公布之日起施行，未改动本专题所引条款。

2026-12-17 核对应急管理部文本，所引文字与固定镜像 `lexifina/china-law@8cfb75cf/法律/安全生产法` 一致。第 65 条引导句末尾，官网用半角冒号，镜像用全角冒号。本专题仅引第 1 款第 3 项中的两个分句。

模块 `CnLaw.Semantics.Social.WorkplaceSafety.HazardResponse`，命名空间 `CnLaw.Semantics.WorkplaceSafety.HazardResponse`。每次判断针对同一事件及相应主体。未核定或证据矛盾的事实填未定。否定仅指所查条件不成立，不能据此推断免责。

| 条款 | 事实与法律效果 | 证明 |
| --- | --- | --- |
| 46(1)–(2) | 安全生产管理人员检查发现问题且不能处理，应及时报告本单位有关负责人。就重大事故隐患，已经依前款报告而负责人未及时处理，才触发本款向主管监管部门报告的许可。仅有内部报告义务不证明已经报告。 | `internal_trigger`、`escalation_iff`、`duty_without_report`、`internal_report_status`、`escalation_status` |
| 55(1) | 从业人员发现直接危及人身安全的紧急情况即可停工。撤离另查事前采取可能的应急措施这一要求是否满足。没有可行措施时如何认定，留给个案核实。 | `stop_and_leave`, `escape_status` |
| 55(2) | 在前款紧急情况下，单位不得因停工或采取紧急撤离措施降低工资、福利等待遇或解除与该人员订立的劳动合同。两种后果分别核因果。未确认关系或行为时两项均未定。 | `evacuation_protection`、`stop_protection`、`inconsistent_cause` |
| 59 | 发现事故隐患或其他不安全因素，应立即向现场安全生产管理人员或本单位负责人报告。任一途径即可。 | `immediate_routes`, `worker_report_status` |
| 61 | 对单位使用的被派遣劳动者，同时适用第 55 条停工权与第 59 条报告义务，各自核实触发事实。派遣路径不能确认时两项均未定。 | `dispatched_duties` |
| 65(1)(3) | 重大隐患排除前或排除中无法保证安全，监管部门须责令撤出危险区域人员并责令暂时停产停业或停止使用相关设施、设备。恢复须排除隐患并经审查同意。声称未排除却已有排除后同意，结果未定。 | `unsafe_major`、`recovery_review`、`orders_status`、`resumption_status` |
| 70(1) | 主管部门对重大隐患依法作出停产停业、停止施工或停止使用相关设施或设备决定。单位拒不执行且有事故现实危险，保证安全并经本部门主要负责人批准，才可采取通知停电措施。另查向供电单位发出书面通知。 | `power_iff`、`outside_order`、`power_status` |
| 70(2) | 对生产经营单位，通知至停电按完整小时计，通常至少提前 24 小时。未提前记 0，0 和 23 不足，24 和 25 达标。危及生产安全的紧急情形只免提前量。其余条件齐备而时长不明时，除非例外已确认，否则未定。 | `advance_iff`、`notice_boundary`、`cutoff_iff`、`urgent_limit`、`missing_lead` |

第 55 条第 2 款的紧急撤离性质独立取证。第 1 款措施情况不明时，不据此否定保护。第 65 条命令义务不证明第 70 条决定已作出，事故现实危险也不自动满足紧急例外。不判断其他强制措施、解除措施或处罚。第 24 条机构与人员配备沿用既有 [人数与行业判断](../../../CnLaw/Semantics/Social/CareAndAccess/Work.lean#L118)，不重复登记。

### 第 46 条第 1 款内部报告义务与第 2 款外部报告许可的模型对照（10 条纯定理）

模块末尾 `InternalReportEscalationBridge` 段对照同一第 46 条相邻两款的两模型：`internalReport`（第 1 款，`scope` 即 `manager` 主体门控确认时取「发现槽 `a` 与不能处理 `b.not`」合取，`.established` 表示内部报告义务触发）与 `escalation`（第 2 款，门控确认时取「触发槽 `a`、已依前款报告 `r`、负责人未及时处理 `t.not`」合取，`.established` 表示向主管监管部门报告的许可命中）。

核心防误读点：第 1 款判 `.established` 只说明「内部报告义务已触发」，不等于「已经实际报告」；第 2 款的 `r`（依前款报告）是独立程序事实槽，`internalReport` 不读取 `r`，两者结论不能互相推定。并且第 1 款「能否处理」槽 `b`（管理人员能否自行处理）与第 2 款「负责人及时处理」槽 `t` 属于不同主体的事实维度，也不可混同。

10 条纯定理直接引用两模型既有 `expected`（不改既有模型、定义或投影，零新增导入、覆盖分片或生成文件），覆盖全部 `3^5 = 243` 组五槽三值输入（先经 Python 按强克莱尼语义全域断言，再由 Lean `decide` 证成）：

- 展开与三态充要：`bridge_ir_reduce`、`bridge_es_reduce`、`bridge_ir_established_and_negated_iff`、`bridge_es_established_and_negated_iff`、`bridge_ir_undetermined_iff`。
- 并存与互证边界：`bridge_ir_es_both_established_iff`（同时成立的五槽充要）、`bridge_ir_established_es_not_established_iff`（第 1 款成立但第 2 款未判成立的充要）、`bridge_ir_established_es_negated_iff`（第 1 款成立与第 2 款否定并存的充要：`r` 否定或 `t` 成立）、`bridge_es_established_ir_not_established_iff`（第 2 款成立但第 1 款未成立 iff `b ≠ .negated`）、`bridge_ir_negated_es_established_iff`（第 1 款否定与第 2 款成立并存的五槽充要）。

口径披露：共享参数 `m` 是两模型同一维度的管理人员主体门控；共享变量 `a` 仅数学对齐 `internalReport` 的「发现安全问题」槽与 `escalation` 的「发现重大事故隐患」槽，**不主张「安全问题」与「重大事故隐患」外延相同**（后者窄于前者，实际映射需由外部事实确认）；`b`、`r`、`t` 各自独立进入对应模型。版别键均为 `2021-09-01`。


### 迟报后，实际接报的人还需要及时处理吗？

模块 `CnLaw.Semantics.Social.WorkplaceSafety.HazardResponseDuties`，命名空间 `CnLaw.Semantics.Social.WorkplaceSafety.HazardResponseDuties`。第 55、59 条沿用上文的从业人员规则。原文对照以修正日 `2021-06-10` 定位固定文本，原规则以施行日 `2021-09-01` 标记该次修正。个案另核第 2 条适用范围及第 61 条派遣用工关系。

| 条款 | 如何判断 | 证明 |
| --- | --- | --- |
| 55(1) | 按原文顺序分别核对停工权和撤离权。从业人员已发现法定紧急情况而事先措施待核时，停工权成立，撤离权待核。 | `rights_status` |
| 55(2) | 在前款紧急情况下实际停工或采取紧急撤离措施，分别核实单位是否因此减待遇或解约。仅有撤离权不足以证明曾经撤离。 | `reprisal_status` |
| 59 前段 | 从原文词项中分别取出两类发现事实和两个报告去向。一条立即报告路径成立时，另一条待核不影响履行判断。 | `reporting_status` |
| 59 后段 | 结合前段所列的两个报告去向，逐人核实接报人的两种身份。两者均排除时，本条处理义务不触发。身份待核时，义务与履行均待核。 | `handling_status` |
| 59 后段 | 确认处理义务须同时满足三个条件。该人是现场安全生产管理人员或本单位负责人，报告人和事项符合本条，该人实际收到该报告。三者齐备即触发。两种身份都不具备的普通同事是否另负义务，须另查依据。 | `recipient_qualification` |
| 59 前后段 | 从业人员迟报其他不安全因素，两类法定接报人中实际收到报告的人仍须及时处理。立即报告本身不能证明该人已收到。身份符合、接报待核而明确未处理时，只能排除已触发且履行，不能据此判定义务已触发。 | `report_and_receipt` |

“立即”和“及时”分别取证，不换算为固定小时数。第 59 条的接报事实限同一事项，不以第 46 条检查中的内部报告或第 83 条事故发生后的报告替代。上述判断不认定违法或处罚。
