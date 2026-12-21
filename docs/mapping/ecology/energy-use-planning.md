## 用能单位管理、工业节能政策与机组新建禁令

模块 `CnLaw.Semantics.Ecology.EnergyUse.PlanningAndPractice`，命名空间 `CnLaw.Semantics.EnergyUse.PlanningAndPractice`。

[《中华人民共和国节约能源法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/tzsbs/art/2023/art_0cfc85aa82984eb2b10a5c8b63368bf0.html)（`cn_07_011`）按[第二次修正决定](https://swj.beijing.gov.cn/swdt/tzgg/201912/t20191218_1276859.html)于2018-10-26公布施行。2026-12-19核对市场监管总局文本，所引分句与固定镜像 `lexifina/china-law@8cfb75cf/法律/节约能源法` 一致。检索2026-08-28以来的修废决定，未见另有新版通过。[2026-11-06修改十五部法律的决定](https://legalinfo.moj.gov.cn/zhfxfzzx/fzzxyw/202611/t20261108_541570.html)未涉及本法。

每次核对同一主体、事项和考察期。单项事实缺证或证据矛盾时记为待核。主体不符或身份未明时，对该主体的履行或违规判断留待核实。行为要件和行业范围仍可单独检查。否定只针对所查条件，不推导免责、处罚或建设许可。

新增条号为第30、33条。第24、28条补充已有核验。第25条的目标责任制和奖励、第26条的定期教育和培训、第28条的两项禁令均见[用能产品和企业内部用能专题](energy-product-unit.md)。

第24条有两个入口。按给定事实合查履行是否齐备，用[原专题的 `implementation`](energy-product-unit.md)。要定位哪一项需要补证，用本专题的 `execution` 分查节能计划和节能技术措施。同一对象明确未制定却称已实施时，逐项入口将该项留待核实。这是证据处理约定，法条未规定这一补证步骤。

仅为比较，将两项结果作三值合取。无上述冲突时，合取与合查一致。身份未确认时两者均待核。身份确认且出现冲突时，合查为否。若另一项明确未实施，或明确未制定且实施未明，合取也为否。其余冲突情形下合取待核。

| 条款 | 核验问题与边界 | 证明 |
| --- | --- | --- |
| 24(1) | 用能单位对计划或技术措施已制定却未实施，该项与合查均为否。若计划未制定却称已实施、技术措施齐备，则计划待核、措施为是，合查为否。 | `energy_program_status`、`energy_program_both`、`energy_program_comparison`、`energy_program_unimplemented` |
| 28(1) | 独立核验本单位职工关系和无偿供能。任一为否即不具备，两者均为是才具备，其余待核。单位和能源生产经营单位身份均确认后，行为结果等于原专题 `supply` 的第一项，与包费制无关。 | `energy_supply_elements`、`energy_free_supply_bridge` |
| 30(1) | 七类明列行业中任一类即可确立范围，另有相反认定时待核。未匹配名称仍可凭主要耗能行业认定纳入。国务院管理节能工作的部门已制定政策，未会同国务院有关部门时程序仍不齐备。 | `energy_industry_named`、`energy_industry_open`、`energy_policy_procedure`、`energy_policy_joint_required` |
| 33(1) | 燃煤发电、燃油发电、燃煤热电任一分类成立即可。以燃油发电机组为例，新建且不符合国家规定才命中，合规性不明则待核。明确非新建即不命中本条。 | `energy_generator_scope`、`energy_generator_ban`、`energy_generator_oil` |

仅核表列问题。第24条的管理强度与降耗效果、第30条推动企业节能技术改造的工作均未评价。行业认定、主管部门职责与会同事实、机组是否符合国家规定均需另行核实。第27条的计量统计义务见[用能单位管理专题](energy-saving-management.md)。
