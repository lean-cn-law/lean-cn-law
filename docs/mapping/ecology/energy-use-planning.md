## 用能单位管理、工业节能政策与机组新建禁令

模块 `CnLaw.Semantics.Ecology.EnergyUse.PlanningAndPractice`，命名空间 `CnLaw.Semantics.EnergyUse.PlanningAndPractice`。

[《中华人民共和国节约能源法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/tzsbs/art/2023/art_0cfc85aa82984eb2b10a5c8b63368bf0.html)（`cn_07_011`）按[第二次修正决定](https://swj.beijing.gov.cn/swdt/tzgg/201912/t20191218_1276859.html)于2018-10-26公布施行。2026-12-19核对市场监管总局文本，所引分句与固定镜像 `lexifina/china-law@8cfb75cf/法律/节约能源法` 一致。检索2026-08-28以来的修废决定，未见另有新版通过。[2026-11-06修改十五部法律的决定](https://legalinfo.moj.gov.cn/zhfxfzzx/fzzxyw/202611/t20261108_541570.html)未涉及本法。

每次核对同一主体、事项和考察期。单项事实缺证或证据矛盾时记为待核。主体不符或身份未明时，对该主体的履行或违规判断留待核实。行为要件和行业范围仍可单独检查。否定只针对所查条件，不推导免责、处罚或建设许可。

| 条款 | 核验问题与边界 | 证明 |
| --- | --- | --- |
| 24(1) | 用能单位须对计划和技术措施分别做到制定并实施。只制定计划不能证明两项齐备。同一对象明确未制定却称已实施，退回核实。不以实际降耗反推履行。 | `energy_program_status`、`energy_program_both` |
| 25(1) | 目标责任制是否建立与奖励义务是否触发分别输出。未建制时，个人取得成绩仍应获奖，集体的成绩另查。未判断是否已经发奖。 | `energy_reward_independent`、`energy_reward_without_system` |
| 26(1) | 节能教育和岗位节能培训均须定期开展。前者已核实，后者未核实则待核，后者明确欠缺则不齐备。不设固定周期或分场要求。 | `energy_training_complete` |
| 28(1) | 先查本单位职工与无偿供能，再核能源生产经营单位身份。包费制另查，任何单位实行即命中。单位身份被否定却声称是能源生产经营单位，两项均待核。 | `energy_supply_elements`、`energy_supply_two_bans`、`energy_flat_fee_alone` |
| 30(1) | 七类明列行业中任一类即可确立范围，另有相反认定时待核。未匹配名称仍可凭主要耗能行业认定纳入。国务院管理节能工作的部门已制定政策，未会同国务院有关部门时程序仍不齐备。 | `energy_industry_named`、`energy_industry_open`、`energy_policy_procedure`、`energy_policy_joint_required` |
| 33(1) | 燃煤发电、燃油发电、燃煤热电任一分类成立即可。以燃油发电机组为例，新建且不符合国家规定才命中，合规性不明则待核。明确非新建即不命中本条。 | `energy_generator_scope`、`energy_generator_ban`、`energy_generator_oil` |

仅核表列问题。第24条的管理强度与降耗效果、第30条推动企业节能技术改造的工作均未评价。成绩、定期性、行业认定、主管部门职责与会同事实、机组是否符合国家规定均需另行核实。第27条的计量统计义务见[用能单位管理专题](energy-saving-management.md)。
