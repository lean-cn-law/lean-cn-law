## 道路交通违法处罚的条件、现场程序与裁决机关

模块 `CnLaw.Semantics.Administrative.TrafficSanctions.DecisionProcedure`，命名空间 `CnLaw.Semantics.TrafficSanctions.DecisionProcedure`。

[《中华人民共和国道路交通安全法》](https://jtgl.beijing.gov.cn/jgj/jgxx/flfg/fl/205308/index.html)（`cn_04_044`）采用第三次修正文本。[修改决定](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/ggjgs/art/2023/art_655fd17913dd49aab919b09fbca2c795.html)于2021-04-29公布并施行。2026-12-19核对所引正文，与固定镜像 `lexifina/china-law@8cfb75cf/法律/道路交通安全法` 一致，另见[全国人大常委会公报](https://wb.flk.npc.gov.cn/flfg/PDF/85a16272c21047eca076f1866478325e.pdf)。检索2026-08-28以后的修改决定及修订公告，查到[2026-11-17关于草案初审和征求意见的报道](https://www.bjrd.gov.cn/xwzx/fzlt/202611/t20261117_4948735.html)，未查到新版通过公告。

| 条款 | 独立核对的条件与结果 | 证明 |
| --- | --- | --- |
| 98(1) | 机动车所有人、管理人任一身份确认后，核原未依法投保事实。补保后，本款扣留依据消失，原并处罚款仍按最低责任限额应缴保险费的2倍核对。原违法成立时，即使基数缺失，已补保、未补保、补保待核分别对应扣留依据为否、是、待核，金额均待核。 | `insurance_role_gate`、`insurance_cure_split`、`insurance_missing_base`、`insurance_retention_status` |
| 99(1)第6项、(2) | 违反管制强行通行且不听劝阻才触发本项。交管部门罚款200至2000元，可并处不超过15日拘留。两项分别核对，16日超限不改变罚款区间。 | `passage_elements`、`passage_fine_and_custody` |
| 100(1)–(2) | 驾驶上道路且车辆为拼装或已达报废标准，触发交管部门收缴、强制报废及驾驶人罚款并吊证的共同事实条件。仅有车辆属性不足。未核持证事实或罚款金额。 | `condemned_vehicle_use` |
| 107(1) | 仅核交通警察对违法行为人单处罚款的当场决定条件。200元可当场决定并出具决定书，多1分即超限，金额未知待核。未核警告、并罚或文书履行。 | `spot_fine_cent_limit`、`spot_fine_unknown` |
| 108(2) | 行人、乘车人或非机动车驾驶人已有罚款，无异议方可依本款当场收缴。即便符合第107条金额和主体条件，提出异议仍阻断本款收缴路径。 | `traffic_collection_objection`、`decision_without_collection` |
| 110(2) | 对应到交管部门接受处理的违法行为人，第15日仍在期内。第16日仍未接受处理，正当理由未明时，逾期未处理成立，吊证条件待核。日序未知但已接受处理时，当前未处理条件不成立。 | `appearance_limit_and_excuse`、`appearance_clock_missing` |
| 111、99(1)第6项及(2) | 县、市公安局、公安分局或相当于县一级的公安机关裁决拘留。即使拟并处15日符合上述条件，裁决机关尚未核实时，仍只保留原罚款和拘留条件判断，裁决权限待核。 | `custody_authority_separate` |

金额以分计。“以上”“以下”“以内”按含本数理解。0分、0日不作为实际罚款、拘留的正数提案。第110条输入由外部核定起算、顺延与届满时刻后的法定日序，不推算日历，也不追溯此前逾期。事实矛盾按未核定输入，必要条件确定为否即可排除该项。第98、107、108、111条未能确认属于列明主体时，相关处置判断待核。各项均不推断个案免责、实际处罚或其他法源下的权限。

第98条在原违法成立、保费基数和拟罚均为0分时，倍数核对为是，仅表示算式成立，不能据此认定罚款有效。第107条在交通警察身份已确认时，0分不满足正数条件，结果为否。主干车辆措施模型（`VehicleMeasures.lean`）将0分视为无有效提案，结果为待核。
