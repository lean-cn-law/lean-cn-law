## 防洪法罚款档次与处罚触发

《中华人民共和国防洪法》 · cn_05_028 · 2016-07-02 第三次修正本 · 核对 2026-12-18

模块 `CnLaw.Semantics.Economic.FloodControl.PenaltyTiers` · 命名空间 `CnLaw.Semantics.Economic.FloodControl.PenaltyTiers`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 55 | 违反第二十二条第二款、第三款规定，有第五十五条列举行为之一时，可以处五万元以下罚款（下限为零）并触发排除阻碍或者采取其他补救措施；列举行为镜像规范层未逐项给出，收窄为单项外部事实入参、引文止于冒号。 | `article55_established`, `article55_gates`, `article55_fine_characterization`, `article55_trigger_iff` |
| 56 | 违反第十五条第二款、第二十三条规定，围海造地、围湖造地或者围垦河道任一确立时，可以处五万元以下罚款（下限为零）并触发恢复原状或者采取其他补救措施；既不恢复原状也不采取其他补救措施时，触发代为恢复原状或者采取其他补救措施且所需费用由违法者承担，恢复状态未定不污染罚款区间。 | `article56_established`, `article56_gates`, `article56_fine_characterization`, `article56_second_trigger_iff` |
| 59 | 因城市建设且擅自填堵原有河道沟叉、贮水湖塘洼淀或者废除原有防洪围堤任一确立时，触发城市人民政府责令限期恢复原状或者采取其他补救措施；非因城市建设或者三类行为均否定时不触发。 | `article59_established`, `article59_gates`, `article59_trigger_iff`, `article59_trigger_negated_iff` |
| 60 | 破坏、侵占或者毁损堤防、水闸、护岸、抽水站、排水渠系等防洪工程和水文、通信设施以及防汛备用的器材、物料任一确立时，可以处五万元以下罚款（下限为零）并触发采取补救措施；造成损坏触发依法承担民事责任，应当给予治安管理处罚触发依照治安管理处罚法的规定处罚，构成犯罪触发依法追究刑事责任，三项附加事实互不污染。 | `article60_established`, `article60_gates`, `article60_fine_characterization`, `article60_civil_trigger_iff`, `article60_public_security_trigger_iff`, `article60_criminal_trigger_iff` |
| 61 | 阻碍或者威胁防汛指挥机构、水行政主管部门或者流域管理机构的工作人员依法执行职务，构成犯罪时触发依法追究刑事责任；尚不构成犯罪且应当给予治安管理处罚时，触发依照治安管理处罚法的规定处罚；构成犯罪未定时两路均保留未定。 | `article61_established`, `article61_gates`, `article61_first_trigger_iff`, `article61_second_trigger_iff` |
| 63 | 除第五十九条的规定外，本章规定的行政处罚和行政措施触发由县级以上人民政府水行政主管部门决定；流域管理机构按照国务院水行政主管部门规定的权限时，亦触发由流域管理机构决定且不否定前一触发；第六十条、第六十一条规定的治安管理处罚，触发其决定机关按照治安管理处罚法的规定执行。 | `article63_established`, `article63_gates`, `article63_triggers_iff`, `article63_second_trigger_negated_iff` |
| 64 | 国家工作人员有第六十四条列举行为之一，构成犯罪时触发依法追究刑事责任，尚不构成犯罪时触发给予行政处分；列举行为镜像规范层未逐项给出，收窄为单项外部事实入参，构成犯罪未定时两路均保留未定。 | `article64_established`, `article64_gates`, `article64_first_trigger_iff`, `article64_second_trigger_iff` |

所引原文逐字核对仓库固定镜像逐条规范层（CnLawNational.N.Economic.S028），全法共65条。既有登记第16、22、23、27、41、42、45、57、58、62条不重证；第65条不在本专题内，不另写本地日期比较。第55、64条列举行为镜像未逐项给出，收窄为单项外部事实入参、引文止于冒号。罚款区间以整数分计、档次含本数；裁量档下限为零表示可以不处。责令停止违法行为不在结论内，排除阻碍、恢复原状、采取补救措施、代为恢复、民事责任、治安管理处罚、刑事责任、行政处分与决定机关只核触发。待法学复核：第55、64条列举项与引文补齐、第56条代为恢复费用承担的执行程序、第60条治安管理处罚与刑事责任的衔接、第63条流域管理机构权限范围。
