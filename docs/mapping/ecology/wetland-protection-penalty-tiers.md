## 湿地保护法罚则档次与处罚触发

《中华人民共和国湿地保护法》 · cn_07_020 · 2022-06-01 施行本 · 核对 2026-12-18

模块 `CnLaw.Semantics.Ecology.WetlandProtection.PenaltyTiers` · 命名空间 `CnLaw.Semantics.Ecology.WetlandProtection.PenaltyTiers`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 52 | 建设项目擅自占用国家重要湿地时，按照违法占用面积处每平方米一千元以上一万元以下罚款；不停止建设或者逾期不拆除任一确立时，触发申请人民法院强制执行，强制执行附加事实未定不污染罚款区间。 | `article52_established`, `article52_gates`, `article52_fine_characterization`, `article52_trigger_iff` |
| 53 | 建设项目占用重要湿地未恢复、重建时，触发责令限期恢复、重建；逾期未改正时，触发委托代履行且费用由违法行为人承担，并按照占用面积处每平方米五百元以上二千元以下罚款，罚款按原文句式结构以逾期为前提。 | `article53_established`, `article53_gates`, `article53_fine_characterization`, `article53_triggers_iff` |
| 54 | 第1款开（围）垦或者填埋自然湿地时，触发没收违法所得并按破坏面积处每平方米五百元以上五千元以下罚款，破坏国家重要湿地另按每平方米一千元以上一万元以下罚款，两档分别呈现、国家重要事实未定不污染一般档；第2款排干自然湿地或者永久性截断水源时没收违法所得并处五万元以上五十万元以下罚款，造成严重后果处五十万元以上一百万元以下罚款，两档在五十万元相接、严重后果未定区间无结果。 | `article54_paragraph1_established`, `article54_paragraph1_gates`, `article54_paragraph1_general_fine_characterization`, `article54_paragraph1_national_fine_characterization`, `article54_paragraph1_trigger_iff`, `article54_paragraph2_established`, `article54_paragraph2_gates`, `article54_paragraph2_fine_characterization`, `article54_paragraph2_trigger_iff` |
| 55 | 向湿地引进或者放生外来物种任一确立时，触发依照生物安全法等有关法律法规的规定处理、处罚。 | `article55_established`, `article55_gates`, `article55_trigger_iff`, `article55_trigger_negated_iff` |
| 56 | 第1款在红树林湿地内挖塘时按破坏面积处每平方米一千元以上一万元以下罚款，对树木造成毁坏时补种成活毁坏株数一倍以上三倍以下，无法确定株数时按相同区域同类树种生长密度计算出的株数取同一倍数区间；第2款投放或者种植妨碍红树林生长物种处二万元以上十万元以下罚款，造成严重后果处十万元以上一百万元以下罚款，两档在十万元相接。 | `article56_paragraph1_established`, `article56_paragraph1_gates`, `article56_paragraph1_fine_characterization`, `article56_paragraph1_replant_characterization`, `article56_paragraph2_established`, `article56_paragraph2_gates`, `article56_paragraph2_fine_characterization`, `article56_paragraph2_trigger_iff` |
| 57 | 第1款开采泥炭时没收违法所得并按采挖体积处每立方米二千元以上一万元以下罚款；第2款从泥炭沼泽湿地向外排水时没收违法所得并处一万元以上十万元以下罚款，情节严重处十万元以上一百万元以下罚款，两档在十万元相接、情节严重未定区间无结果。 | `article57_paragraph1_established`, `article57_paragraph1_gates`, `article57_paragraph1_fine_characterization`, `article57_paragraph1_trigger_iff`, `article57_paragraph2_established`, `article57_paragraph2_gates`, `article57_paragraph2_fine_characterization`, `article57_paragraph2_trigger_iff` |
| 58 | 未编制修复方案或者未按照修复方案修复湿地，且造成湿地破坏时，处十万元以上一百万元以下罚款；两类行为独立、造成破坏为合取要件。 | `article58_established`, `article58_gates`, `article58_fine_characterization`, `article58_trigger_iff` |
| 59 | 破坏湿地的违法行为人未按照规定期限或者未按照修复方案修复时，触发委托代履行且费用自担；因被宣告破产等原因丧失修复能力时，触发县级以上人民政府组织实施修复，两项独立。 | `article59_established`, `article59_gates`, `article59_first_trigger_iff`, `article59_second_trigger_iff` |
| 60 | 拒绝或者阻碍依法进行的监督检查时，处二万元以上二十万元以下罚款；情节严重时触发可以责令停产停业整顿的裁量，情节严重未定不污染罚款区间。 | `article60_established`, `article60_gates`, `article60_fine_characterization`, `article60_trigger_iff` |
| 61 | 造成生态环境损害时，国家规定的机关与法律规定的组织分别触发有权请求承担修复责任、赔偿损失和有关费用，两类主体独立。 | `article61_established`, `article61_gates`, `article61_first_trigger_iff`, `article61_second_trigger_iff` |
| 62 | 构成违反治安管理行为触发治安管理处罚，构成犯罪触发刑事责任，两路独立、未定保留未定。 | `article62_established`, `article62_gates`, `article62_first_trigger_iff`, `article62_second_trigger_iff` |

所引原文逐字核对仓库固定镜像逐条规范层（CnLawNational.N.Ecology.S020），全法共65条。既有登记第14、34、40、42、43条不重证；第63、64、65条不在本专题内，不另写本地日期比较。罚款区间以整数分计、档次含本数；按面积罚款的面积以百分之一平方米、按体积罚款的体积以百分之一立方米为整数单位，各档费率折算到百分之一单位后恰为整数分，面积、体积或者株数为零或负数时区间无结果。责令停止违法行为、限期拆除、修复、补救、清理、改正不在结论内，没收违法所得、强制执行、代履行、转致处理处罚、停产停业整顿、请求修复赔偿、治安管理处罚与刑事责任只核触发。待法学复核：第53条罚款是否以逾期未改正为前提、第54条第1款国家重要档替代还是并处一般档、第56条第1款按生长密度计算株数的口径、第62条治安管理处罚与刑事责任的衔接。
