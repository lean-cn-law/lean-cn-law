## 水土保持法法律责任触发、罚款幅度与处置分流

《中华人民共和国水土保持法》 · cn_07_009 · 2010-12-25修订、2011-03-01施行本 · 核对 2026-12-18

模块 `CnLaw.Semantics.Ecology.SoilWaterConservation.PenaltyTriggers` · 命名空间 `CnLaw.Semantics.Ecology.SoilWaterConservation.PenaltyTriggers`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 48 | 违反本法规定，在崩塌、滑坡危险区或者泥石流易发区从事取土、挖砂、采石等可能造成水土流失的活动，触发责令停止违法行为与没收违法所得；对个人另触发一千元以上一万元以下罚款，对单位另触发二万元以上二十万元以下罚款，区域、活动与主体逐项独立入参。 | `article48_established`, `article48_gates`, `article48_characterization` |
| 48 | 拟定罚款在一千元以上一万元以下时对个人合规、在二万元以上二十万元以下时对单位合规，两区间不重叠，一万元至二万元之间两项均不合规；金额以人民币分整数计，负数保留未定。 | `article48Fine_established`, `article48Fine_gates`, `article48Fine_characterization` |
| 49 | 违反本法规定，在禁止开垦坡度以上陡坡地开垦种植农作物，或者在禁止开垦、开发的植物保护带内开垦、开发，触发责令停止违法行为、采取退耕恢复植被等补救措施与可以按面积罚款，三种行为逐项独立入参。 | `article49_established`, `article49_gates`, `article49_characterization` |
| 49 | 拟定罚款为正数且不超过面积每平方米二元时对个人合规、不超过每平方米十元时对单位合规；面积以整平方米、金额以人民币分整数计，任一为负数保留未定，面积或罚款为零不编码为合规。 | `article49Fine_established`, `article49Fine_gates`, `article49Fine_characterization` |
| 50 | 违反本法规定毁林开垦触发依照森林法有关规定处罚，毁草开垦触发依照草原法有关规定处罚，两类行为逐项独立入参，具体处罚看被转致条款。 | `article50_established`, `article50_gates`, `article50_characterization` |
| 52 | 在林区采伐林木不依法采取防止水土流失措施，触发责令限期改正与采取补救措施；造成水土流失另触发按面积每平方米二元以上十元以下罚款，造成水土流失未定只影响罚款一项。 | `article52_established`, `article52_gates`, `article52_characterization` |
| 52 | 造成水土流失面积为正数且拟定罚款在面积每平方米二元以上十元以下时合规；面积以整平方米、金额以人民币分整数计，任一为负数保留未定，面积为零不编码为合规。 | `article52Fine_established`, `article52Fine_gates`, `article52Fine_characterization` |
| 53 | 违反本法规定有列举三类水土保持方案行为之一，触发责令停止违法行为、限期补办手续；逾期不补办手续另触发五万元以上五十万元以下罚款；对直接负责的主管人员和其他直接责任人员另触发依法给予处分。 | `article53_established`, `article53_gates`, `article53_characterization` |
| 53 | 拟定罚款在五万元以上五十万元以下时合规，恰为五万元与五十万元均在内；金额以人民币分整数计，负数保留未定。 | `article53Fine_established`, `article53Fine_gates`, `article53Fine_characterization` |
| 54 | 违反本法规定，水土保持设施未经验收或者验收不合格将生产建设项目投产使用，触发责令停止生产或者使用直至验收合格，并触发五万元以上五十万元以下罚款，未经验收与验收不合格逐项独立入参。 | `article54_established`, `article54_gates`, `article54_characterization` |
| 54 | 拟定罚款在五万元以上五十万元以下时合规，恰为五万元与五十万元均在内；金额以人民币分整数计，负数保留未定。 | `article54Fine_established`, `article54Fine_gates`, `article54Fine_characterization` |
| 55 | 违反本法规定，在专门存放地以外的区域倾倒砂、石、土、矸石、尾矿、废渣等，触发责令停止违法行为、限期清理与按倾倒数量罚款；逾期仍不清理另触发可以指定单位代为清理且费用由违法行为人承担。 | `article55_established`, `article55_gates`, `article55_characterization` |
| 55 | 倾倒数量为正数且拟定罚款在数量每立方米十元以上二十元以下时合规；数量以整立方米、金额以人民币分整数计，任一为负数保留未定，数量为零不编码为合规。 | `article55Fine_established`, `article55Fine_gates`, `article55Fine_characterization` |
| 57 | 违反本法规定拒不缴纳水土保持补偿费，触发责令限期缴纳；逾期不缴纳另触发按日加收滞纳部分万分之五滞纳金与可以处应缴补偿费三倍以下罚款，逾期未定只影响后两项。 | `article57_established`, `article57_gates`, `article57_characterization` |
| 57 | 拟定罚款为正数且不超过应缴水土保持补偿费三倍时合规，恰为三倍在内；金额以人民币分整数计，任一为负数保留未定，应缴或罚款为零不编码为合规。 | `article57Fine_established`, `article57Fine_gates`, `article57Fine_characterization` |
| 57 | 滞纳金以万分之一分为单位精确计为滞纳部分（人民币分）乘以五再乘以滞纳日数；滞纳部分或日数为负数无结果，为零时滞纳金为零，折算整分的舍入不在内。 | `article57LateFee_established`, `article57LateFee_gates`, `article57LateFee_characterization` |

所引原文逐字核对仓库固定镜像逐条规范层（CnLawNational.N.Ecology.S009），全法共60条，第53条镜像条文以冒号结尾、列举项以外部事实逐项编码其完整限定。既有登记第51条不重证；在审工作已覆盖的第41、43、45、47、56、58条不在本专题内；第59条负责机构与第60条施行不在本专题内。并列行为、并列主体、并列处置逐项独立入参，附加事实未定时只影响依赖该事实的结论、未定不塌陷为否定。待法学复核：第48条个人与单位竞合时如何择一、第49条禁止开垦坡度数值与不足一平方米面积核定、第52条不足一平方米面积核定、第53条处分是否以逾期不补办为前提、第55条不足一立方米数量核定、第57条滞纳金折算整分舍入与滞纳起算日、应缴补偿费核定。
