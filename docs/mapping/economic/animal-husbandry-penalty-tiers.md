## 畜牧法罚款档次与处罚触发

《中华人民共和国畜牧法》 · cn_05_037 · 2022-10-30 修订、2023-03-01 施行 · 核对 2026-12-18

模块 `CnLaw.Semantics.Economic.AnimalHusbandry.PenaltyTiers` · 命名空间 `CnLaw.Semantics.Economic.AnimalHusbandry.PenaltyTiers`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 77 | 县级以上人民政府农业农村主管部门及其工作人员有第七十七条列举行为之一时，触发对直接负责的主管人员和其他直接责任人员依法给予处分；列举行为镜像规范层未逐项给出，收窄为单项外部事实入参、引文止于冒号。 | `article77_established`, `article77_gates`, `article77_trigger_iff`, `article77_trigger_negated_iff` |
| 78 | 违反第十四条第二款规定擅自处理受保护的畜禽遗传资源且造成畜禽遗传资源损失时，处十万元以上一百万元以下罚款；任一要件否定或者未定时区间无结果。 | `article78_established`, `article78_gates`, `article78_fine_characterization`, `article78_trigger_iff` |
| 79 | 有第七十九条列举行为之一时，并处五万元以上五十万元以下罚款并触发没收畜禽遗传资源和违法所得；列举行为镜像规范层未逐项给出，收窄为单项外部事实入参、引文止于镜像原文半角冒号。 | `article79_established`, `article79_gates`, `article79_fine_characterization`, `article79_trigger_iff` |
| 80 | 未经国务院农业农村主管部门批准向境外输出畜禽遗传资源时，触发依照海关法有关规定追究法律责任；海关扣留畜禽遗传资源时，触发移送省、自治区、直辖市人民政府农业农村主管部门处理，两项触发互不污染。 | `article80_established`, `article80_gates`, `article80_first_trigger_iff`, `article80_second_trigger_iff` |
| 81 | 销售或者推广未经审定或者鉴定的畜禽品种、配套系时，违法所得在五万元以上并处违法所得一倍以上三倍以下罚款，没有违法所得（以零计）或者不足五万元并处五千元以上五万元以下罚款，两档在五万元一点相接（四万九千九百九十九元九角九分仍为低档）；违法所得为负数区间无结果但没收触发仍成立。 | `article81_established`, `article81_gates`, `article81_fine_characterization`, `article81_trigger_iff` |
| 83 | 违反第二十九条规定时，触发依照广告法有关规定追究法律责任。 | `article83_established`, `article83_gates`, `article83_trigger_iff`, `article83_trigger_negated_iff` |
| 84 | 使用的种畜禽不符合种用标准时，违法所得在五千元以上并处违法所得一倍以上二倍以下罚款，没有违法所得（以零计）或者不足五千元并处一千元以上五千元以下罚款，两档在五千元一点相接（四千九百九十九元九角九分仍为低档）；违法所得为负数区间无结果但没收触发仍成立。 | `article84_established`, `article84_gates`, `article84_fine_characterization`, `article84_trigger_iff` |
| 86 | 兴办畜禽养殖场未备案、未建立养殖档案或者未按照规定保存养殖档案任一确立时，可以处一万元以下罚款（下限为零）并触发责令限期改正。 | `article86_established`, `article86_gates`, `article86_fine_characterization`, `article86_trigger_iff` |
| 87 | 违反第四十三条规定养殖畜禽时，触发依照有关法律、行政法规的规定处理、处罚。 | `article87_established`, `article87_gates`, `article87_trigger_iff`, `article87_trigger_negated_iff` |
| 88.1 | 销售的种畜禽未附具合格证明、未附具家畜系谱，销售收购应当加施标识而没有标识的畜禽，或者重复使用畜禽标识任一确立时，可以处二千元以下罚款（下限为零）并触发责令改正。 | `article88Paragraph1_established`, `article88Paragraph1_gates`, `article88Paragraph1_fine_characterization`, `article88Paragraph1_trigger_iff` |
| 88.2 | 销售的种畜禽未附具检疫证明、伪造变造畜禽标识，或者持有使用伪造变造的畜禽标识任一确立时，触发依照动物防疫法有关规定追究法律责任。 | `article88Paragraph2_established`, `article88Paragraph2_gates`, `article88Paragraph2_trigger_iff`, `article88Paragraph2_trigger_negated_iff` |
| 89 | 未经定点从事畜禽屠宰活动时，触发依照有关法律法规的规定处理、处罚；未经定点与从事屠宰活动任一否定则不触发。 | `article89_established`, `article89_gates`, `article89_trigger_iff`, `article89_trigger_negated_iff` |
| 90 | 发现畜禽屠宰企业不再具备本法规定条件时触发责令停业整顿并限期整改；逾期仍未达到条件时触发责令关闭；对实行定点屠宰管理的，触发吊销定点屠宰证书；逾期未定不污染停业整顿触发。 | `article90_established`, `article90_gates`, `article90_triggers_iff`, `article90_third_trigger_negated_iff` |
| 92 | 违反本法规定构成犯罪时，触发依法追究刑事责任。 | `article92_established`, `article92_gates`, `article92_trigger_iff`, `article92_trigger_negated_iff` |

所引原文逐字核对仓库固定镜像逐条规范层（CnLawNational.N.Economic.S037），全法共94条。既有登记第13、15至17、21、24、26、28、31、39至41、50、62、82、85、91条不重证；第93、94条不在本专题内，第94条施行日期不另写本地日期比较。第77、79条列举行为镜像未逐项给出，收窄为单项外部事实入参、引文止于冒号，第79条引文末尾半角冒号逐字保留。罚款区间与违法所得以整数分计、档次含本数；裁量档下限为零表示可以不处；没有违法所得以零计，违法所得为负数区间无结果且不污染没收触发。责令停止违法行为不在结论内，没收、责令限期改正、责令改正、处分、转致其他法律追究责任、移送、停业整顿、责令关闭与吊销证书只核触发。待法学复核：第77、79条列举项与引文补齐、违法所得核算口径与没有违法所得的零值编码、第80条海关移送是否以违法输出为前提、第90条停业整顿与责令关闭的程序衔接。
