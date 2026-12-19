## 安全生产法罚款档次与处罚触发

《中华人民共和国安全生产法》 · cn_06_016 · 2021-09-01 施行本 · 核对 2026-12-18

模块 `CnLaw.Semantics.Social.WorkplaceSafety.PenaltyTriggers` · 命名空间 `CnLaw.Semantics.Social.WorkplaceSafety.PenaltyTriggers`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 92 | 承担安全评价、认证、检测、检验职责的机构出具失实报告触发停业整顿并处三万元以上十万元以下罚款，给他人造成损害触发赔偿；租借资质、挂靠、出具虚假报告任一确立触发没收，违法所得达到十万元（含本数）并处二倍以上五倍以下、不足十万元（含没有违法所得）单处或者并处十万元以上二十万元以下，直接责任人员处五万元以上十万元以下，造成损害触发连带赔偿、构成犯罪触发刑事责任，负违法所得只使机构罚款无结果、没收未定；有前款违法行为触发吊销资质资格与五年禁入，情节严重另触发终身禁入。 | `article92Paragraph1_established`, `article92Paragraph1_gates`, `article92Paragraph1_characterization`, `article92Paragraph2_established`, `article92Paragraph2_gates`, `article92Paragraph2_fine_characterization`, `article92Paragraph2_threshold_jump`, `article92Paragraph3_established`, `article92Paragraph3_gates`, `article92Paragraph3_triggers_iff` |
| 93 | 决策机构、主要负责人或者个人经营的投资人任一不保证安全生产资金投入致使不具备安全生产条件触发限期改正，逾期未改正另触发停产停业整顿；有前款违法行为且导致事故时主要负责人触发撤职、个人经营投资人处二万元以上二十万元以下罚款，构成犯罪触发刑事责任，主体事实逐项独立入参。 | `article93Paragraph1_established`, `article93Paragraph1_gates`, `article93Paragraph1_triggers_iff`, `article93Paragraph2_established`, `article93Paragraph2_gates`, `article93Paragraph2_characterization` |
| 94 | 主要负责人未履行安全生产管理职责触发限期改正并处二万元以上五万元以下罚款；逾期未改正另处五万元以上十万元以下罚款并触发停产停业整顿，逾期未定不污染首档罚款。第2、3款不在本专题内。 | `article94Paragraph1_established`, `article94Paragraph1_gates`, `article94Paragraph1_characterization` |
| 96 | 其他负责人和安全生产管理人员未履行安全生产管理职责处一万元以上三万元以下罚款；导致事故触发暂停或者吊销资格并处上一年年收入百分之二十以上百分之五十以下罚款，比例区间以有理数分计、负年收入无结果；构成犯罪触发刑事责任，事故未定不污染固定罚款。 | `article96_established`, `article96_gates`, `article96_income_fine_characterization` |
| 102 | 未采取措施消除事故隐患触发立即或者限期消除并处五万元以下罚款；拒不执行另触发停产停业整顿并对直接责任人员处五万元以上十万元以下罚款；构成犯罪触发刑事责任，拒不执行未定不污染消除触发与单位罚款。 | `article102_established`, `article102_gates`, `article102_characterization` |
| 103 | 将项目、场所、设备发包或者出租给不具备安全生产条件或者相应资质者任一确立触发限期改正、没收，违法所得达到十万元并处二倍以上五倍以下、不足十万元单处或者并处十万元以上二十万元以下，直接责任人员处一万元以上二万元以下，导致事故给他人造成损害触发连带赔偿；未签专门协议、未明确职责或者未统一协调管理任一确立触发限期改正并处五万元以下、直接责任人员一万元以下罚款，逾期另触发停产停业整顿。第3款不在本专题内。 | `article103Paragraph1_established`, `article103Paragraph1_gates`, `article103Paragraph1_fine_characterization`, `article103Paragraph2_established`, `article103Paragraph2_gates`, `article103Paragraph2_triggers_iff` |
| 104 | 两个以上生产经营单位在同一作业区域进行可能危及对方安全生产的活动，且未签安全生产管理协议或者未指定专职管理人员检查协调任一确立，触发限期改正并处五万元以下、直接责任人员一万元以下罚款；逾期另触发停产停业。同一作业区域事实与两项未履行事实分别入参。 | `article104_established`, `article104_gates`, `article104_triggers_iff` |
| 106 | 与从业人员订立协议免除或者减轻事故伤亡责任任一确立时协议无效，并对主要负责人、个人经营的投资人处二万元以上十万元以下罚款；两项事实逐项独立入参，任一确立即成立。 | `article106_established`, `article106_gates`, `article106_characterization` |
| 108 | 拒绝或者阻碍监管部门依法实施监督检查任一确立触发责令改正；拒不改正处二万元以上二十万元以下、直接责任人员一万元以上二万元以下罚款；构成犯罪触发刑事责任，拒不改正未定不污染改正触发。 | `article108_established`, `article108_gates`, `article108_characterization` |
| 109 | 高危行业、领域的生产经营单位未按国家规定投保安全生产责任保险触发限期改正并处五万元以上十万元以下罚款；逾期另处十万元以上二十万元以下罚款。高危主体类别为明示入参，逾期未定不污染首档罚款。 | `article109_established`, `article109_gates`, `article109_characterization` |
| 112 | 违反本法规定被责令改正且受到罚款处罚并拒不改正时，监管部门可以自责令改正次日起按原处罚数额按日连续处罚，总额为原处罚数额乘以连续处罚日数；负原处罚数额无结果但裁量触发不受污染，任一前提未定总额无结果。 | `article112_established`, `article112_gates`, `article112_characterization`, `article112_daily_growth` |

所引原文逐字核对仓库固定镜像逐条规范层（CnLawNational.N.Social.S016），全法共119条。既有登记第24、46、55、59、61、65、70条不重证；第90、91条监管人员处分，第94条第2、3款，第95条事故等级年收入比例列举，第97至101、105条列举行为罚则，第103条第3款，第107条，第110、111条，第113条，第114条事故罚款等级列举，第115、116条，第117条定义、第118条授权、第119条施行日期不在本专题内，列举项未逐项建模的条文整条留待后续专题。违法所得、上一年年收入与原处罚数额以整数分计，罚款区间以整数分计、档次含本数，第96条比例区间以有理数分计；负金额为非法输入，只使依赖该金额的罚款区间无结果、没收触发未定，不污染责令类触发；只规定上限档下限为零分；违法所得十万元门槛含本数，门槛两侧机构罚款下限由十万元跳至二十万元。待法学复核：第93条第2款刑事责任触发是否以导致事故为前提、第112条连续处罚日数起算与裁量口径、第92条第3款五年禁入期间起算。
