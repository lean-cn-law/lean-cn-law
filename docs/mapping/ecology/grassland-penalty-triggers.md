## 草原法罚款倍数、档次与处罚触发

《中华人民共和国草原法》 · cn_07_003 · 2021-04-29 施行本 · 核对 2026-12-18

模块 `CnLaw.Semantics.Ecology.Grassland.PenaltyTriggers` · 命名空间 `CnLaw.Semantics.Ecology.Grassland.PenaltyTriggers`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 63 | 无权批准、超越批准权限或者违反法律规定的程序批准征收、征用、使用草原任一确立时，构成犯罪触发刑事责任、尚不够刑事处罚触发行政处分，两触发互斥，刑事事实未定时两者均未定；非法批准的草原触发收回，拒不归还触发以非法使用草原论处。文件无效与第2款赔偿不在本专题内。 | `article63_established`, `article63_gates`, `article63_triggers_iff`, `article63_criminal_discipline_exclusive`, `article63Recovery_established`, `article63Recovery_gates`, `article63Recovery_triggers_iff`, `article63Recovery_no_approval_no_illegal_use` |
| 64 | 买卖或者以其他形式非法转让草原任一确立且尚不够刑事处罚时，触发责令限期改正、没收违法所得并处违法所得一倍以上五倍以下罚款；违法所得为负时罚款无结果、没收未定、改正触发不受污染，违法所得为零时倍数区间两端为零。 | `article64_established`, `article64_gates`, `article64_fine_characterization`, `article64_triggers_iff` |
| 65 | 未经批准或者采取欺骗手段骗取批准非法使用草原任一确立且尚不够刑事处罚时，触发责令退还并处被非法使用前三年平均产值六倍以上十二倍以下罚款；擅自改为建设用地另触发限期拆除、恢复植被，该事实未定不污染退还与罚款。 | `article65_established`, `article65_gates`, `article65_fine_characterization`, `article65_triggers_iff` |
| 66 | 非法开垦草原且尚不够刑事处罚时，触发停止违法行为、限期恢复植被、没收并处违法所得一倍以上五倍以下罚款，没有违法所得并处五万元以下；造成损失触发赔偿，构成犯罪时赔偿触发仍成立的口径待法学复核。 | `article66_established`, `article66_gates`, `article66_fine_characterization`, `article66_triggers_iff` |
| 68 | 未经批准或者未按规定时间、区域和采挖方式采土、采砂、采石任一确立时，触发停止、恢复、没收，可以并处违法所得一倍以上二倍以下罚款，没有违法所得可以并处二万元以下；造成损失触发赔偿，区间为裁量可处范围。 | `article68_established`, `article68_gates`, `article68_fine_characterization`, `article68_triggers_iff` |
| 70 | 机动车辆离开道路行驶或者地质勘探、科学考察等活动未报告或未按报告区域路线行驶任一确立且破坏草原植被时，触发停止、恢复，可以并处被破坏前三年平均产值三倍以上九倍以下罚款；损失未定不污染罚款区间。 | `article70_established`, `article70_gates`, `article70_fine_characterization`, `article70_triggers_iff` |
| 71 | 临时占用草原修建永久性建筑物、构筑物触发限期拆除，逾期不拆除触发强制拆除费用由违法者承担；占用期届满且不予恢复植被触发限期恢复，逾期不恢复触发代为恢复费用由违法者承担。 | `article71Demolition_established`, `article71Demolition_gates`, `article71Demolition_triggers_iff`, `article71Demolition_no_building_no_forced`, `article71Restoration_established`, `article71Restoration_gates`, `article71Restoration_triggers_iff`, `article71Restoration_not_expired_no_substitute` |
| 72 | 未经批准擅自改变草原保护、建设、利用规划时，限期改正与对直接负责的主管人员和其他直接责任人员的行政处分两触发同成立、同未定。 | `article72_established`, `article72_gates`, `article72_triggers_iff`, `article72_triggers_equal` |

所引原文逐字核对仓库固定镜像逐条规范层（CnLawNational.N.Ecology.S003），全法共75条。既有登记第69条不重证，第67条已有在审专题不在本专题内；第63条文件无效一句与第2款赔偿、第73条镜像引文截断的授权尾句、第74条定义、第75条施行日期不在本专题内。违法所得与三年平均产值以整数分计，罚款区间以整数分计、倍数与档次含本数；负金额为非法输入，只使罚款区间无结果、没收触发未定，不污染责令类触发；没有违法所得的固定上限档下限为零分；第68、70条「可以并处」区间为裁量可处范围。待法学复核：第66条赔偿触发是否以尚不够刑事处罚为前提、第64与65条基数为零时倍数区间为零的口径、第63条文件无效与赔偿的后续建模。
