## 职业病防治法法律责任触发、罚款幅度与处置分流

《中华人民共和国职业病防治法》 · cn_06_015 · 2018-12-29修正施行本（2001年10月27日通过） · 核对 2026-12-18

模块 `CnLaw.Semantics.Social.OccupationalDisease.PenaltyTriggers` · 命名空间 `CnLaw.Semantics.Social.OccupationalDisease.PenaltyTriggers`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 70 | 有列举行为之一触发警告与限期改正；逾期不改正另触发十万元以下罚款。 | `article70_established`, `article70_gates`, `article70_characterization` |
| 70 | 罚款十万元以下合规，恰达端点均在内；零不合规、负数保留未定。 | `article70Fine_established`, `article70Fine_gates`, `article70Fine_characterization` |
| 71 | 用人单位有列举行为之一触发限期改正、警告与可以并处五万元至十万元罚款。 | `article71_established`, `article71_gates`, `article71_characterization` |
| 71 | 罚款五万元以上十万元以下合规，恰达端点均在内；零不合规、负数保留未定。 | `article71Fine_established`, `article71Fine_gates`, `article71Fine_characterization` |
| 72 | 用人单位有列举行为之一触发警告与限期改正；逾期另触发五万元至二十万元罚款，情节严重另触发停止作业或者提请关闭。 | `article72_established`, `article72_gates`, `article72_characterization` |
| 72 | 罚款五万元以上二十万元以下合规，恰达端点均在内；零不合规、负数保留未定。 | `article72Fine_established`, `article72Fine_gates`, `article72Fine_characterization` |
| 73 | 供货单位未提供中文说明书或者未设置警示标识和中文警示说明，触发限期改正、警告与并处五万元至二十万元罚款。 | `article73_established`, `article73_gates`, `article73_characterization` |
| 73 | 罚款五万元以上二十万元以下合规，恰达端点均在内；零不合规、负数保留未定。 | `article73Fine_established`, `article73Fine_gates`, `article73Fine_characterization` |
| 75 | 有列举情形之一触发限期治理与并处五万元至三十万元罚款；情节严重另触发停止作业或者提请关闭。 | `article75_established`, `article75_gates`, `article75_characterization` |
| 75 | 罚款五万元以上三十万元以下合规，恰达端点均在内；零不合规、负数保留未定。 | `article75Fine_established`, `article75Fine_gates`, `article75Fine_characterization` |
| 76 | 生产、经营或者进口国家明令禁止使用的可能产生职业病危害的设备或者材料任一确立，触发依照有关法律、行政法规处罚。 | `article76_established`, `article76_gates`, `article76_characterization` |
| 78 | 用人单位违法造成重大职业病危害事故或者其他严重后果并构成犯罪，触发责任人员刑事责任。 | `article78_established`, `article78_gates`, `article78_characterization` |
| 79 | 未取得资质认可擅自从事职业卫生技术服务触发立即停止、没收违法所得与并处罚款；情节严重另触发责任人员处分。 | `article79_established`, `article79_gates`, `article79_characterization` |
| 79 | 违法所得五千元以上罚款二倍至十倍、不足五千元（含没有）罚款五千元至五万元，恰达五千元进入倍数档；负数保留未定。 | `article79Fine_established`, `article79Fine_gates`, `article79Fine_characterization` |
| 82 | 卫生行政部门不按规定报告触发上级责令改正、通报批评与警告；虚报或者瞒报另触发责任人员处分。 | `article82_established`, `article82_gates`, `article82_characterization` |
| 83 | 地方政府未履行职责且本区域出现重大职业病危害事故、造成严重社会影响，触发责任人员记大过直至开除处分。 | `article83Para1_established`, `article83Para1_gates`, `article83Para1_characterization` |
| 83 | 监督管理部门不履行职责并滥用职权、玩忽职守或者徇私舞弊触发记大过或者降级；造成事故或者其他严重后果另触发撤职或者开除。 | `article83Para2_established`, `article83Para2_gates`, `article83Para2_characterization` |
| 84 | 违反本法规定构成犯罪触发依法追究刑事责任。 | `article84_established`, `article84_gates`, `article84_characterization` |

所引原文逐字核对仓库固定镜像逐条规范层（CnLawNational.N.Social.S015），全法共88条。既有登记第5、6、17、26、33、35、37、43、44、46、47、48、52、55、56、58、59、60、61、74、77、80、81条不重证；他人在审专题涉及的第49条不在本专题内。第70、71、72、75条引文在镜像中止于冒号，列举行为或者情形不在镜像规范层中逐项展开，以「有列举行为之一」或者「有列举情形之一」为单一外部事实入参、不编码列举穷尽，逐条范围说明写明；第73、76、78、82、83条引文由镜像主体、条件与处置字段拼合完整原文。并列主体、并列行为、并列处置逐项独立入参，析取为强克莱尼语义，未定只在可能影响结果时传播；罚款以人民币分整数计、区间含本数，零不合规，负金额保留未定不污染无关触发。待法学复核：第70、71、72、75条列举穷尽与情节严重认定、第71条可以并处裁量、第73条警示标识与中文警示说明的合取范围、第76条转致处罚种类、第78、84条罪名刑罚、第79条违法所得核定与没有违法所得零分编码、第82条虚报瞒报与不报告关系、第83条第2款不履行职责与滥用职权等情形的合取读法及处分档次。
