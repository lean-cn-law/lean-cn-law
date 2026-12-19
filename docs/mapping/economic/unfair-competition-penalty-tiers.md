## 反不正当竞争法民事赔偿倍数与行政罚款档次

《中华人民共和国反不正当竞争法》 · cn_05_016 · 2025-10-15 施行（2025年修订） · 核对 2026-12-18

模块 `CnLaw.Semantics.Economic.UnfairCompetition.PenaltyTiers` · 命名空间 `CnLaw.Semantics.Economic.UnfairCompetition.PenaltyTiers`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 22.3 | 不正当竞争损害确立时赔偿基数加合理开支为二者之和；故意侵犯商业秘密且情节严重均确立时赔偿区间为基数一倍加合理开支至基数五倍加合理开支，区间宽度恒为基数四倍，基数为零时区间退化为合理开支单点；故意被否定时惩罚性区间无结果但基数加合理开支不被污染，故意未定时惩罚性区间无结果，损害被否定时基数加合理开支无结果。 | `article22Paragraph3_established`, `article22Paragraph3_punitive_gates`, `article22Paragraph3_range_width`, `article22Paragraph3_zero_base` |
| 22.4 | 违反第七条与违反第十条并列独立，任一确立（另一未定不阻断）且实际损失与侵权获利难以确定确立时赔偿上限五百万元、条文未设正的下限；难以确定被否定或者未定时本款区间无结果，两类违反均被否定或者一类未定另一类被否定时区间无结果。 | `article22Paragraph4_each_violation_independent`, `article22Paragraph4_gates`, `article22Paragraph4_ceiling_is_five_million_yuan` |
| 23.1 | 实施混淆行为与帮助他人实施混淆行为并列独立；违法经营额恰五万元时上限为五倍即二十五万元，与不足五万元及没有违法经营额的二十五万元上限相接，经营额五万零一分时上限二十五万零五分；不足五万元时二十五万元上限高于经营额五倍（经营额为四万九千九百九十九元九角九分时上限恰二十五万元）；情节严重确立时吊销营业执照成立、未定时未定，行为均被否定时吊销结论被否定且区间无结果。 | `article23Paragraph1_each_conduct_independent`, `article23Paragraph1_threshold_meets`, `article23Paragraph1_below_threshold_ceiling_exceeds_fivefold`, `article23Paragraph1_serious_revokes` |
| 23.2 | 销售第七条规定的违法商品、销售者不知道其销售的商品属于违法商品、能证明该商品是自己合法取得、说明提供者四项均确立时不予行政处罚成立；任一项被否定（其余未定）时免罚不成立；任一项未定其余确立时免罚未定。 | `article23Paragraph2Exemption_all_established`, `article23Paragraph2Exemption_each_negated_blocks`, `article23Paragraph2Exemption_undetermined_propagates` |
| 24.1 | 有关单位贿赂他人与收受贿赂并列独立，任一确立时普通档罚款十万元至一百万元、情节严重档一百万元至五百万元，两档在一百万元相接，情节严重确立时可以并处吊销营业执照的资格成立；情节严重未定时区间无结果，两类行为均被否定或者一类未定另一类被否定时区间无结果，普通档吊销结论被否定。 | `article24Paragraph1_tiers`, `article24Paragraph1_gates`, `article24Paragraph1_tiers_meet_at_one_million` |
| 24.2 | 法定代表人、主要负责人和直接责任人员对实施贿赂负有个人责任与有关个人收受贿赂并列独立，任一确立时个人罚款上限一百万元、条文未设正的下限，上限恰与第24条第1款单位普通档上限相同；两类均被否定或者一类未定另一类被否定时区间无结果。 | `article24Paragraph2_each_independent`, `article24Paragraph2_ceiling_matches_unit_normal_ceiling` |
| 25.1 | 对其商品作虚假或者引人误解的商业宣传与帮助其他经营者进行虚假或者引人误解的商业宣传并列独立，任一确立时普通档罚款上限一百万元、情节严重档一百万元至二百万元，两档在一百万元相接，情节严重确立时可以并处吊销营业执照的资格成立；情节严重未定时区间无结果，行为均被否定或者未定时区间无结果。 | `article25Paragraph1_tiers`, `article25Paragraph1_gates`, `article25Paragraph1_tiers_meet` |
| 26 | 违反第十条规定侵犯商业秘密确立时普通档罚款十万元至一百万元、情节严重档一百万元至五百万元，两档在一百万元相接；情节严重未定时区间无结果，行为被否定或者未定时区间无结果。 | `article26_tiers`, `article26_gates`, `article26_tiers_meet` |
| 27 | 违反第十一条规定进行有奖销售确立时罚款五万元至五十万元，上限恰为下限十倍；行为被否定或者未定时区间无结果，不编码为零罚款。 | `article27_established_and_gates`, `article27_floor_le_ceiling` |
| 28 | 违反第十二条规定损害其他经营者商业信誉、商品声誉确立时普通档罚款十万元至一百万元、情节严重档一百万元至五百万元，两档在一百万元相接；情节严重未定时区间无结果，行为被否定或者未定时区间无结果。 | `article28_tiers`, `article28_gates`, `article28_tiers_meet` |
| 29 | 违反第十三条第二款、第三款、第四款三类利用网络从事不正当竞争并列独立，任一确立（其余未定不阻断）时普通档罚款十万元至一百万元、情节严重档一百万元至五百万元，两档在一百万元相接；情节严重未定时区间无结果，三类均被否定或者一类未定其余被否定时区间无结果。 | `article29_each_paragraph_independent`, `article29_serious_and_gates`, `article29_tiers_meet` |
| 30 | 平台经营者强制与变相强制平台内经营者以低于成本的价格销售商品并列独立，任一确立时普通档罚款五万元至五十万元、情节严重档五十万元至二百万元，两档在五十万元相接；情节严重未定时区间无结果，行为均被否定或者未定时区间无结果。 | `article30_tiers`, `article30_gates`, `article30_tiers_meet` |
| 31 | 滥用自身优势地位且逾期不改正均确立时普通档罚款上限一百万元、情节严重档一百万元至五百万元，两档在一百万元相接；逾期不改正被否定或者未定时即使情节严重确立区间亦无结果，滥用被否定或者未定时区间无结果，情节严重未定时区间无结果。 | `article31_tiers`, `article31_overdue_gate`, `article31_tiers_meet` |

所引原文逐字核对仓库固定镜像逐条规范层（CnLawNational.N.Economic.S016，锚点 lexifina/china-law@8cfb75cfc5），全法共41条。既有登记仅第39条商业秘密举证责任不重证，在审专题第2条经营者定义不触碰；第1至21条行为构成、第25条第2款发布虚假广告转致《广告法》、第32条轻微违法不予处罚、第33条信用记录、第34条民事责任优先、第35条阻碍调查、第36条救济、第37条工作人员责任、第38条刑事责任、第40条境外行为、第41条施行日期不在本专题内。罚款区间界限、违法经营额、赔偿基数与合理开支均以整数分计，倍数与金额档次含本数；条文只设上限时下限记为零只表示未规定正的最低罚款或者赔偿。「可以并处」只核罚款或者吊销营业执照的资格区间或者触发，不建模为必然处罚；情节严重未定且会改变档次时区间无结果，不以普通档冒充。待法学复核：第22条第3款实际损失与侵权获利择一确定的选择标准及惩罚性倍数是否另加合理开支的计算顺序；第23条第1款没有违法经营额与经营额为零的区分及情节严重吊销是否以罚款为前提；第31条情节严重档是否仍以逾期不改正为前提。
