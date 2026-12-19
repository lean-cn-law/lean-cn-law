## 消防法罚则档次与处罚触发

《中华人民共和国消防法》 · cn_04_034 · 2021-04-29 第二次修正并施行 · 核对 2026-12-18

模块 `CnLaw.Semantics.Administrative.FireProtection.PenaltyTiers` · 命名空间 `CnLaw.Semantics.Administrative.FireProtection.PenaltyTiers`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 58.1 | 列举四项行为逐项独立、任一确立（其余未定不阻断）时罚款三万元以上三十万元以下，上限恰为下限十倍；四项均被否定或者一类未定其余被否定时区间无结果；区间成立当且仅当四项析取确立且区间为该档。列举四项在镜像规范层未逐项给出原文，外部事实逐项标明项次。 | `article58Paragraph1_each_conduct_independent`, `article58Paragraph1_gates`, `article58Paragraph1_range_characterization`, `article58Paragraph1_ceiling_ten_times_floor` |
| 58.2 | 核查发现公众聚集场所使用、营业情况与承诺内容不符，且逾期不整改或者整改后仍达不到要求任一确立时撤销许可触发成立；承诺不符被否定或者两类整改结果均被否定时触发不成立，承诺不符未定或者一类整改结果未定另一类被否定时触发未定；成立与不成立均有全称充要刻画。 | `article58Paragraph2_each_remediation_independent`, `article58Paragraph2_gates`, `article58Paragraph2_established_iff`, `article58Paragraph2_negated_iff` |
| 58.3 | 建设单位未在验收后报住房和城乡建设主管部门备案确立时罚款五千元以下（下限为零，条文未设最低额），上限低于第1款下限；被否定或者未定时区间无结果。 | `article58Paragraph3_each_conduct_independent`, `article58Paragraph3_gates`, `article58Paragraph3_range_characterization`, `article58Paragraph3_below_paragraph1_floor` |
| 59 | 列举四项行为逐项独立、任一确立时罚款一万元以上十万元以下，整档嵌于第58条第1款档内；四项均被否定或者一类未定其余被否定时区间无结果。列举四项在镜像规范层未逐项给出原文，外部事实逐项标明项次。 | `article59_each_conduct_independent`, `article59_gates`, `article59_range_characterization`, `article59_nested_in_article58Paragraph1` |
| 61 | 易燃易爆危险品场所与居住场所同楼、未保持安全距离，或者其他物品场所与居住场所同楼不符合消防技术标准（第2款依照前款处罚），三类独立、任一确立时罚款五千元以上五万元以下，上限恰为下限十倍；均被否定或者一类未定其余被否定时区间无结果。 | `article61_each_conduct_independent`, `article61_gates`, `article61_range_characterization`, `article61_ceiling_ten_times_floor` |
| 62 | 违反消防技术标准和管理规定生产、储存、运输、销售、使用、销毁易燃易爆危险品，非法携带易燃易爆危险品进入公共场所或者乘坐公共交通工具，阻碍消防车、消防艇执行任务，或者阻碍消防救援机构工作人员依法执行职务，四类独立、任一确立时转致治安管理处罚法处罚触发成立，且成立当且仅当至少一类确立；均被否定时不成立且当且仅当均被否定，一类未定其余被否定时未定。 | `article62_each_conduct_independent`, `article62_gates`, `article62_established_iff`, `article62_negated_iff` |
| 63 | 违反消防安全规定进入生产、储存易燃易爆危险品场所，或者违反规定使用明火作业或者在具有火灾、爆炸危险的场所吸烟、使用明火，两类独立、任一确立时普通档罚款五百元以下（警告选择不在结论内），情节严重档五日以下拘留；情节严重未定时两项均无结果，均被否定或者一类未定另一类被否定时两项均无结果；罚款与拘留各有全称充要刻画。 | `article63_each_conduct_independent`, `article63_gates`, `article63_fine_characterization`, `article63_detention_characterization` |
| 64 | 指使或者强令他人冒险作业、过失引起火灾、阻拦报警或者不及时报警、扰乱火灾现场秩序或者拒不执行指挥、故意破坏或者伪造火灾现场、擅自拆封或者使用被查封场所部位六类独立、任一确立且尚不构成犯罪时普通档拘留十日以上十五日以下并可并处五百元以下罚款，情节较轻档罚款五百元以下且无拘留；尚不构成犯罪被否定或者未定、情节较轻未定、六类均被否定或者一类未定其余被否定时两项均无结果；拘留区间有全称充要刻画。 | `article64_each_conduct_independent`, `article64_lighter_tier`, `article64_gates`, `article64_detention_characterization` |
| 66 | 电器产品、燃气用具的安装、使用及其线路、管路的设计、敷设、维护保养、检测不符合消防技术标准和管理规定且逾期不改正时罚款一千元以上五千元以下，上限与第58条第3款上限同为五千元且为下限五倍；未逾期、逾期未定、不符合被否定或者未定时区间无结果。 | `article66_established`, `article66_gates`, `article66_range_characterization`, `article66_ceiling_is_article58Paragraph3_ceiling` |
| 67 | 机关、团体、企业、事业等单位违反第十六条、第十七条、第十八条或者第二十一条第二款逐项独立、任一确立且逾期不改正时处分或者警告处罚触发成立；未逾期时不成立、逾期未定时未定，四项均被否定时不成立、一项未定其余被否定时未定；成立与不成立均有全称充要刻画。 | `article67_each_provision_independent`, `article67_gates`, `article67_established_iff`, `article67_negated_iff` |
| 68 | 人员密集场所发生火灾、现场工作人员不履行组织引导疏散义务、情节严重且尚不构成犯罪四项均确立时拘留五日以上十日以下，整档低于第64条普通档；任一被否定或者情节严重未定时区间无结果；区间有全称充要刻画。 | `article68_established`, `article68_gates`, `article68_range_characterization`, `article68_within_article64_detention` |
| 69.1 | 消防技术服务机构不具备从业条件从事活动或者出具虚假文件时机构罚款五万元以上十万元以下、责任人员一万元以上五万元以下；不按照国家标准、行业标准开展活动时机构罚款五万元以下、责任人员一万元以下，两档在五万元与一万元处相接；任一行为确立且情节严重时停止执业或者吊销资格触发成立、造成重大损失时吊销营业执照并终身市场禁入触发成立；两类行为同时确立或者一类确立另一类未定时罚款区间无结果，无行为时触发不成立、行为未定时触发未定。 | `article69Paragraph1_grave_tier`, `article69Paragraph1_nonstandard_tier_and_triggers`, `article69Paragraph1_gates`, `article69Paragraph1_tiers_meet` |
| 69.2 | 前款机构出具失实文件且给他人造成损失时赔偿触发成立，出具失实文件且造成重大损失时停止执业或者吊销资格、吊销营业执照并终身市场禁入触发成立；未出具失实文件或者未造成相应损失时相应触发不成立，相关事实未定时相应触发未定；两项触发各有全称充要刻画。 | `article69Paragraph2_established`, `article69Paragraph2_gates`, `article69Paragraph2_compensation_iff`, `article69Paragraph2_stop_and_ban_iff` |

所引原文逐字核对仓库固定镜像逐条规范层（CnLawNational.N.Administrative.S034），全法共74条。既有登记第60条与第65条不重证，本专题不含第60、65条。第58条第1款与第59条列举四项在镜像规范层未逐项给出原文，外部事实逐项独立入参并标明项次，待法学复核补齐各项原文后细化；其余列举行为以完整限定语为外部事实。罚款界限以整数分计、拘留以日计、档次含本数；「以下」档下限为零表示条文未设最低额或者最短拘留。警告与罚款、拘留之间的选择及「可以并处」的裁量不在结论内。情节严重、情节较轻、尚不构成犯罪、逾期不改正改变档次或者触发时未定使结果无确定值；并列触发独立入参，已确立分支不被其他分支未定污染。责令改正、停止施工、停产停业、没收违法所得不在结论内；撤销许可、转致处罚、处分或者警告、停止执业、吊销与市场禁入、赔偿只核触发。待法学复核：第58条第1款与第59条列举四项原文补齐与细化；第63条情节严重拘留是否完全替代警告或者罚款；第64条情节较轻与尚不构成犯罪的认定口径；第69条第1款两类行为竞合时罚款如何合并、情节严重与重大损失触发是否及于两类行为；第69条第2款重大损失是否以给他人造成损失为前提。
