## 森林法罚款倍数、补种倍数与处罚触发

《中华人民共和国森林法》 · cn_07_002 · 2020-07-01 修订施行 · 核对 2026-12-18

模块 `CnLaw.Semantics.Ecology.Forestry.PenaltyTiers` · 命名空间 `CnLaw.Semantics.Ecology.Forestry.PenaltyTiers`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 73.1 | 未经审核同意擅自改变林地用途时可以处恢复费用三倍以下罚款，区间下限为零表示裁量可以不处；费用负数或行为未确立时区间无结果。 | `article73Paragraph1_established, article73Paragraph1_gates, article73Paragraph1_fine_characterization, article73Paragraph1_fine_bounds` |
| 73.2 | 经审核同意、未办理建设用地审批手续、擅自占用林地合取时转致土地管理法触发成立；任一被否定时不成立。 | `article73Paragraph2_established, article73Paragraph2_gates, article73Paragraph2_established_iff, article73Paragraph2_negated_iff` |
| 73.3 | 临时林地修建永久性建筑物与期满一年内未恢复逐项独立，任一确立时依照第73条第1款处恢复费用三倍以下罚款且有恒等定理。 | `article73Paragraph3_established, article73Paragraph3_gates, article73Paragraph3_fine_characterization, article73Paragraph3_same_as_paragraph1` |
| 74.1 | 林木毁坏与林地毁坏逐项独立，分别可以处毁坏林木价值五倍以下、恢复费用三倍以下罚款，一项未确立或金额负数不污染另一区间。 | `article74Paragraph1_established, article74Paragraph1_gates, article74Paragraph1_firstFine_characterization, article74Paragraph1_secondFine_characterization` |
| 74.2 | 幼林地砍柴、毁苗、放牧造成林木毁坏时补种毁坏株数一倍以上三倍以下。 | `article74Paragraph2_established, article74Paragraph2_gates, article74Paragraph2_replant_characterization, article74Paragraph2_replant_bounds` |
| 74.3 | 向林地排放超标污水、污泥及可能造成林地污染的底泥、尾矿、矿渣等时转致土壤污染防治法触发成立。 | `article74Paragraph3_established, article74Paragraph3_gates, article74Paragraph3_established_iff, article74Paragraph3_negated_iff` |
| 75 | 擅自移动或者毁坏森林保护标志时恢复费用承担触发成立；未定保留未定。 | `article75_established, article75_gates, article75_established_iff, article75_negated_iff` |
| 76.1 | 盗伐林木时并处价值五倍以上十倍以下罚款并补种一倍以上五倍以下；价值负数时罚款无结果但补种区间保留。 | `article76Paragraph1_established, article76Paragraph1_gates, article76Paragraph1_fine_characterization, article76Paragraph1_replant_characterization` |
| 76.2 | 滥伐林木时补种一倍以上三倍以下，可以处价值三倍以上五倍以下罚款的裁量触发成立；盗伐罚款下限恰为滥伐上限且滥伐下限更低。 | `article76Paragraph2_established, article76Paragraph2_gates, article76Paragraph2_fine_characterization, article76Paragraph2_trigger_iff, article76_theft_fine_above_excessive` |
| 78 | 明知与收购、加工、运输逐项独立，明知且任一行为确立时可以处林木价款三倍以下罚款；明知未定时区间无结果。 | `article78_established, article78_gates, article78_fine_characterization, article78_fine_bounds` |
| 79 | 未完成更新造林且逾期未完成时可以处所需费用二倍以下罚款；未逾期时区间无结果，处分触发随未完成任务成立。 | `article79_established, article79_gates, article79_fine_characterization, article79_trigger_iff` |
| 80 | 拒绝阻碍监督检查时可以处五万元以下罚款；情节严重未定不污染罚款区间，停产停业整顿裁量触发须两者同时确立。 | `article80_established, article80_gates, article80_fine_characterization, article80_trigger_iff` |
| 81.1 | 有列举情形之一时代为履行费用承担触发成立；列举情形以单一外部事实入参。 | `article81Paragraph1_established, article81Paragraph1_gates, article81Paragraph1_established_iff, article81Paragraph1_negated_iff` |
| 82.1 | 按照国家有关规定时公安机关行使第74条第1款、第76条、第77条、第78条行政处罚权的裁量触发成立。 | `article82Paragraph1_established, article82Paragraph1_gates, article82Paragraph1_established_iff, article82Paragraph1_negated_iff` |
| 82.2 | 构成违反治安管理行为与构成犯罪逐项独立，分别触发治安管理处罚与刑事责任转致。 | `article82Paragraph2_established, article82Paragraph2_gates, article82Paragraph2_firstTrigger_iff, article82Paragraph2_secondTrigger_iff` |

所引原文逐字核对仓库固定镜像逐条规范层（CnLawNational.N.Ecology.S002），全法共84条。既有登记第77条不重证；第70条处分与上级处罚权、第71条侵权责任、第72条国有林业企业事业单位处分、第83条定义、第84条施行日期不在本专题内。第81条第1款冒号后列举情形镜像未逐项给出原文，以单一外部事实入参；第81条第2款标准制定不在结论内。罚款、价值、价款与费用以整数分计、档次含本数，金额负数区间无结果；补种株数以自然数计。「可以处……以下」区间下限为零表示裁量可以不处。责令停止违法行为、责令限期恢复、没收不在结论内；转致、费用承担、处分、停产停业整顿只核触发。待法学复核：第81条列举情形补齐与逐项拆分、林木价值与恢复费用核定口径、明知认定、第79条处分触发是否以逾期为前提、临时使用林地一年期间起算。
