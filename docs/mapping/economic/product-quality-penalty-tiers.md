## 产品质量法禁止生产销售的罚款档次、从轻减轻资格与民事赔偿优先

《中华人民共和国产品质量法》 · cn_05_013 · 2018-12-29 第三次修正并施行 · 核对 2026-12-18

模块 `CnLaw.Semantics.Economic.ProductQuality.PenaltyTiers` · 命名空间 `CnLaw.Semantics.Economic.ProductQuality.PenaltyTiers`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 49 | 生产、销售不符合保障人体健康和人身、财产安全的国家标准、行业标准的产品确立时罚款为货值金额等值至三倍，下限恒不高于上限；有违法所得、情节严重分别独立门控没收违法所得与吊销营业执照，一项被否定或者未定不污染罚款区间；行为被否定时三项后果均被否定，行为未定时区间无结果且没收结论未定，不编码为零罚款。 | `article49_established`, `article49_gates_independent`, `article49_negated_undetermined`, `article49_floor_le_ceiling` |
| 50 | 掺杂掺假、以假充真、以次充好、以不合格产品冒充合格产品四类行为并列独立，任一确立（其余未定不阻断）罚款下限为不低于货值金额百分之五十的最小整数分、上限为货值金额三倍；货值金额101分时下限51分、100分时下限50分，下限的二倍不低于货值金额且下限减一分的二倍低于货值金额；上限与第49条上限相同，下限不高于第49条下限；四类均被否定时区间无结果且没收结论被否定，一类未定其余被否定时区间无结果。 | `article50_each_conduct_independent`, `article50_negated_undetermined`, `article50_floor_is_least_half`, `article50_odd_cent_boundary`, `article50_floor_le_ceiling`, `article50_ceiling_matches_article49` |
| 51 | 生产国家明令淘汰的产品与销售国家明令淘汰并停止销售的产品并列独立，任一确立罚款上限为货值金额等值，条文未设正的下限；上限恰与第49条下限相接；两类均被否定时区间无结果且吊销结论被否定，一类未定另一类被否定时区间无结果。 | `article51_each_conduct_independent`, `article51_negated_undetermined`, `article51_ceiling_meets_article49_floor` |
| 52 | 销售失效与销售变质的产品并列独立，任一确立罚款上限为违法销售产品货值金额二倍，条文未设正的下限；上限介于第51条上限与第49条上限之间；两类均被否定时区间无结果，一类未定另一类被否定时区间无结果且没收结论未定。 | `article52_each_conduct_independent`, `article52_negated_undetermined`, `article52_ceiling_between_51_and_49` |
| 53 | 伪造产品产地、伪造或者冒用他人厂名厂址、伪造或者冒用认证标志等质量标志三类行为并列独立，任一确立罚款上限为货值金额等值，条文未设正的下限，与第51条区间相同；三类均被否定时区间无结果，一类未定其余被否定时区间无结果。 | `article53_each_conduct_independent`, `article53_negated_undetermined`, `article53_ceiling_matches_article51` |
| 55 | 销售者销售第49条至第53条规定禁止销售的产品、有充分证据证明其不知道该产品为禁止销售的产品、如实说明进货来源三项均确立时具备从轻或者减轻处罚的资格；任一项被否定时不具备资格；任一项未定其余确立时资格未定，未定与被否定并存时被否定占先。资格成立不保证实际从轻或者减轻，减轻幅度属裁量。 | `article55_all_established`, `article55_each_negated_blocks`, `article55_undetermined_propagates` |
| 56 | 拒绝接受依法进行的产品质量监督检查确立时警告责令改正成立；拒不改正确立时停业整顿成立、情节特别严重确立时吊销营业执照成立，两项梯度后果独立，一项未定不阻断另一项；拒绝被否定时三项后果均被否定，拒绝未定时警告与停业整顿结论未定。 | `article56_refusal_only`, `article56_escalation_independent`, `article56_no_refusal_no_consequence` |
| 57.1 | 产品质量检验机构或者认证机构伪造检验结果或者出具虚假证明任一确立时，单位罚款五万元至十万元、直接负责的主管人员和其他直接责任人员罚款一万元至五万元，单位下限恰与个人上限在五万元相接；主体不符或者两类行为均被否定时区间无结果且取消资格结论被否定，一类行为未定另一类被否定时区间无结果；违法所得未定时没收结论未定但不阻断情节严重确立时的取消资格。 | `article57Paragraph1_each_conduct_independent`, `article57Paragraph1_unit_floor_meets_person_ceiling`, `article57Paragraph1_gates` |
| 61 | 知道或者应当知道属于禁止生产、销售的产品而提供运输、保管、仓储等便利条件确立，或者为以假充真的产品提供制假生产技术确立时，没收全部相应收入成立，罚款下限为不低于违法收入百分之五十的最小整数分、上限为违法收入三倍，违法收入为零时区间为零至零；明知、应知均被否定时提供便利条件一支不触发，但提供制假生产技术一支条文未附加明知或者应知门控；明知未定、应知被否定且制假技术被否定时区间无结果。 | `article61_convenience_branch`, `article61_technology_branch_without_knowledge`, `article61_undetermined_propagates`, `article61_zero_income` |
| 63 | 隐匿、转移、变卖、损毁被市场监督管理部门查封、扣押的物品四类行为并列独立，任一确立罚款为该物品货值金额等值至三倍，与第49条区间相同；有违法所得确立时没收违法所得成立；四类均被否定时区间无结果且没收结论被否定，一类未定其余被否定时区间无结果。 | `article63_each_conduct_independent`, `article63_negated_undetermined`, `article63_range_matches_article49` |
| 64 | 应当承担民事赔偿责任和缴纳罚款、罚金确立时，财产足以同时支付（含恰好相等）两项全额支付；财产不足以支付民事赔偿时财产全额先付民事赔偿、罚款罚金支付为零；财产付清民事赔偿后有剩余但不足以付清罚款罚金时，民事赔偿全额、罚款罚金支付剩余财产；两项支付合计恒为财产与两项总额的较小者，各不超过本项金额，且罚款罚金只要支付为正，民事赔偿必已全额支付；责任被否定或者未定时无分配结果。 | `article64_sufficient_pays_both`, `article64_exactly_sufficient`, `article64_insufficient_civil_first`, `article64_partial_fine_after_civil`, `article64_conservation`, `article64_fine_paid_implies_civil_full`, `article64_negated_undetermined` |
| 72 | 第49条至第54条、第62条、第63条所规定的货值金额，有标价时以违法生产、销售产品的标价计算且市场价格数值不参与计算，没有标价时按照同类产品的市场价格计算且标价数值不参与计算；是否有标价未定时货值金额无结果。 | `article72_tagged_and_untagged`, `article72_irrelevant_value_ignored` |

所引原文逐字核对仓库固定镜像逐条规范层（CnLawNational.N.Economic.S013，锚点 lexifina/china-law@8cfb75cfc5），全法共74条。既有登记第15、26、27、28、33、36、40、41、42、43、45、54条不重证；第54条产品标识罚款、第57条第2、3款赔偿与连带责任、第58条连带责任、第59条广告虚假宣传转致、第60、62条没收与服务业经营者使用、第65至71条工作人员与机关责任、第73、74条不在本专题内。罚款区间界限、货值金额与违法所得、违法收入均以整数分计，倍数档含本数；「百分之五十以上」下限取不低于该金额百分之五十的最小整数分，条文只设上限时下限记为零只表示未规定正的最低罚款。事实未定时按强克莱尼三值语义传播，未定只在可能影响结论时使区间无结果；区间无结果不编码为零罚款。「可以从轻或者减轻处罚」只核资格条件，不建模为必然减轻。待法学复核：百分之五十下限在奇数分货值金额时的整数分取整口径；第56条情节特别严重吊销营业执照是否以拒不改正为前提；第61条提供制假生产技术一支是否另需明知或者应知；第64条未付罚款、罚金在财产恢复后的追缴与执行顺序。
