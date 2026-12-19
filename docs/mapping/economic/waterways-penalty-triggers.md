## 航道法恢复通航、法律责任触发与罚款档次

《中华人民共和国航道法》 · cn_05_046 · 2016-07-02 修正并施行本 · 核对 2026-12-18

模块 `CnLaw.Semantics.Economic.Waterways.PenaltyTriggers` · 命名空间 `CnLaw.Semantics.Economic.Waterways.PenaltyTriggers`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 37 | 本法施行前建设的拦河闸坝造成通航河流断航、需要恢复通航且具备建设通航建筑物条件，触发提出恢复通航方案并报本级人民政府决定；三项条件逐项独立入参并合取。 | `article37_established`, `article37_gates`, `article37_characterization` |
| 38 | 航道建设、勘察、设计、施工、监理单位任一在航道建设活动中违反本法规定，触发由县级以上人民政府交通运输主管部门依照有关招标投标和工程建设管理的法律、行政法规的规定处罚；五类主体逐项独立入参。 | `article38_established`, `article38_gates`, `article38_characterization` |
| 41 | 在通航水域上建设桥梁等建筑物、建设单位未按照规定设置航标等设施，触发责令改正与五万元以下罚款（0分至5000000分，含本数）；两项条件合取。 | `article41_established`, `article41_gates`, `article41_characterization` |
| 42 | 有第42条列举行为之一，触发责令改正，对单位处五万元以下罚款（0分至5000000分）、对个人处二千元以下罚款（0分至200000分），造成损失另触发赔偿责任；列举行为逐项独立入参，单位与个人主体分别门控各自罚款区间。 | `article42_established`, `article42_gates`, `article42_characterization` |
| 43 | 在砂石禁采区采砂、无证采砂、未按批准的范围或者作业方式采砂等非法采砂任一确立，触发依照有关法律、行政法规的规定处罚；各情形逐项独立入参。 在航道或者航道保护范围内采砂并损害航道通航条件，触发责令停止违法行为、没收违法所得、可以扣押或者没收非法采砂船舶与五万元以上三十万元以下罚款（5000000分至30000000分，含本数），造成损失另触发赔偿责任。 | `article43Paragraph1_established`, `article43Paragraph1_gates`, `article43Paragraph1_characterization`, `article43Paragraph2_established`, `article43Paragraph2_gates`, `article43Paragraph2_characterization` |
| 44 | 污染环境、破坏生态或者有其他环境违法行为任一确立，触发依照《中华人民共和国环境保护法》等法律的规定处罚；三类行为逐项独立入参。 | `article44_established`, `article44_gates`, `article44_characterization` |
| 45 | 交通运输主管部门或者其他有关部门不依法履行本法规定的职责，触发对直接负责的主管人员和其他直接责任人员依法给予处分。 负责航道管理的机构不依法履行本法规定的职责，触发由其上级主管部门责令改正与对直接负责的主管人员和其他直接责任人员依法给予处分。 | `article45Paragraph1_established`, `article45Paragraph1_gates`, `article45Paragraph1_characterization`, `article45Paragraph2_established`, `article45Paragraph2_gates`, `article45Paragraph2_characterization` |
| 46 | 违反本法规定构成违反治安管理行为触发治安管理处罚，构成犯罪触发刑事责任；两路独立入参互不替代。 | `article46_established`, `article46_gates`, `article46_characterization` |

所引原文逐字核对仓库固定镜像逐条规范层（CnLawNational.N.Economic.S046），全法共48条；镜像将条件与处置分字段存放的条文，引文按各字段拼合的完整原文核对，待语料修复后复核。既有登记第24、25、26、27、28、29、31、32、33、39、40条不重证，第47条专用航道不适用与第48条施行不在本专题内。金额以整数分计、档次含本数；并列行为、并列主体、并列处置逐项独立入参，造成损失、构成违反治安管理行为、构成犯罪等附加事实未定时只影响依赖该事实的结论。待法学复核：第42条单位与个人主体竞合时两罚款区间的适用关系、第43条第2款扣押与没收非法采砂船舶的选择标准、第46条构成犯罪是否以违反本法规定为前提。
