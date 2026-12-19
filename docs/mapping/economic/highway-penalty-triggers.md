## 公路法法律责任触发、罚款幅度与处置分流

《中华人民共和国公路法》 · cn_05_026 · 2017-11-04第五次修正、2017-11-05施行本 · 核对 2026-12-18

模块 `CnLaw.Semantics.Economic.HighwayProtection.PenaltyTriggers` · 命名空间 `CnLaw.Semantics.Economic.HighwayProtection.PenaltyTriggers`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 75 | 违反本法第二十五条规定，未经有关交通主管部门批准擅自施工，触发交通主管部门可以责令停止施工与可以处五万元以下罚款。罚款拟定额以整数分核对，零分表示不处罚款。 | `article75_established`, `article75_gates`, `article75_characterization` |
| 77 | 违反本法第四十六条的规定造成公路路面损坏、污染或者影响公路畅通，或者违反本法第五十一条规定将公路作为试车场地，触发责令停止违法行为与可以处五千元以下罚款；两项并列情形与损坏、污染、影响畅通逐项独立入参。罚款拟定额以整数分核对。 | `article77_established`, `article77_gates`, `article77_characterization` |
| 78 | 违反本法第五十三条规定造成公路损坏而未报告，触发处一千元以下罚款；条文未写可以，拟定罚款额触发确立时须为正且不超过一千元，以整数分核对。 | `article78_established`, `article78_gates`, `article78_characterization` |
| 79 | 违反本法第五十四条规定在公路用地范围内设置公路标志以外的其他标志，触发责令限期拆除与可以处二万元以下罚款；逾期不拆除另触发由交通主管部门拆除且费用由设置者负担。罚款拟定额以整数分核对。 | `article79_established`, `article79_gates`, `article79_characterization` |
| 80 | 违反本法第五十五条规定未经批准在公路上增设平面交叉道口，触发责令恢复原状与处五万元以下罚款；条文未写可以，拟定罚款额触发确立时须为正且不超过五万元，以整数分核对。 | `article80_established`, `article80_gates`, `article80_characterization` |
| 81 | 违反本法第五十六条规定在公路建筑控制区内修建建筑物、地面构筑物，或者擅自埋设管线、电缆等设施，触发责令限期拆除与可以处五万元以下罚款；逾期不拆除另触发由交通主管部门拆除且费用由建筑者、构筑者承担。罚款拟定额以整数分核对。 | `article81_established`, `article81_gates`, `article81_characterization` |
| 82 | 本章规定由交通主管部门行使的行政处罚权和行政措施，不属于第七十四条、第七十五条规定的情形时，可以依照第八条第四款的规定由公路管理机构行使。 | `article82_established`, `article82_gates`, `article82_characterization` |
| 83 | 阻碍公路建设或者公路抢修致使不能正常进行、尚未造成严重损失，触发依照治安管理处罚法处罚；损毁公路或者擅自移动公路标志可能影响交通安全、尚不够刑事处罚，触发适用道路交通安全法第九十九条；拒绝或者阻碍公路监督检查人员依法执行职务未使用暴力威胁方法，触发依照治安管理处罚法处罚。 | `article83Paragraph1_established`, `article83Paragraph1_gates`, `article83Paragraph1_characterization`, `article83Paragraph2_established`, `article83Paragraph2_gates`, `article83Paragraph2_characterization`, `article83Paragraph3_established`, `article83Paragraph3_gates`, `article83Paragraph3_characterization` |
| 84 | 违反本法有关规定构成犯罪，触发依法追究刑事责任。 | `article84_established`, `article84_gates`, `article84_characterization` |
| 85 | 违反本法有关规定对公路造成损害，触发依法承担民事责任；对公路造成较大损害的车辆，触发立即停车、保护现场、报告公路管理机构且接受调查处理后方得驶离。 | `article85Paragraph1_established`, `article85Paragraph1_gates`, `article85Paragraph1_characterization`, `article85Paragraph2_established`, `article85Paragraph2_gates`, `article85Paragraph2_characterization` |
| 86 | 交通主管部门、公路管理机构的工作人员玩忽职守、徇私舞弊或者滥用职权，构成犯罪触发依法追究刑事责任，尚不构成犯罪触发依法给予行政处分；两类主体与三类行为逐项独立入参，犯罪未定时两项均保留未定。 | `article86_established`, `article86_gates`, `article86_characterization` |

所引原文逐字核对仓库固定镜像逐条规范层（CnLawNational.N.Economic.S026），全法共87条。既有登记第74条、在审专题第33、58至61、64、65条不重证；第76条镜像未收列举各项、第87条施行不在本专题内。并列行为、并列主体、并列处置逐项独立入参，逾期、构成犯罪等附加事实未定时只影响依赖该事实的结论、未定不塌陷为否定；罚款拟定额以整数分核对，可以处上限以下罚款的裁量性罚款零分表示不处罚款，处上限以下罚款触发确立时拟定额须为正，负数拟定额保留未定。待法学复核：第78、80条处上限以下罚款的下限与零分口径、第82条依照第八条第四款授权安排的具体条件、第85条较大损害的认定标准。
