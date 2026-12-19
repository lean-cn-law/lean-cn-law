## 社会保险法法律责任触发、罚款幅度与处置分流

《中华人民共和国社会保险法》 · cn_06_020 · 2018-12-29修正施行本（2010年10月28日通过） · 核对 2026-12-18

模块 `CnLaw.Semantics.Social.SocialInsurance.PenaltyTriggers` · 命名空间 `CnLaw.Semantics.Social.SocialInsurance.PenaltyTriggers`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 84 | 不办理登记触发责令改正，逾期不改正另触发两项罚款。 | `article84_established`, `article84_gates`, `article84_characterization` |
| 84 | 用人单位罚款一倍至三倍应缴数额，端点含本数，基数非正未定。 | `article84FineEmployer_established`, `article84FineEmployer_gates`, `article84FineEmployer_characterization` |
| 84 | 责任人员罚款五百元至三千元，端点含本数。 | `article84FinePersonnel_established`, `article84FinePersonnel_gates`, `article84FinePersonnel_characterization` |
| 85 | 拒不出具终止或者解除劳动关系证明任一触发转致处理。 | `article85_established`, `article85_gates`, `article85_characterization` |
| 87 | 法定主体三种手段任一骗取基金支出触发退回与罚款，服务机构与执业资格分别门控解除协议与吊销资格。 | `article87_established`, `article87_gates`, `article87_characterization` |
| 87 | 罚款二倍至五倍骗取金额，端点含本数。 | `article87Fine_established`, `article87Fine_gates`, `article87Fine_characterization` |
| 88 | 三种手段任一骗取待遇触发退回与罚款。 | `article88_established`, `article88_gates`, `article88_characterization` |
| 88 | 罚款二倍至五倍骗取金额，与第87条同幅。 | `article88Fine_established`, `article88Fine_gates`, `article88Fine_characterization` |
| 89 | 列举行为之一触发改正与处分，造成损失另触发赔偿；镜像止于冒号。 | `article89_established`, `article89_gates`, `article89_characterization` |
| 90 | 擅自更改基数或者费率，少收触发追缴、多收触发退还，任一方向另触发处分。 | `article90_established`, `article90_gates`, `article90_characterization` |
| 91 | 五类行为任一触发追回与处分，有违法所得另触发没收。 | `article91_established`, `article91_gates`, `article91_characterization` |
| 92 | 五类主体泄露两类信息任一触发处分，造成损失另触发赔偿。 | `article92_established`, `article92_gates`, `article92_characterization` |
| 93 | 国家工作人员在管理、监督工作中三类行为任一触发处分。 | `article93_established`, `article93_gates`, `article93_characterization` |
| 94 | 违反本法规定且构成犯罪触发刑事责任。 | `article94_established`, `article94_gates`, `article94_characterization` |

所引原文逐字核对仓库固定镜像逐条规范层（CnLawNational.N.Social.S020），全法共98条。既有登记仅第41条，不重证；第86条未按时足额缴费已有既有模块建模，不在本专题内；第95至97条参加保险与被征地农民安排、第98条施行不在本专题内。第89条引文在镜像中止于冒号，列举行为以「有列举行为之一」为单一外部事实入参、不编码列举穷尽。罚款以人民币分整数计、区间含本数；倍数罚款基数非正或罚款为负保留未定。并列主体、行为与处置逐项独立入参，析取为强克莱尼语义，未定只在可能影响结果时传播。待法学复核：第84条应缴数额核定与期限改正认定、第85条劳动合同法处理内容、第87条主体类别与「等」范围及资格吊销程序、第88条待遇骗取认定、第89条列举行为穷尽与损失赔偿范围、第90条基数费率更改认定与追缴退还数额、第91条违规投资运营认定与没收范围、第92条信息泄露认定与赔偿范围、第93条处分档次、第94条罪名与刑罚。
