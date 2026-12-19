## 电子签名法适用范围与证据禁止、认证业务与监督、境外证书效力与法律责任分流

《中华人民共和国电子签名法》 · cn_03_019 · 2019-04-23第二次修正本 · 核对 2026-12-18

模块 `CnLaw.Semantics.CivilCommercial.ElectronicSignature.ScopeCertificationLiability` · 命名空间 `CnLaw.Semantics.CivilCommercial.ElectronicSignature.ScopeCertificationLiability`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 2 | 数据同时位于数据电文中、以电子形式所含或者所附、用于识别签名人身份并表明签名人认可其中内容时，落入本款电子签名的定义；所含与所附为并列两种形式，任一确立即可，未定只在可能影响结果时传播。 | `article2Para1_established`, `article2Para1_gates`, `article2Para1_characterization` |
| 2 | 信息以电子、光学、磁或者类似手段之一生成、发送、接收或者储存之一时，落入本款数据电文的定义；手段与处理方式各自并列独立入参，任一分支确立时其余未定不污染。 | `article2Para2_established`, `article2Para2_gates`, `article2Para2_characterization` |
| 3 | 文书为民事活动中的合同或者其他文件、单证等文书时，当事人约定使用或者约定不使用电子签名、数据电文均落入本款许可范围；使用与不使用为并列约定内容，任一确立即可。 | `article3Para1_established`, `article3Para1_gates`, `article3Para1_characterization` |
| 3 | 当事人约定使用电子签名、数据电文的文书，仅因为其采用电子签名、数据电文的形式而否定其法律效力时，触发本款不得否定的禁止；否定若另有形式以外依据，不在本款结论内。 | `article3Para2_established`, `article3Para2_gates`, `article3Para2_characterization` |
| 3 | 文书涉及婚姻、收养、继承等人身关系，涉及停止供水、供热、供气等公用事业服务，或者属于法律、行政法规规定的不适用电子文书的其他情形之一时，落入本款前款规定不适用的范围；三类情形并列独立入参。 | `article3Para3_established`, `article3Para3_gates`, `article3Para3_characterization` |
| 7 | 数据电文仅因为其是以电子、光学、磁或者类似手段生成、发送、接收或者储存的而被拒绝作为证据使用时，触发本条不得拒绝的禁止；手段与处理方式并列独立入参，任一分支确立时其余未定不污染。 | `article7_established`, `article7_gates`, `article7_characterization` |
| 16 | 电子签名需要第三方认证，且提供者为依法设立的电子认证服务提供者时，触发本条由该提供者提供认证服务的条件；需要第三方认证未定或者提供者依法设立未定时保留未定，不编码为不得认证。 | `article16_established`, `article16_gates`, `article16_characterization` |
| 19 | 主体为电子认证服务提供者，制定并公布符合国家有关规定的电子认证业务规则，并向国务院信息产业主管部门备案时，五项要件同时确立才满足本款义务；制定、公布、备案互不替代。 | `article19Para1_established`, `article19Para1_gates`, `article19Para1_characterization` |
| 19 | 电子认证业务规则包括责任范围、作业操作规范与信息安全保障措施时，满足本款明示列举事项的要求；「等事项」为开放列举，本结论不排除规则还应包括其他事项。 | `article19Para2_established`, `article19Para2_gates`, `article19Para2_characterization` |
| 22 | 主体为电子认证服务提供者时，保证证书内容在有效期内完整、准确触发第一项保证义务；保证依赖方能够证实或者了解证书所载内容及其他有关事项触发第二项保证义务，证实与了解并列任一即可，两项互不替代。 | `article22_established`, `article22_gates`, `article22_characterization` |
| 24 | 主体为提供者、妥善保存认证信息且保存期限至少为证书失效后五年时满足保存要求，恰满五年满足、不足五年不满足。 | `article24_established`, `article24_gates`, `article24_characterization` |
| 25 | 主体为国务院信息产业主管部门并依照本法时，制定电子认证服务业的具体管理办法触发第一项权限；对电子认证服务提供者依法实施监督管理触发第二项权限，两项互不替代。 | `article25_established`, `article25_gates`, `article25_characterization` |
| 26 | 境外电子认证服务提供者在境外签发的证书，经国务院信息产业主管部门根据有关协议或者对等原则核准后，具有与依照本法设立的提供者签发证书同等的法律效力；协议与对等原则为并列核准依据，任一确立即可，未核准不编码为证书无效。 | `article26_established`, `article26_gates`, `article26_characterization` |
| 29 | 未经许可提供认证服务触发责令停止、另有违法所得触发没收；违法所得三十万元以上罚款一至三倍、不足三十万元罚款十万至三十万元，恰达三十万元落入倍数档。 | `article29_established`, `article29_gates`, `article29_characterization`, `article29_below_threshold`, `article29Triggers_established`, `article29Triggers_gates`, `article29Triggers_characterization` |
| 30 | 提供者暂停或者终止服务、未在六十日前报告且对象为直接负责的主管人员时，罚款区间一万元至五万元。 | `article30_established`, `article30_gates`, `article30_characterization` |
| 31 | 提供者不遵守认证业务规则、未妥善保存与认证相关的信息或者有其他违法行为之一时，触发责令限期改正；逾期未改正另触发吊销许可证书与直接负责的主管人员和其他直接责任人员十年内不得从事电子认证服务；吊销后另触发公告并通知工商行政管理部门，三项处置分层触发。 | `article31_established`, `article31_gates`, `article31_characterization` |
| 32 | 伪造、冒用或者盗用他人的电子签名并构成犯罪时，触发依法追究刑事责任；给他人造成损失时触发依法承担民事责任，两路独立，构成犯罪未定不污染民事责任一路。 | `article32_established`, `article32_gates`, `article32_characterization` |
| 33 | 监督管理部门工作人员不依法履行行政许可或者监督管理职责时，触发依法给予行政处分；另构成犯罪时触发依法追究刑事责任，构成犯罪未定不污染行政处分一路。 | `article33_established`, `article33_gates`, `article33_characterization` |
| 35 | 主体为国务院或者国务院规定的部门，依据本法制定政务活动或者其他社会活动中使用电子签名、数据电文的具体办法时，落入本条许可范围；「可以」不编码为必须制定。 | `article35_established`, `article35_gates`, `article35_characterization` |

所引原文逐字核对仓库固定镜像逐条规范层（CnLawNational.N.CivilCommercial.S019），全法共36条。既有登记第4、5、6、9、10、11、12、13、14、15、17、18、20、23、27、28条不重证；第3条第3款引文止于冒号，三类不适用文书文字取自镜像规范层同一节点例外字段；第8条真实性审查因素与第21条证书载明内容镜像引文止于列举前，本专题收窄不建模并披露；第1、34、36条不在本专题内。并列主体、并列行为、并列处置逐项独立入参，析取为强克莱尼语义，未定只在可能影响结果时传播；金额整数分，保存期限整数月。待法学复核：第3条第3款「等」范围与除外对第2款的阻断方式、第7条与第8条真实性审查衔接、第19条备案缺口效力与「等事项」范围、第24条五年起算时点、第26条核准程序、第29条违法所得核定与区间裁量、第30条六十日起算、第31条改正期限与十年禁入起算、第32、33条罪名刑罚与处分档次。
