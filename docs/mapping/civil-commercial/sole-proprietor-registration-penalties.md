## 个人独资企业违法登记、使用名称与执照的责任如何区分？

模块 `CnLaw.Semantics.CivilCommercial.SoleProprietorship.RegistrationPenalties`，命名空间 `CnLaw.Semantics.SoleProprietorship.RegistrationPenalties`。[Lean 模型](../../../CnLaw/Semantics/CivilCommercial/SoleProprietorship/RegistrationPenalties.lean)

[《中华人民共和国个人独资企业法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_519614134f3c4afa9d7cd373b5491fdb.html)（cn_03_014，1999-08-30通过，2000-01-01施行），见[现行有效法律目录](https://www.samr.gov.cn/fgs/sjdt/art/2026/art_93a4fbac2ce14ab6baab60b0cd452ef4.html)。

| 法条 | 责任及边界 | 定理 |
| --- | --- | --- |
| 第33条 | 虚假文件或其他欺骗手段须与据此违法取得登记相结合。责令改正，罚款上限5000元。仅严重时并处吊销。 | `fraud_report`, `fraud_revocation` |
| 第34条 | 实际使用与登记不符的名称违反本法时，限期改正，罚款上限2000元。本条未给具体期限。 | `mismatch_report`, `mismatch_fine` |
| 第35条 | 第1款的涂改、出租、转让任一成立，责令改正，没收违法所得，罚款上限3000元。严重时吊销。 | `misuse_report`, `misuse_confiscation` |
| 第35条 | 第2款伪造触发停业、没收违法所得和最高5000元罚款。构成犯罪另追刑责。3000.01元已超第1款上限，仍在第2款上限内。 | `forgery_report`, `forgery_crime`, `different_caps` |

金额按分比较，含上限。罚款依据和拟罚额是否在上限内分别输出，零只参与数值比较。严重性或犯罪待核时，已确定的基础责任保留。强三值逻辑下，否定要件可排除合取，肯定选项可满足析取。各款独立核查，否定只排除该款依据。抽取主体补入的“个人”不增加适用条件。未处理其他规范竞合、处罚减免、具体罚额、违法所得计算或定罪。
