## 职业病危害中的设备禁令、作业转移和隐瞒责任

依据[职业病防治法](https://wjw.beijing.gov.cn/zwgk_20040/zcwj2022/flfg/202304/t20230407_2992844.html)第30至32条及[主席令24号](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/201912/t20191211_1055760.html)。同一作业的转出者和接收者分开判断。“排除”只排除所查结论。具体处罚及工伤救济另查。

模块和定理前缀为 `CnLaw.Semantics.Social.OccupationalDisease.ProhibitedInputsAndTransfers`。

| 条文 | 法律判断 | 定理 |
| --- | --- | --- |
| 第30条 | 设备或者材料须同时符合国家明令禁止使用和可能产生职业病危害两项条件。生产、经营、进口或使用有其一即可，进口后未使用仍可触发。 | `dealing_breach_iff`、`dealing_breach_excluded`、`import_without_use` |
| 第30条 | 核对禁令的法律、版次、条号和款次。 | `dealing_source` |
| 第31条 | 转出一方的禁令看作业是否产生职业病危害、接收者是否欠缺职业病防护条件和转移行为是否成立。 | `transfer_breach_iff`、`transfer_breach_excluded` |
| 第31条 | 接受一方的禁令要求其欠缺职业病防护条件，且接受了产生职业病危害的作业。 | `acceptance_breach_iff`、`acceptance_breach_excluded` |
| 第31条 | 固定其余事实后，改变一方的行为记录不改变对另一方的判断。接收者具备防护条件则两项违反都排除。 | `separate_acts`、`shared_protection_boundary`、`transfer_and_open_acceptance` |
| 第31条 | 将两个方向的禁令定位到同一条款。 | `assignment_sources` |
| 第32条 | 核对用人单位义务的适用范围、技术或工艺或设备或材料、实际采用及所查危害。 | `specific_hazard_iff`、`specific_hazard_excluded` |
| 第32条 | 对具体危害负有知悉义务而未实际知悉，才认定这项缺口。 | `knowledge_gap_iff`、`knowledge_gap_excluded` |
| 第32条 | 对隐瞒危害而采用所造成的后果，分别核对隐瞒、后果与因果关系。知悉危害并不排除隐瞒。 | `consequence_liability_iff`、`consequence_liability_excluded`、`knowledge_and_concealment` |
| 第32条 | 知悉要求和后果责任分别追溯到第32条。 | `adoption_sources` |
