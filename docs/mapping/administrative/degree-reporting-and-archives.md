---

## 学位法第 29、30 条的授予记录与档案

[学位法](https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202404/t20240426_1127804.html)于 2024 年 4 月 26 日通过，[2025 年 1 月 1 日施行](https://www.moe.gov.cn/jyb_xwfb/s6052/moe_838/202404/t20240426_1127760.html)。缺口限于正在核对的具体义务，不推导学位无效。

模块和定理前缀为 `CnLaw.Semantics.Administrative.Degree.ReportingAndArchives`。

| 条文 | 法律判断 | 定理 |
| --- | --- | --- |
| 第29条 | 学位授予单位按学位评定委员会的授予决议公布名单、颁发学位证书并向省级学位委员会报送。缺一项即有相应履行缺口。 | `award_gap_iff`、`award_gap_excluded` |
| 第29条 | 证书已发不能补足漏报。授予决议或报送证据不足时，保留待核。 | `award_evidence` |
| 第29条 | 省级学位委员会将本行政区域的授予信息报国务院学位委员会备案。授予单位已经报省，仍须查省级报备案。 | `filing_gap_iff`、`two_reporting_steps` |
| 第30条第1款 | 学位授予单位保存申请材料及应存的论文、实践成果等档案，逐项核查应存范围和实际保存。 | `archive_gap_iff`、`archive_gap_excluded` |
| 第30条第1款 | 仅有实践成果时，论文确定不属应存范围与范围待核会产生不同结果。 | `practice_record_only` |
| 第30条第1款 | 博士学位论文应交存时，须同时交存国家图书馆和有关专业图书馆。任一端缺失即可确认缺口。 | `deposit_gap_iff`、`deposit_gap_excluded` |
| 第30条第1款 | 保存档案不能替代交存。单端交存、非博士学位论文和当前应否交存待核须分别判断。 | `custody_and_deposit` |
| 第30条第2款 | 学位论文、实践成果或授予过程涉密时，对涉密事项须按保密法律、行政法规和国家有关保密规定加强管理。 | `secrecy_gap_iff`、`secrecy_gap_excluded` |
| 第30条第2款 | 仅授予过程涉密也要核查措施及其合规性，涉密事实不明时不径行定性。 | `process_alone_classified` |
| 第29条及第30条 | 核对五处引文的版本与条款位置。 | `degree_record_sources` |
