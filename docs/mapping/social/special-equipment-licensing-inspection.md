## 特种设备许可决定与监督检查手续

模块 `CnLaw.Semantics.Social.SpecialEquipment.LicensingInspection`，命名空间 `CnLaw.Semantics.SpecialEquipment.LicensingInspection`。

[《中华人民共和国特种设备安全法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_ad5e293574484b48b45047ee0ede6099.html)（cn_06_022）于2013-06-29通过并公布，2014-01-01施行。2026-12-19核对市场监管总局正文，所引6款与固定镜像 `lexifina/china-law@8cfb75cf/法律/特种设备安全法` 一致。查阅[现行有效法律目录](https://www.samr.gov.cn/fgs/sjdt/art/2026/art_93a4fbac2ce14ab6baab60b0cd452ef4.html)并检索2026-08-28以后的修改决定，未检出该法新版。

| 条款 | 主管部门的义务和判断边界 | 定理 |
| --- | --- | --- |
| 58 | 条件、程序、安全技术规范任一明确不符，即不得许可。全部符合只排除本条障碍。 | `equipment_grant_bar_cases` |
| 59 | 对受理后已作出的决定，三十日内含第30日。第29、30日合限，第31日逾期。日数待核时期限未定。 | `equipment_decision_days`、`equipment_decision_endpoints` |
| 59 | 不予许可须向申请人书面说明理由。明确不予且未书面说明才确认违反。即使不得许可，实际决定未知时仍不能断定说明义务已触发。 | `equipment_refusal_reasons`、`equipment_bar_without_refusal` |
| 60 | 依法登记后须建立完整档案和信息查询系统，缺一即违反该组要求。即使未登记，达到报废条件仍须及时督促使用单位依法报废。 | `equipment_oversight_triggers` |
| 64 | 地方主管部门要求重复许可，须核生产单位是否依本法在异地取得同一许可。重复检验另核设备是否依本法在异地检验合格。两项分别判断，异地结果本身不构成违规。 | `equipment_repeat_license`、`equipment_repeat_inspection` |
| 65(3) | 二名以上含2名。1名不足，2名和3名均须再看有效执法证件出示情况。人数待核但确定未按要求出示时，两项合起来仍不合格。 | `equipment_team_count`、`equipment_team_endpoints`、`equipment_team_missing_count` |
| 66 | 每次检查要记录检查内容、发现的问题及处理情况。即使三类记录齐备，有关负责人拒签仍触发监察人员记明拒签情况的义务。 | `equipment_record_and_refusal` |
| 59、60、64–66 | 主管部门或业务范围未获确认时，相应判断未定。第64条分别核定生产单位和设备的适用范围。任一项范围未获确认，无论另一项范围和异地许可状态如何，该项均待核。 | `equipment_unconfirmed_scope` |

按同一事项核定事实，证据冲突的事实填未定。计入日数由外部依法核算起算、扣除和顺延。重复性也须另核，不能仅凭异地合格推断新周期检验属重复。第59条程序公开、第65条前两款和第66条签字归档顺序均未建模。缺少签名不能直接当作拒签，模型不判断记明拒签能否替代签字。
