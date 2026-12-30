## 军人保险监督检查与举报、投诉

[军人保险法](https://www.nhsa.gov.cn/art/2012/4/27/art_104_6421.html)第42、44条，2012年4月27日通过，[自2012年7月1日起施行](https://jjjcz.mee.gov.cn/djfg/gjflfg/fl/201204/t20120401_444444.html)。分别核查监督机关、受检者、举报投诉人、收件方和有权处理者。

模块和定理前缀为 `CnLaw.Semantics.Social.MilitaryInsurance.InspectionAndComplaints`。

| 条文 | 法律判断 | 定理 |
| --- | --- | --- |
| 第42条第1款 | 军队后勤（联勤）机关和地方社会保险行政部门应分别依职责检查单位和个人守法情况。 | `supervision_gap_iff`、`supervision_gap_excluded` |
| 第42条第2款 | 受检单位和个人须如实提供相关资料。即便没有应提供的资料，也不得拒绝检查、谎报或瞒报。 | `cooperation_gap_iff`、`cooperation_gap_excluded`、`no_material_does_not_excuse_refusal` |
| 第42条 | 检查职责、如实提供资料和禁止妨碍检查分别定位到两款。 | `inspection_sources` |
| 第44条第1款 | 任何单位或个人均可对违反本法的行为举报、投诉，无须证明本人受损。 | `reporting_right_iff`、`reporting_right_excluded` |
| 第44条第2款 | 收件方对职责内事项依法处理。职责外须书面通知并移交有权处理者。两条路径均未完成时，职责待核仍可确认有缺口。 | `routing_gap_iff`、`routing_gap_excluded`、`outside_needs_both_steps`、`uncertain_remit` |
| 第44条第2款 | 有权处理者应及时处理，不得推诿。收件方已移交不保证有权者已履职。 | `handling_gap_iff`、`handling_gap_excluded`、`transfer_does_not_settle_handling` |
| 第44条 | 举报、投诉权定位到第一款，分流和有权机关的处理要求定位到第二款。 | `complaint_sources` |
