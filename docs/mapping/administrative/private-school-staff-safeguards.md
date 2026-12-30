---

## 民办学校任教资格、教师培训和教职工保障

[民办教育促进法](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_7d481035209f42e39f2b0c0557f8b9b5.html)第 29 至 31 条采用 [2018 年 12 月 29 日施行的第三次修正文本](https://www.12371.cn/2018/12/30/ARTI1546152267123348.shtml)。对应[核查案例](../../topics/administrative/private-school-staff-safeguards.md)。

模块和定理前缀为 `CnLaw.Semantics.Administrative.PrivateEducation.TeacherAndStaffSafeguards`。

| 条文 | 法律判断 | 定理 |
| --- | --- | --- |
| 第29条 | 民办学校聘任的教师须有国家规定的任教资格。聘任事实或资格待核时，不能仅凭缺少材料认定资格欠缺。 | `qualification_gap_iff`、`appointment_pending` |
| 第30条 | 民办学校对教师负有思想品德教育和业务培训两项义务。任一项确未开展即有缺口，教师持证也不能替代。 | `training_gap_iff`、`independent_training` |
| 第31条第1款 | 民办学校的教师和其他教职工都在保障范围内。 | `staff_scope_iff` |
| 第31条第1款 | 工资或福利待遇未依法保障，或所查的其他合法权益未获保障，均可形成缺口。判断其他权益需区分合法性和实际保障。 | `treatment_gap_iff`、`treatment_gap_excluded` |
| 第31条第1款 | 非教师职工也受待遇保障。所查其他权益的合法性未明时，不能仅凭未保障认定缺口。 | `nonteaching_staff` |
| 第31条第1款 | 法定社会保险费应缴且到期而未依法缴纳才形成该项缺口。到期或缴费证据不明须保留待核。 | `premium_gap_iff`、`premium_evidence` |
| 第31条第2款 | 国家鼓励学校按国家规定为教职工办理补充养老保险。该安排不能抵销法定缴费，未办理也不能据此认定欠缴。 | `encouraged_pension_iff`、`no_offset` |
| 第29条 | 锁定任教资格、教育培训和两款教职工保障的版本与条款位置，并核对两款共用的人员范围来源。 | `staff_sources` |
