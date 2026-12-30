---

## 学校和其他教育机构的权利

依据[教育部公布的《中华人民共和国教育法》](https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202107/t20210730_547843.html)第 29 条，采用 2021 年 4 月 29 日第三次修正、[4 月 30 日起施行](https://www.moe.gov.cn/jyb_xxgk/moe_1777/moe_1778/202104/t20210430_529302.html)的文本。

模块和定理前缀为 `CnLaw.Semantics.Administrative.Education.SchoolPowers`。

| 条文 | 法律判断 | 定理 |
| --- | --- | --- |
| 第29条第1款第1项 | 章程须适用于本次自主管理行为，另查行为是否符合章程。 | `charter_scope` |
| 第29条第1款第2项 | 核对机构是否组织实施教育教学活动。 | `teaching_scope` |
| 第29条第1款第3项 | 招收对象可以是学生，也可以是其他受教育者。入学前不要求已取得学籍。 | `admission_scope` |
| 第29条第1款第4项 | 学籍管理、奖励和处分分别核对受教育关系。 | `learner_scope` |
| 第29条第1款第5项 | 颁发的学业证书要与该受教育者的学业相应。 | `certificate_scope` |
| 第29条第1款第6项 | 聘任看拟任岗位，奖惩另查教师或其他职工身份。 | `staff_scope`、`initial_appointment` |
| 第29条第1款第4、6项 | 同一人的受教育关系和任职关系分别支持相应的处分依据。 | `discipline_roles` |
| 第29条第1款第7项 | 管理、使用设施或经费时均须核对是否属于本单位。 | `resource_scope` |
| 第29条第1款第8项 | 无论组织还是个人，都须查明其对教育教学活动的干涉具有非法性，才能据本项拒绝。 | `refusal_scope`、`interference_actor` |
| 第29条第1款第9项 | 前列以外的其他权利须有法律或法规依据。 | `other_right_scope` |
| 第29条第2款 | 国家保护机构的合法权益。合法利益的保护范围独立于其他权利的兜底项。 | `protection_scope`、`interest_without_residual` |
| 第29条 | 核对引领句、九项权利和国家保护条款的法源位置。 | `school_power_sources` |
