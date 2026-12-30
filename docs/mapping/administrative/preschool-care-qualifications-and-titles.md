---

## 保育员和保健员的任职条件及幼儿园职称评审

[学前教育法](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_f87d2d6e02044a51a8298ef377cbe81b.html)第 39、40 条按 2024 年 11 月 8 日通过的文本核对，[第 85 条](https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202411/t20241108_1161363.html)规定自 2025 年 6 月 1 日施行。见[培训记录对照](../../topics/administrative/preschool-care-qualifications-and-titles.md)。

模块和定理前缀为 `CnLaw.Semantics.Administrative.Preschool.CareQualificationsAndTitles`。

| 条文 | 法律判断 | 定理 |
| --- | --- | --- |
| 第39条第1款 | 保育员须具备国家规定的学历并经过幼儿保育职业培训。按保育岗位核对，缺一即有缺口。 | `childcare_gap_iff` |
| 第39条第2款 | 卫生保健人员明列医师、护士和保健员。医护职称条款所指医师、护士均在此列，岗位列举本身不决定各园配备数量。 | `listed_post_iff`、`clinical_subset` |
| 第39条第2款 | 医师、护士须取得对应岗位的执业资格。持有护士资格不能补足医师资格，反向亦然。 | `license_gap_iff`、`license_gap_excluded`、`cannot_swap_licenses` |
| 第39条第2款 | 保健员须具备国家规定的学历并经过卫生保健专业知识培训。幼儿保育职业培训不能直接替代这一培训。 | `aide_gap_iff`、`different_training` |
| 第39条第3款 | 其他工作人员按有关规定核实任职资格。适用规定或符合情况不明时保留待核。 | `referral_gap_iff` |
| 第40条第1款 | 幼儿园教师职务或职称分为初级、中级和高级。核对层级不决定个人晋升。 | `teacher_grade_iff` |
| 第40条第2款 | 幼儿园教师职称评审标准须符合学前教育的专业特点和要求。 | `standard_gap_iff` |
| 第40条第3款 | 幼儿园卫生保健人员中的医师、护士纳入卫生专业技术人员职称系列。只具保健员身份不足以适用本款。 | `clinical_scope_iff`、`aide_outside_clinical` |
| 第40条第3款 | 在评审事项中，核对卫生专业技术人员职称系列和人力资源社会保障、卫生健康行政部门的组织评审职责。取得执业资格不能替代评审。 | `review_gap_iff`、`review_not_licensure` |
| 第39条第1款 | 核实任职条件、教师职称和医护评审的版本及款次，核对卫生保健人员的引用位置。 | `care_sources` |
