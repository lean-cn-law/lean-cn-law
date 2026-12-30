---

## 学校预防犯罪教育与家校配合

[预防未成年人犯罪法](https://www.hncourt.gov.cn/public/detail.php?id=183544)第 17、22 条采用 2020 年 12 月 26 日修订、[2021 年 6 月 1 日施行](https://www.12371.cn/2020/12/27/ARTI1609033751952263.shtml)的文本。见[讲座签到表案例](../../topics/social/juvenile-education-school-family-prevention.md)。

模块和定理前缀为 `CnLaw.Semantics.Social.JuvenileEducation.SchoolFamilyPrevention`。

| 条文 | 法律判断 | 定理 |
| --- | --- | --- |
| 第17条 | 教育行政部门、学校均负有义务。分别检查各主体是否将预防犯罪教育纳入学校教学计划。 | `organizer_scope_iff`、`curriculum_gap_iff` |
| 第17条 | 还要指导教职员工结合未成年人的特点，采用多种方式对未成年学生开展针对性预防犯罪教育。纳入教学计划不能替代指导。 | `advice_gap_iff`、`plan_without_advice` |
| 第22条第1款 | 讲座、座谈、培训均属活动形式，其他适格活动也可计入。 | `forms_iff` |
| 第22条第1款 | 教育行政部门、学校须通过适格活动介绍科学合理的教育方法，指导教职员工以及未成年学生的父母或其他监护人有效预防未成年人犯罪。 | `methods_gap_iff`、`methods_gap_excluded` |
| 第22条第1款 | 仅向家长作了指导，确认未指导教职员工，仍有缺口。不要求同场完成。 | `family_session_alone` |
| 第22条第2款 | 学校应告知未成年学生的父母或者其他监护人具体计划。确认未告知父母且未告知其他监护人时，告知缺口成立。 | `notice_gap_iff` |
| 第22条第2款 | 配合义务取决于未成年学生身份和父母或其他监护人身份，履行情况看是否配合学校开展针对性预防犯罪教育。 | `family_scope_iff`、`cooperation_gap_iff` |
| 第22条第2款 | 告知和配合分别核定。学校已经告知不等于监护人已经配合，告知缺失也不证明拒绝配合。 | `separate_directions` |
| 第17条 | 教学计划已经纳入、一般指导已经落实，仍可能没有告知家庭。教育行政部门承担的教学计划义务不能与学校的告知义务混同。 | `lecture_not_notice`、`school_specific` |
| 第17条 | 核对教学计划、指导活动、告知与配合的条款位置和版本，并锁定共同主体的参照出处。 | `prevention_sources` |
