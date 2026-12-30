---

## 教师实践岗位和公办职业学校教职工配备

[职业教育法](https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202204/t20220421_620064.html)第 45、48 条，2022 年 4 月 20 日修订，[2022 年 5 月 1 日施行](https://www.12371.cn/2022/04/20/ARTI1650457211505786.shtml)。见[两处比例的案例](../../topics/administrative/vocational-teacher-practice-staffing.md)。

模块和定理前缀为 `CnLaw.Semantics.Administrative.VocationalEducation.TeacherPracticeAndStaffing`。

| 条文 | 法律判断 | 定理 |
| --- | --- | --- |
| 第45条第1款 | 国家建立健全职业教育教师培养培训体系。已建立仍要核实是否健全。 | `system_gap_iff` |
| 第45条第2款 | 各级政府须加强专业化培养培训，鼓励设立专门的职业教育师范院校，支持高校设相关专业培养教师，鼓励行业组织与企业共同参与。 | `measures_gap_iff`、`measures_gap_excluded` |
| 第45条第2款 | 国家体系健全不能代替政府鼓励共同参与的措施。 | `system_and_measures` |
| 第45条第3款 | 产教融合型企业、规模以上企业均应安排一定比例的岗位，接纳职业学校、职业培训机构教师实践。岗位和接纳要求分别核实。 | `placement_gap_iff`、`places_and_access` |
| 第48条第1款 | 国家制定职业学校教职工配备基本标准。省、自治区、直辖市根据基本标准制定本地区标准。 | `national_gap_iff`、`regional_gap_iff`、`two_levels_of_standards` |
| 第48条第2款 | 县级以上地方政府应根据配备标准、办学规模等确定公办职业学校教职工人员规模。 | `staffing_gap_iff` |
| 第48条第2款 | 其中一定比例可用于支持学校面向社会公开招聘专业技术人员、技能人才担任专职或兼职教师。未使用该途径不当然产生缺口。 | `recruitment_use_iff`、`no_recruitment_required` |
| 第48条第2款 | 招聘用途成立不能补足企业实践岗位。另查是否公开招聘以及所用份额是否符合要求。 | `recruitment_and_placements` |
| 第45条第1款 | 核对培养培训、企业实践、配备标准和人员规模的条款与版本。 | `teacher_staff_sources` |
