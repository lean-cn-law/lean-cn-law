---

## 职业学校专业课教师与高技能人才参与

依据[职业教育法](https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202204/t20220421_620064.html)第 46、47 条，核对 2022 年 4 月 20 日修订、[5 月 1 日施行](https://www.spp.gov.cn/spp/tt/202204/t20220420_554699.shtml)的文本。

模块和定理前缀为 `CnLaw.Semantics.Administrative.VocationalEducation.ProfessionalCourseTeachers`。

| 条文 | 法律判断 | 定理 |
| --- | --- | --- |
| 第46条第1款 | 国家须建立健全岗位设置和职务（职称）评聘制度，符合职业教育特点和发展要求。 | `systems_required` |
| 第46条第2款 | 相应工作经历或实践经验至少一条路径达标，且技术技能水平达标。一定年限按适用标准核实。 | `preparation_iff` |
| 第46条第2款 | 专业课教师包括实习指导教师。实践经验达标不能弥补技术技能水平不足。 | `teaching_gap_iff`、`practice_instructor` |
| 第46条第3款 | 具备条件的企事业单位经营管理或专业技术人员，以及其他有专业知识或特殊技能的人员，均须核对教育教学能力培训合格情况。 | `trained_candidate_iff` |
| 第46条第3款 | 职业学校专职或兼职专业课任教路径还须结合前款核对经历、经验与技术技能水平。 | `course_route_iff`、`part_time_still_requires_preparation` |
| 第46条第3款 | 本句所指人员取得教师资格，可以根据技术职称聘任为相应教师职务。培训合格不能代替教师资格。 | `title_route_iff`、`distinct_credentials` |
| 第46条第3款 | 认定职业学校专业课教师资格时可以视情况降低学历要求。取得资格仍须另查。 | `discretion_iff`、`no_automatic_qualification` |
| 第47条 | 国家鼓励职业学校聘请高技能人才，须分别核对聘请事项、人才、参与方式和工作内容。 | `encouraged_iff`、`encouragement_excluded` |
| 第47条 | 设立工作室也可传承技能，其他适格方式与工作仍有空间。是否具备任教依据另查。 | `open_examples`、`studio_not_teaching` |
| 第46条、第47条 | 核对制度、一般要求、任教等事项与鼓励参与的条款位置。 | `vocational_sources` |
