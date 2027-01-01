---

## 教师培养培训、专业奖学金和社会实践协助

[教师法](https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/tnull_1314.html)第 18、20 条，按[2009 年 8 月 27 日修正并施行](https://jjjcz.mee.gov.cn/djfg/gjflfg/fl/200908/t20090801_444401.html)的文本核对。见[企业调查案例](../../topics/administrative/teachers-preparation-practice-support.md)。

模块和定理前缀为 `CnLaw.Semantics.Administrative.Teachers.TeacherPreparationAndPractice`。

| 条文 | 法律判断 | 定理 |
| --- | --- | --- |
| 第18条第1款 | 各级政府和有关部门须办好师范教育，采取措施鼓励优秀青年进入各级师范学校学习。已有措施，仍须查其指向。 | `public_gap_iff`、`encouragement_target` |
| 第18条第1款 | 各级教师进修学校承担培训中小学教师的任务。 | `further_gap_iff` |
| 第18条第2款 | 非师范学校承担中小学教师的培养和培训任务。只承担培训仍缺培养，培养情况不明则待核。 | `general_gap_iff`、`training_without_preparation` |
| 第18条第3款 | 各级师范学校学生享受专业奖学金。核实学生与该校的对应关系。 | `scholarship_right_iff`、`same_school` |
| 第20条 | 国家机关、企业、事业单位和其他社会组织分别属于本条协助主体。 | `host_scope_iff` |
| 第20条 | 教师开展社会调查或社会实践，所查主体既须提供方便，也须给予协助。 | `practice_gap_iff`、`practice_gap_excluded` |
| 第20条 | 企业已为社会调查提供方便，协助情况仍可能待核。社会组织对教师的社会实践也要提供方便。 | `survey_at_enterprise`、`social_practice_boundaries` |
| 第18条第1至3款、第20条第1款 | 核准师资培养、培训、专业奖学金和实践协助的条款及版本。 | `preparation_practice_sources` |
