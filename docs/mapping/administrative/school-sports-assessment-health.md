---

## 体育考核与学生体质健康

按[体育法](https://www.sport.gov.cn/n10503/c24405484/content.html)第 29、30 条及[修订施行依据](https://www.12371.cn/2022/06/24/ARTI1656076255262887.shtml)核对。每个缺口限于对应的主体与事项。

模块和定理前缀为 `CnLaw.Semantics.Administrative.Sports.StudentAssessmentAndHealth`。

| 条文 | 法律判断 | 定理 |
| --- | --- | --- |
| 第29条第1款 | 国家将体育科目纳入初中、高中学业水平考试范围，并建立符合学科特点的考核机制。 | `exam_gap_iff`、`exam_gap_excluded`、`both_stages_and_mechanism` |
| 第29条第2款 | 对病残等特殊体质学生的体育科目考核，应当充分考虑其身体状况。病残以外的情形仍可纳入。 | `consideration_gap_iff`、`consideration_gap_excluded`、`other_conditions_and_unknowns` |
| 第29条第1、2款 | 一般考核机制符合要求，个别考核仍可能未充分考虑学生身体状况。 | `general_plan_does_not_settle_individual_assessment` |
| 第30条 | 学校应当建立学生体质健康检查制度。 | `checkup_gap_iff`、`checkup_gap_excluded` |
| 第30条 | 教育、体育和卫生健康行政部门应当加强对学生体质的监测和评估。按各自职责核查。 | `oversight_gap_iff`、`oversight_gap_excluded`、`monitoring_and_evaluation_differ` |
| 第30条 | 学校制度与部门工作可以分别出现缺口。 | `school_and_department_can_diverge` |
| 第29、30条 | 四处引文的版别、条号与款次。 | `assessment_sources` |
