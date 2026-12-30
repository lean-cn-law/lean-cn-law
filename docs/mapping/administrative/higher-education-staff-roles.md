---

## 高校岗位制度、国家保障与教职人员履职

依据[高等教育法](https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202204/t20220421_620257.html)第五章，按[主席令第二十三号](https://www.12371.cn/2018/12/30/ARTI1546152207663339.shtml)核对 2018 年 12 月 29 日第二次修正施行的文本。

模块和定理前缀为 `CnLaw.Semantics.Administrative.HigherEducation.StaffRolesAndProtection`。

| 条文 | 法律判断 | 定理 |
| --- | --- | --- |
| 第49条 | 高校管理人员实行教育职员制度。 | `management_scope` |
| 第49条 | 高校教学辅助人员或其他专业技术人员适用专业技术职务聘任制度。 | `technical_scope` |
| 第49条 | 按各个岗位核实相应制度的适用。兼岗时不能只落实其中一类。 | `placement_iff`、`gaps_excluded`、`dual_roles` |
| 第49条 | 只有教师身份已查明，教学辅助身份待查时，技术岗位制度仍可能待查。 | `unverified_role` |
| 第49条 | 对照两类制度的条文位置，并核对国家保障和人员履职的出处。 | `staff_sources` |
| 第50条 | 高校教师或其他教育工作者属于国家保障对象。 | `beneficiary_scope` |
| 第50条 | 国家应保护合法权益，并采取措施改善工作条件和生活条件。 | `care_gap_iff`、`care_excluded` |
| 第50条 | 一项权益主张未获确认，仍须核实国家采取改善措施的情况。 | `measures_independent` |
| 第52条 | 教师、管理人员、教学辅助人员及其他专业技术人员均有本职工作要求。 | `work_scope` |
| 第52条 | 适用教育职员制度或列明的专业技术职务聘任制度，均足以确认履职主体。仅有教师身份也可确认。 | `either_system_implies_work`、`teacher_only` |
| 第52条 | 以教学和培养人才为中心做好本职工作。保障对象身份尚待核实时，个人履职仍可单独审查。 | `work_gap_iff`、`distinct_scopes` |
