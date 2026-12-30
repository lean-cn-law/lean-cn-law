## 矿山安全生产责任、矿长报告与职工监督权

依[矿山安全法](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_a0a7d16765044801bd54f837b5303aa5.html)第20至22条及[修改部分法律的决定](https://www.lanshan.gov.cn/lanshan/yjgl/200910/090128f415884cd2be447c3df83b4e83.shtml)。报告内容与职工权利另参[矿山安全法实施条例](https://www.chinamine-safety.gov.cn/zfxxgk/fdzdgknr/zcfg/xzfg/200410/t20041028_352526.shtml)第31至33条。每项结论限同一企业和所查事项。

模块和定理前缀为 `CnLaw.Semantics.Social.MineSafety.ManagerReportsAndWorkerRights`。

| 条文 | 法律判断 | 定理 |
| --- | --- | --- |
| 第20条第1款 | 矿山企业的安全生产责任制未建立或不健全，任一项已证实均构成制度缺口。 | `system_gap_iff`、`system_gap_excluded` |
| 第20条第2款 | 矿长负责本企业的安全生产工作。确定负责范围不能证明失职。 | `manager_responsible_iff`、`manager_responsible_excluded` |
| 第20条 | 企业制度健全仍有矿长责任。区分他企业事项，核对两款的法源。 | `system_and_scope`、`responsibility_sources` |
| 第21条 | 报告已到期时，核对矿长向职工代表大会或职工大会所作报告的对象、内容与周期。任一会议均可。 | `report_gap_iff`、`report_gap_excluded`、`either_assembly` |
| 第21条 | 另查报告和同一事项上职工代表大会发挥监督作用的证据。企业制度不能代替矿长报告。 | `oversight_shown_iff`、`oversight_shown_excluded`、`system_cannot_replace_report` |
| 第21条 | 核对定期报告的法律版本和条款。 | `reporting_source` |
| 第22条第1款 | 按适用的矿山安全法律、法规和企业规章制度分别核对职工的遵守情况。 | `compliance_gap_iff`、`compliance_gap_excluded` |
| 第22条第2款 | 核查职工拟对危害安全的行为提出批评、检举或控告的权利范围。 | `protected_response_iff`、`protected_response_excluded` |
| 第22条第2款 | 其余事实固定，改变职工个人守规记录不改变本款权利范围。违反企业规章仍可批评危害安全的行为。 | `right_independent_of_compliance`、`criticism_despite_rule_breach` |
| 第22条 | 分别定位守规义务和职工监督权。 | `worker_sources` |
