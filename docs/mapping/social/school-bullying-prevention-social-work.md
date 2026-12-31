---

## 学生欺凌防控与驻校社会工作的判断依据

[预防未成年人犯罪法](https://www.hncourt.gov.cn/public/detail.php?id=183544)第 20、21 条，2020 年 12 月 26 日修订，[2021 年 6 月 1 日施行](https://www.12371.cn/2020/12/27/ARTI1609033751952263.shtml)。同时涉及两条的定理以表中首列所列首条登记，另注明对照条文。

模块和定理前缀为 `CnLaw.Semantics.Social.JuvenileEducation.BullyingPreventionAndSocialWork`。

| 条文 | 法律判断 | 定理 |
| --- | --- | --- |
| 第20条 | 教育行政部门应会同有关部门建立学生欺凌防控制度。单方制定或仅有会商均有缺口。 | `system_gap_iff`、`joint_action_matters` |
| 第20条 | 学校应加强日常安全管理，完善学生欺凌发现与处置流程，严格排查各种相关隐患。 | `prevention_gap_iff`、`prevention_gap_excluded` |
| 第20条 | 对可能导致学生欺凌的隐患，学校应及时消除。应消除而未消除或消除迟延均有缺口。 | `elimination_gap_iff`、`elimination_gap_excluded` |
| 第20条 | 部门已会同建制或未发现隐患，均不能代替学校排查。隐患不存在与是否存在尚待核实有别。 | `screening_without_known_hazard` |
| 第20条 | 严格排查后仍要核对及时消除，消除时间待核时不能径认迟延。 | `screening_without_timely_removal` |
| 第21条 | 学校聘请社会工作者长期或者定期进驻均在列，单次活动本身不足以证明属于驻校安排。 | `placement_scope_iff`、`regular_visits` |
| 第21条 | 核对安排是否包括协助道德、法治、生命和心理健康教育，以及参与预防和处理学生欺凌等行为。 | `named_tasks_iff`、`named_tasks_excluded` |
| 第21条 | 核查教育行政部门对上述安排的鼓励与支持，仅凭学校实际聘用不足以证实两项措施。 | `support_iff`、`support_excluded` |
| 第21条及第20条 | 鼓励支持措施及明列任务齐备，学校仍可能漏做严格排查。 | `support_and_screening` |
| 第20条及第21条 | 核对三处引文的版本和条款位置。 | `bullying_prevention_sources` |
