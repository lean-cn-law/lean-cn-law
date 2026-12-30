## Mine safety responsibilities, regular reports and workers’ rights

See Articles 20–22 of the [Mine Safety Law](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_a0a7d16765044801bd54f837b5303aa5.html) and the [amending decision](https://www.lanshan.gov.cn/lanshan/yjgl/200910/090128f415884cd2be447c3df83b4e83.shtml). For reporting and worker participation see Articles 31–33 of the [implementing regulations](https://www.chinamine-safety.gov.cn/zfxxgk/fdzdgknr/zcfg/xzfg/200410/t20041028_352526.shtml). Each finding concerns the enterprise and matter under review.

Module and theorem prefix `CnLaw.Semantics.Social.MineSafety.ManagerReportsAndWorkerRights`.

| Provision | Legal test | Theorems |
| --- | --- | --- |
| Art. 20(1) | A mining enterprise has a gap if it has no system of responsibility for work safety or the system is deficient. | `system_gap_iff`, `system_gap_excluded` |
| Art. 20(2) | The mine manager is responsible for work safety at that enterprise. Scope alone does not prove a breach. | `manager_responsible_iff`, `manager_responsible_excluded` |
| Art. 20 | A sound system leaves the manager’s responsibility intact. Distinguish matters at another enterprise and check both paragraphs. | `system_and_scope`, `responsibility_sources` |
| Art. 21 | For a report due from the manager, check the audience, safety content and timing. Either the workers’ congress or a general meeting of employees can receive it. | `report_gap_iff`, `report_gap_excluded`, `either_assembly` |
| Art. 21 | Check separately for evidence of the report and oversight by the workers’ congress on the same matter. An enterprise system cannot replace the manager’s report. | `oversight_shown_iff`, `oversight_shown_excluded`, `system_cannot_replace_report` |
| Art. 21 | Check the edition and provision for regular reporting. | `reporting_source` |
| Art. 22(1) | Check employee compliance separately for applicable mine safety laws, regulations and enterprise rules. | `compliance_gap_iff`, `compliance_gap_excluded` |
| Art. 22(2) | Check whether a proposed criticism, report or accusation by an employee concerns conduct endangering safety and falls within the listed rights. | `protected_response_iff`, `protected_response_excluded` |
| Art. 22(2) | Other facts fixed, the worker’s own compliance record does not change this right. A worker in breach of enterprise rules can still criticize unsafe conduct. | `right_independent_of_compliance`, `criticism_despite_rule_breach` |
| Art. 22 | Check the paragraph references for compliance and the worker’s right. | `worker_sources` |
