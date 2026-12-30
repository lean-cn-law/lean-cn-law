---

## Teaching qualifications, training and staff safeguards at private schools

Articles 29–31 of the [Private Education Promotion Law](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_7d481035209f42e39f2b0c0557f8b9b5.html) follow the [third amendment in force on 29 December 2018](https://www.12371.cn/2018/12/30/ARTI1546152267123348.shtml). See the [case study](../../topics/administrative/private-school-staff-safeguards.md).

Module and theorem prefix `CnLaw.Semantics.Administrative.PrivateEducation.TeacherAndStaffSafeguards`.

| Provision | Legal test | Theorems |
| --- | --- | --- |
| Art. 29 | Teachers appointed by a private school must hold the teaching qualification prescribed by the state. Missing evidence of appointment or qualification alone does not establish a gap. | `qualification_gap_iff`, `appointment_pending` |
| Art. 30 | The school must provide teachers with moral education and professional training. A confirmed omission of either suffices for a gap even if the teacher is qualified. | `training_gap_iff`, `independent_training` |
| Art. 31(1) | Coverage extends to both teachers and other staff of the private school. | `staff_scope_iff` |
| Art. 31(1) | Failure to secure wages or benefits as required by law, or failure to protect another lawful interest under examination, gives rise to a gap. Its legal status and actual protection are separate facts. | `treatment_gap_iff`, `treatment_gap_excluded` |
| Art. 31(1) | Non-teaching staff are protected too. If the status of another interest is unresolved, a failure to secure it alone does not prove a gap. | `nonteaching_staff` |
| Art. 31(1) | The premium gap requires a statutory social insurance contribution that is due and unpaid as required. Uncertainty about the due date or payment can leave the result unresolved. | `premium_gap_iff`, `premium_evidence` |
| Art. 31(2) | The state encourages supplementary pension insurance arranged by the school for its staff in line with national rules. It cannot offset mandatory contributions, and its absence alone does not establish arrears. | `encouraged_pension_iff`, `no_offset` |
| Art. 29 | Pin the edition and provisions on qualification, training and the two staff safeguards, including the reference for the shared class of staff. | `staff_sources` |
