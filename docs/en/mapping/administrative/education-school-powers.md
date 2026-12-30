---

## Powers of schools and other educational institutions

[Article 29 of the Education Law](https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202107/t20210730_547843.html) as amended on 29 April 2021, [effective 30 April 2021](https://www.moe.gov.cn/jyb_xxgk/moe_1777/moe_1778/202104/t20210430_529302.html).

Module and theorem prefix `CnLaw.Semantics.Administrative.Education.SchoolPowers`.

| Provision | Legal test | Theorems |
| --- | --- | --- |
| Art. 29(1)(1) | Check that the act of self-management follows the applicable charter. | `charter_scope` |
| Art. 29(1)(2) | Check that the institution organizes and conducts educational activities. | `teaching_scope` |
| Art. 29(1)(3) | Admissions include students and other learners. Applicants need no existing enrollment record. | `admission_scope` |
| Art. 29(1)(4) | Check the learner relationship for enrollment administration, rewards or discipline. | `learner_scope` |
| Art. 29(1)(5) | The academic certificate must correspond to the learner’s studies. | `certificate_scope` |
| Art. 29(1)(6) | For appointments check the intended position. For rewards or discipline check whether the person is a teacher or other staff member. | `staff_scope`, `initial_appointment` |
| Art. 29(1)(4) and (6) | Check learner and staff roles separately for the same person facing discipline. | `discipline_roles` |
| Art. 29(1)(7) | Both management and use concern the institution’s own facilities or funds. | `resource_scope` |
| Art. 29(1)(8) | Refusal under this item requires unlawful interference with educational activities by an organization or individual. | `refusal_scope`, `interference_actor` |
| Art. 29(1)(9) | Other rights require a basis in a law or regulation. | `other_right_scope` |
| Art. 29(2) | State protection extends to lawful rights and interests. A legitimate interest need not qualify as a residual right. | `protection_scope`, `interest_without_residual` |
| Art. 29 | Check the source positions of the opening clause, nine items and state protection. | `school_power_sources` |
