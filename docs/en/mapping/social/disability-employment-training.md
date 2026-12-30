## Disability employment services and job-specific technical training

See the [Law on the Protection of Persons with Disabilities](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_e9c44b3164b84489b5c315e27753dc24.html), [Presidential Order No. 16](https://www.12371.cn/2018/10/26/ARTI1540564763120540.shtml) and Articles 14 and 22 of the [employment regulations](https://mzj.gz.gov.cn/gk/mzXingZhengFaGuiKu/content/post_10818850.html). A federation agency below means an employment service agency for persons with disabilities run by a disabled persons’ federation.

Module and theorem prefix `CnLaw.Semantics.Social.DisabilityRehabSecurity.ServicesAndTraining`.

| Provision | Legal test | Theorems |
| --- | --- | --- |
| Art. 37(1) | A public employment service agency set up by a relevant government department falls short if it omits a covered employment service for a person with a disability or charges for it. | `public_gap_iff`, `public_gap_excluded` |
| Art. 37(1) | An unknown fee differs from a confirmed charge. A promise of free service cannot substitute for provision. | `public_fee_and_missing_service` |
| Art. 37(2) | A federation agency must organize free career guidance, job placement and vocational training. Check each activity separately. | `program_gap_iff`, `program_gap_excluded` |
| Art. 37(2) | Services and assistance must address both employment for persons with disabilities and recruitment of such workers by employers. | `support_gap_iff`, `support_gap_excluded` |
| Art. 37(2) | Even with all three activities free, check assistance to recruiting employers. Unknown fee status for placement cannot establish a charge. | `recruitment_support_checked_separately` |
| Art. 39 | The employer of a worker with a disability must provide job-specific technical training to that worker. Check provision separately. | `workplace_gap_iff`, `workplace_gap_excluded` |
| Art. 39 | Check whether the training targets improvement in both work skills and technical proficiency. | `training_aims_iff`, `training_aims_excluded` |
| Art. 39 | First check whether the person is a worker with a disability employed by the entity. A training record leaves both aims to be checked. | `training_scope_and_aims` |
| Art. 39 | Even when all three free activities under Article 37(2) are in place, the job-specific training in Article 39 may be missing, uncertain or provided. | `free_training_does_not_settle_workplace_duty` |
| Art. 37(1) | Check the law, edition, article and paragraph for both paragraphs of Article 37 and the provision in Article 39. | `training_sources` |
