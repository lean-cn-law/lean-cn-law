---

## Kindergarten teaching and principal qualifications

Based on [Articles 37 and 38 of the Preschool Education Law](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_f87d2d6e02044a51a8298ef377cbe81b.html), adopted on 8 November 2024 and [effective 1 June 2025](https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202411/t20241108_1161363.html).

Module and theorem prefix `CnLaw.Semantics.Administrative.Preschool.TeachingAndPrincipalQualifications`.

| Provision | Legal test | Theorems |
| --- | --- | --- |
| Art. 37 | Check the organizing authority, level, subject and successful completion of the same preschool education course. | `course_requirements` |
| Art. 37 | Another teaching qualification requires a course meeting all conditions. Evidence from different courses cannot be combined. | `training_tests`, `no_splicing` |
| Art. 37 | A kindergarten teaching qualification and the alternative route of another teaching qualification plus successful training provide separate grounds to teach. | `teaching_alternatives` |
| Art. 37 with Art. 38 | Meeting the conditions for principals in Article 38(2) implies a basis to teach under Article 37. | `principal_implies_teaching` |
| Art. 38(1) | Check lawful appointment or engagement by the sponsor or decision-making body separately from filing with the county government’s education authority. | `appointment_test`, `filing_separate` |
| Art. 38(2) | Five completed years of kindergarten teaching or management meet the minimum. Less than five falls short. Missing duration leaves the time test open. | `five_years`, `service_boundaries` |
| Art. 38(2) | One qualifying record suffices. Exclusion requires a complete inquiry and rejection of every record. | `experience_witness`, `experience_excluded` |
| Art. 38(2) | Test the cross-referenced teaching qualification, education at junior college level or above and experience together. | `principal_test` |
| Art. 38(2) | Whether the alternative route satisfies the cross-reference is a separate question. A basis to teach alone does not establish the principal’s qualifications. | `reference_boundary` |
| Art. 38(3) | The state promotes a rank system for principals. Check separately whether the principal attended job training organized by the designated authority. | `post_course`, `post_training` |
| Art. 38 with Art. 37 | Check the edition, paragraph references and the two teaching provisions linked to the principal’s qualifications. | `staff_sources` |
