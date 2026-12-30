---

## Vocational subject teachers and highly skilled participants

See Articles 46 and 47 of the [Vocational Education Law](https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202204/t20220421_620064.html), revised on 20 April 2022 and [effective from 1 May 2022](https://www.spp.gov.cn/spp/tt/202204/t20220420_554699.shtml).

Module and theorem prefix `CnLaw.Semantics.Administrative.VocationalEducation.ProfessionalCourseTeachers`.

| Provision | Legal test | Theorems |
| --- | --- | --- |
| Art. 46(1) | The state must establish and improve systems for posts and for assessment and appointment to positions or titles, suited to vocational education and its development. | `systems_required` |
| Art. 46(2) | Qualifying work or practical experience must be combined with the required technical skill level. Check the duration under the applicable standards. | `preparation_iff` |
| Art. 46(2) | The requirement covers vocational subject teachers including internship instructors. Practical experience cannot offset insufficient technical skill. | `teaching_gap_iff`, `practice_instructor` |
| Art. 46(3) | For eligible enterprise or public institution managers and technical professionals, and others with expertise or special skills, check successful completion of training in teaching competence. | `trained_candidate_iff` |
| Art. 46(3) | For full-time or part-time teaching of a vocational subject, also check the preceding paragraph’s experience and technical skill requirements. | `course_route_iff`, `part_time_still_requires_preparation` |
| Art. 46(3) | Those covered by this clause who hold a teaching qualification may be appointed to a corresponding teaching post based on their technical title. Training cannot replace the qualification. | `title_route_iff`, `distinct_credentials` |
| Art. 46(3) | Educational attainment requirements for vocational subject teacher qualifications may be lowered where circumstances warrant. Check acquisition of the qualification separately. | `discretion_iff`, `no_automatic_qualification` |
| Art. 47 | The state encourages vocational schools to engage highly skilled people. Check the engagement, the person’s status, the form of participation and the work involved. | `encouraged_iff`, `encouragement_excluded` |
| Art. 47 | A studio can support the transfer of skills. Other qualifying forms and kinds of work remain possible. Check the basis for teaching separately. | `open_examples`, `studio_not_teaching` |
| Arts. 46, 47 | Verify the provisions on institutional arrangements, general requirements, teaching routes and encouragement to participate. | `vocational_sources` |
