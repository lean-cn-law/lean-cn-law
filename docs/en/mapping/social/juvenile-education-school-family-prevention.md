---

## School crime prevention education and cooperation with families

Articles 17 and 22 of the [Law on the Prevention of Juvenile Delinquency](https://www.hncourt.gov.cn/public/detail.php?id=183544) were revised on 26 December 2020 and [took effect on 1 June 2021](https://www.12371.cn/2020/12/27/ARTI1609033751952263.shtml). See the [attendance sheet case](../../topics/social/juvenile-education-school-family-prevention.md).

Module and theorem prefix `CnLaw.Semantics.Social.JuvenileEducation.SchoolFamilyPrevention`.

| Provision | Legal test | Theorems |
| --- | --- | --- |
| Art. 17 | Education authorities and schools each have duties. Check each actor’s inclusion of crime prevention education in the school teaching plan. | `organizer_scope_iff`, `curriculum_gap_iff` |
| Art. 17 | Staff must also be guided to consider the characteristics of minors and use varied approaches to target crime prevention education to students who are minors. Inclusion in the plan does not replace that guidance. | `advice_gap_iff`, `plan_without_advice` |
| Art. 22(1) | Lectures, discussions and training qualify, as can other appropriate activities. | `forms_iff` |
| Art. 22(1) | Education authorities and schools must use qualifying activities to introduce sound educational methods and guide both staff and the parents or other guardians of minor students in preventing juvenile crime effectively. | `methods_gap_iff`, `methods_gap_excluded` |
| Art. 22(1) | Guiding parents alone leaves a gap if staff guidance is confirmed absent. The audiences need not attend the same event. | `family_session_alone` |
| Art. 22(2) | The school must communicate the plan to the minor student’s parents or other guardians. A notice gap is established if neither the parents nor other guardians were informed and this is confirmed. | `notice_gap_iff` |
| Art. 22(2) | The duty to cooperate concerns parents or other guardians of a minor student. Its performance depends on cooperation with the school in targeted crime prevention education. | `family_scope_iff`, `cooperation_gap_iff` |
| Art. 22(2) | Assess notice and cooperation independently. Notice does not prove cooperation, and lack of notice does not prove refusal. | `separate_directions` |
| Art. 17 | Even with curriculum inclusion and general guidance, notice to the family may be missing. Distinguish the education authority’s planning duty from the school’s duty to notify. | `lecture_not_notice`, `school_specific` |
| Art. 17 | Pin the edition, provision references for planning, guidance, notice and cooperation, and the cross-reference for the common actors. | `prevention_sources` |
