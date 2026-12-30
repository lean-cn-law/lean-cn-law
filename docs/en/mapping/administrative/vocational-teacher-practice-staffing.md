---

## Teacher placements and staffing at public vocational schools

Articles 45 and 48 of the [Vocational Education Law](https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202204/t20220421_620064.html) follow the revision of 20 April 2022, [effective on 1 May 2022](https://www.12371.cn/2022/04/20/ARTI1650457211505786.shtml). See the [case on the two shares](../../topics/administrative/vocational-teacher-practice-staffing.md).

Module and theorem prefix `CnLaw.Semantics.Administrative.VocationalEducation.TeacherPracticeAndStaffing`.

| Provision | Legal test | Theorems |
| --- | --- | --- |
| Art. 45(1) | The state must establish and maintain a sound system for preparing and training vocational education teachers. Establishment alone does not prove adequacy. | `system_gap_iff` |
| Art. 45(2) | Governments at all levels must strengthen professional preparation and training, encourage dedicated vocational teacher training institutions, support relevant programs in higher education, and encourage joint participation by industry bodies and enterprises. | `measures_gap_iff`, `measures_gap_excluded` |
| Art. 45(2) | A sound national system cannot substitute for government measures encouraging joint participation. | `system_and_measures` |
| Art. 45(3) | Enterprises integrating industry and education and enterprises above the designated size must each allocate a share of positions and host teachers from vocational schools and vocational training institutions for practical experience. Check allocation and access separately. | `placement_gap_iff`, `places_and_access` |
| Art. 48(1) | The state sets basic staffing standards for vocational schools. Provinces, autonomous regions and municipalities directly under the central government must base their own standards on them. | `national_gap_iff`, `regional_gap_iff`, `two_levels_of_standards` |
| Art. 48(2) | Local governments at or above county level must determine staffing levels for public vocational schools based on staffing standards, school size and other applicable factors. | `staffing_gap_iff` |
| Art. 48(2) | A share of that staffing allocation may support open recruitment of professional and technical personnel or skilled workers as full-time or part-time teachers. Forgoing this option alone creates no staffing gap. | `recruitment_use_iff`, `no_recruitment_required` |
| Art. 48(2) | A qualifying recruitment purpose cannot remedy a shortage of practical placements. Verify public recruitment and the share of the allocation used. | `recruitment_and_placements` |
| Art. 45(1) | Pin the provisions and edition on teacher training, placements, staffing standards and staffing levels. | `teacher_staff_sources` |
