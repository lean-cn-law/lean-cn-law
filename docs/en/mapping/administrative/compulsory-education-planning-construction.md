---

## School planning, construction and access to boarding schools

Articles 15–17 of the [Compulsory Education Law](https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202110/t20211029_575949.html) follow the second amendment of 29 December 2018, [effective that day](https://www.12371.cn/2018/12/30/ARTI1546152150414330.shtml). See the [residential development case](../../topics/administrative/compulsory-education-planning-construction.md).

Module and theorem prefix `CnLaw.Semantics.Administrative.CompulsoryEducation.PlanningAndConstruction`.

| Provision | Legal test | Theorems |
| --- | --- | --- |
| Art. 15 | A local government at or above county level must consider the number and distribution of school-age children and adolescents living in its area, among other factors, and comply with national rules when making or revising school plans. | `planning_gap_iff`, `planning_gap_excluded` |
| Art. 15 | With headcounts alone, consideration of distribution remains unresolved. An earlier plan cannot establish that a required revision was made. | `plan_file_boundaries` |
| Art. 15 | When a new residential development needs a school, check whether the responsible party provided for it in step with construction of the development. A compliant plan can coexist with a failure to build in step. | `concurrent_gap_iff`, `plan_does_not_prove_concurrency` |
| Art. 16 | School construction must meet national standards for operating schools, siting and construction, suit educational and teaching needs, and ensure the safety of students and staff. | `construction_gap_iff`, `construction_gap_excluded` |
| Art. 16 | Even when students are safe, check staff safety and siting. Building in step cannot cure a failure to meet educational and teaching needs. | `safety_and_location`, `in_step_but_unsuitable` |
| Art. 17 | The county government must provide boarding schools as needed. The need for a school in a development does not by itself establish a need for a boarding school in the county. | `boarding_gap_iff`, `distinct_needs` |
| Art. 17 | Check whether access to compulsory education is secured for school-age children and adolescents in dispersed settlements. A boarding school can be in place while an access gap remains. | `access_gap_iff`, `boarding_not_access` |
| Art. 15 | Pin the provisions and edition for planning, concurrent construction, school building and boarding arrangements. | `school_works_sources` |
