---

## Institutional duties and autonomy in admissions and teaching

Articles 31–34 of the [Higher Education Law](https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202204/t20220421_620257.html) follow the second amendment of 29 December 2018, [effective that day](https://www.12371.cn/2018/12/30/ARTI1546152207663339.shtml). See the [university case](../../topics/administrative/higher-education-admissions-and-teaching.md).

Module and theorem prefix `CnLaw.Semantics.Administrative.HigherEducation.AdmissionsAndTeaching`.

| Provision | Legal test | Theorems |
| --- | --- | --- |
| Art. 31 | A higher education institution must focus on developing talent, carry out teaching, research and social service, and meet national standards for educational quality. A confirmed failure on any duty establishes a gap. | `mission_gap_iff`, `mission_gap_excluded` |
| Art. 31 | When compliance with quality standards is unresolved, a proven absence of social service still establishes a gap. | `quality_and_service` |
| Art. 32 | Check whether the same admissions decision rests on social demand, institutional conditions and the scale of operation approved by the state. | `basis_iff` |
| Art. 32 | Check these grounds both for an admissions plan and for adjusting intake shares across departments. Changing the scale of operation alone falls outside these listed decisions. | `admission_decision_iff`, `ratio_is_not_expansion` |
| Art. 33 | Establishing or adjusting a discipline or major falls within this article. Lawful exercise by the institution also requires compliance with applicable substantive and procedural requirements. | `program_subject_iff`, `program_decision_iff` |
| Art. 33 | An admissions plan meeting the statutory admissions criteria cannot cure a missing procedure for a new major. Check the substantive conditions for adjusting a discipline separately. | `admission_not_authorization`, `adjusted_discipline` |
| Art. 34 | An institution may draw up teaching plans, select or compile textbooks, or organize and conduct instruction based on teaching needs. Check both institutional status and teaching needs for textbooks. | `teaching_decision_iff`, `material_selection` |
| Art. 34 | Even if teaching needs support the teaching plan, the institutional basis for admissions may be unresolved and educational quality may fall short. | `teaching_needs_not_admission` |
| Art. 31 | Pin the edition and paragraphs for institutional duties, admissions, disciplines and majors, and teaching. | `decisions_sources` |
