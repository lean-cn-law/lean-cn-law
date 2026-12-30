---

## Candidate measures, disruptive conduct and examination management

[Education Law](https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202107/t20210730_547843.html), Article 81, amended on 29 April 2021 and [effective 30 April 2021](https://www.moe.gov.cn/jyb_xxgk/moe_1777/moe_1778/202104/t20210430_529302.html). The checks reuse Articles 79 and 80. Only Article 81 receives new registrations.

Module and theorem prefix `CnLaw.Semantics.Administrative.Education.ExamManagement`.

| Provision | Legal test | Theorems |
| --- | --- | --- |
| Art. 81 | Check neglect by the education authority or the examination agency for the national education examination. | `lapse_scope` |
| Art. 81 | Check disorder in the room and serious cheating separately, including a causal link from the lapse to each outcome. | `causal_evidence` |
| Art. 81 | Confirm the result condition if both outcomes are attributable. Exclude it if both are ruled out. Leave other combinations open. | `evidence_bounds`, `missing_cause` |
| Art. 81 | A supervisor must be directly in charge. Other persons with direct responsibility also qualify independently. | `accountable_person`, `supervisor_title`, `other_staff` |
| Art. 81 | Discipline requires the exam context, a lapse by a listed body, the attributable outcomes and individual responsibility. | `disciplinary_grounds` |
| Art. 81 | Criminal liability requires an independent finding that the person’s conduct constitutes a crime. | `crime_independent` |
| Arts. 81, 79 and 80 | For one examination compare candidate measures, disruptive conduct and management responsibility. Both records must agree on the type of examination. | `same_examination` |
| Arts. 81, 79 and 80 | Using a substitute and sitting for someone else call for separate evidence. Even both acts together do not establish a management lapse. | `proxy_separation`, `cheating_without_lapse` |
| Arts. 81 and 79 | The severity of candidate misconduct affects the proposed ban. It is distinct from the seriousness of cheating for management responsibility. | `distinct_seriousness` |
| Arts. 81, 79 and 80 | Check the main citation on management responsibility and the two supporting source locations. | `management_sources` |
