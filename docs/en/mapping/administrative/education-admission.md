---

## When can an organizer of admission impersonation face an exam ban?

The [Education Law](https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202107/t20210730_547843.html) (`cn_04_024`) incorporates the [amendment effective 30 April 2021](https://www.moe.gov.cn/jyb_xxgk/moe_1777/moe_1778/202104/t20210430_529302.html). The [model](../../../../CnLaw/Semantics/Administrative/Education/Admission.lean) evaluates one person's conduct on separate grounds. Facts may be established, negated or undetermined. Grounds may overlap.

| Provision | Evidence and consequences | Public proofs |
|---|---|---|
| Art. 77(2) | The person misused another's identity and took their admission place. The authority orders revocation of eligibility and a two-to-five-year ban on the relevant national education exams. | `direct_iff`, `direct_duration` |
| Art. 77(3) | The person colluded, permitted impersonation and had their admission place taken. The ban runs from one to three years. Unresolved proceeds affect confiscation independently. | `lender_iff`, `lender_duration` |
| Art. 77(4) | Organizing or directing this substitution triggers confiscation if there are unlawful proceeds and discipline for public officials. This paragraph lists no exam ban. | `organizer_iff`, `organizer_witness` |
| Art. 79(iv) | A candidate had someone else sit a national education exam for them. The examination body may cancel eligibility or results. Serious circumstances require the education authority to impose a one-to-three-year ban. | `exam_iff`, `exam_duration`, `independent_exam_ground` |

**Comparison.** A candidate organizes substitution for profit without taking or lending a place or using a proxy in an exam. Confiscation applies under paragraph 4 and none of the three tested ban grounds applies. Now suppose the same person used a proxy. An established, unresolved or disproved finding of seriousness yields the corresponding result for a one-year proposal under Article 79. Personal impersonation can independently trigger paragraph 2, whose lower bound is two years. Durations are ratios in years. A zero denominator leaves all duration checks open. These comparisons settle neither the permissible granularity nor the calendar dates.

**Limits.** The [earlier proof](../../../../CnLaw/Findings/NationalAudit/Administrative.lean#L99) for [administrative lead 18](../../../../reports/national_300_semantic_audit/04_administrative.md#L246) (`61ef340a68b7`) uses zero for the absence of an express ban under the organizer's single role. Separate grounds can still apply. This comparison establishes neither immunity nor an overall ranking of sanctions. The [amendment to Article 9 by Ministry of Education Order No. 33](https://www.moe.gov.cn/jyb_xxgk/xxgk/zhengce/guizhang/202112/P020211208548860589882.pdf) separately allows discretionary suspension for organizing group cheating. That requires independent exam facts. The interaction of these rules awaits legal review. Other Article 77 consequences, criminal liability, other forms of cheating in Article 79 and implementation procedures remain outside scope.
