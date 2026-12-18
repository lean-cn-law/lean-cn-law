## Procurator assessments, disciplinary objections and safeguards against transfer

Module `CnLaw.Semantics.Constitutional.ProcuratorDiscipline.AssessmentAndReview`, namespace `CnLaw.Semantics.ProcuratorDiscipline.AssessmentAndReview`.

The [Ministry of Justice text of the Procurators Law](https://xzfy.moj.gov.cn/c/2021-01-06/487587.shtml) (`cn_02_027`, revised 2019-04-23, effective 2019-10-01) corresponds to [entry 27 in the NPC list of laws in force](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf#page=5). Quotations match the pinned mirror `lexifina/china-law@8cfb75cf/法律/检察官法`. In Articles 11 and 54 the Ministry uses half-width parentheses for item numbers and the mirror uses full-width ones. Quotations omit these numbers.

Does a rating determine a pay increase? How does a challenge to an assessment differ from an objection to a disciplinary opinion?

| Provision | Facts and limits | Proofs |
| --- | --- | --- |
| 43.1–2, 60.2 | Excellent, competent, basically competent and incompetent ratings all inform rank and pay adjustments, rewards and penalties, removal from office, demotion and dismissal. Only the first two meet the rating condition for a pay step increase. An unknown rating yields no list and leaves eligibility unresolved. | `basis_all`, `step_iff`, `missing_grade` |
| 44 | A procurator who disputes an existing assessment result may request review even if personal written notice is still outstanding. | `review_without_notice` |
| 45 | Significant achievements together with contributions in procuratorial work, or other outstanding deeds alone, trigger a duty to reward. Article 46 is outside this test. | `reward_iff` |
| 49.2 | Twice the procurator representative count must reach the full membership. For 6 seats, 2 fall short, 3 suffice and 4 exceed half. For 7 seats at least 4 are needed. Missing counts, a total of 0 or representatives exceeding the total leave the ratio unresolved. Other legal professionals and representatives of relevant sectors must also be present. | `ratio_unknown`, `ratio_iff`, `half_boundary`, `composition_iff` |
| 49.1 | For matters independently identified as falling under Article 47 items 4 or 5, check professional review, a committee opinion preceding the procuratorate’s decision under applicable rules, and corresponding action. The opinion does not determine the outcome. | `decision_iff` |
| 50 | During deliberation the procurator concerned may request recusal, make a statement, present evidence and offer a defence. | `hearing_iff` |
| 51 | The opinion must be served. Service can be pending while the procurator is entitled to object. Once the objection is filed with the committee, it must examine both the objection and its grounds and decide. | `outstanding_service`, `response_iff` |
| 11.1.2 | Transfer, removal from office, demotion, dismissal and disciplinary sanctions each require both statutory grounds and statutory procedure. | `safeguard_iff` |
| 54.1.1–5 | Required recusal from office, prescribed rotation, organizational or staffing changes necessitating reassignment, misconduct making the post unsuitable, or another statutory ground can each satisfy the exception test. Procedure remains necessary. If the first 4 fail and the last is unknown, the ground remains unresolved. | `transfer_iff`, `exception_without_procedure`, `no_exception`, `unresolved_other` |

Each case concerns one person and one matter. A mismatched subject, inconsistent evidence or unverified scope leaves the case unresolved. Each member counts once by seat. An incomplete roster or uncertain classification leaves composition unresolved. Each transfer ground is assessed as a whole, including causation in items 3 and 4. The model does not decide an actual pay increase, discipline or transfer, or calculate retirement eligibility.

Articles 44 and 51 distinguish entitlement from notice and service. See Article 18 of the [trial disciplinary procedure published by the Supreme People’s Procuratorate](https://www.spp.gov.cn/xwfbh/wsfbt/202203/t20220305_546982.shtml) on written objections within 10 days of receipt. The model does not assess form, timeliness or the validity of an early filing.
