## Military insurance inspections, reports and complaints

Articles 42 and 44 of the [Military Insurance Law](https://www.nhsa.gov.cn/art/2012/4/27/art_104_6421.html), adopted on 27 April 2012 and [effective from 1 July 2012](https://jjjcz.mee.gov.cn/djfg/gjflfg/fl/201204/t20120401_444444.html). Assess the inspector, the inspected party, the person or organization raising a concern, the recipient and the competent body separately.

Module and theorem prefix `CnLaw.Semantics.Social.MilitaryInsurance.InspectionAndComplaints`.

| Provision | Legal test | Theorems |
| --- | --- | --- |
| Art. 42(1) | Military logistics authorities and local social insurance administrative departments must each check compliance by organizations and individuals within their remit. | `supervision_gap_iff`, `supervision_gap_excluded` |
| Art. 42(2) | Inspected organizations and individuals must supply truthful, relevant information. Even when no materials are due, they may not refuse inspection, misrepresent facts or conceal them. | `cooperation_gap_iff`, `cooperation_gap_excluded`, `no_material_does_not_excuse_refusal` |
| Art. 42 | The inspection duty is in the first paragraph. Truthful disclosure and the ban on obstruction are in the second. | `inspection_sources` |
| Art. 44(1) | Any organization or individual may report a breach of this Law or file a complaint without showing personal injury or loss. | `reporting_right_iff`, `reporting_right_excluded` |
| Art. 44(2) | The recipient must handle matters within its remit lawfully. Outside its remit, it must give written notice and refer the matter to a competent body. If both routes fail, the gap is clear even when the remit is uncertain. | `routing_gap_iff`, `routing_gap_excluded`, `outside_needs_both_steps`, `uncertain_remit` |
| Art. 44(2) | A competent body must act promptly and may not shirk responsibility. Referral alone cannot show that the competent body has complied. | `handling_gap_iff`, `handling_gap_excluded`, `transfer_does_not_settle_handling` |
| Art. 44 | The first paragraph grants the right to report or complain. The second covers routing and the duties of the competent body. | `complaint_sources` |
