---

## Public interest employment services and placement activities

Read the [Employment Promotion Law](https://www.gjxfj.gov.cn/2015-04/24/c_139960051.htm) and its [amendment](https://www.samr.gov.cn/djzcj/zcfg/fl/art/2023/art_b1691ebb86de439abaaeae675d4947d7.html) with the [interim regulations on the human resources market](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_d0f9fd2e7dcb4286a55c87b188f38bbc.html) for context. The first two tests identify a subsidy duty and encouraged support. The others check prohibitions and omissions.

Module and theorem prefix `CnLaw.Semantics.Social.EmploymentPromotion.AgencyServices`.

| Provision | Legal test | Theorems |
| --- | --- | --- |
| Art. 36(1) | Local governments at or above county level grant subsidies under applicable rules for public interest employment services provided by placement agencies. | `subsidy_duty_iff`, `subsidy_duty_excluded` |
| Art. 36(2) | The state encourages donations or financial support for public interest employment services. The recipient need not be a placement agency. | `encouraged_support_iff`, `encouraged_support_excluded`, `aid_without_agency` |
| Art. 37(1) | Local governments at all levels and relevant departments must not run a commercial placement agency, alone or jointly with others. | `founding_breach_iff`, `founding_breach_excluded` |
| Art. 37(1) | A subsidy for public interest services creates no exception to the ban on jointly running a commercial placement agency. | `subsidy_no_exception_for_joint_founder` |
| Art. 37(2) | Job fairs held by local governments at any level, relevant departments or public employment service institutions must not charge workers. | `fair_fee_breach_iff`, `fair_fee_breach_excluded` |
| Art. 37(2) | A public employment service institution falls within the fair fee ban. Paragraph one separately tests government or department status. | `different_organizers` |
| Art. 38 | Governments at or above county level and relevant departments must strengthen supervision, encourage better service and put agencies’ employment promotion role to use. | `oversight_gap_iff`, `oversight_gap_excluded` |
| Art. 38 | Management duties have a county threshold. A local government below county level remains subject to the ban on running a commercial agency. | `below_county_still_bound_by_ban` |
| Art. 39(1) | Placement activities must comply with legality, good faith, fairness and openness. | `principle_gap_iff`, `principle_gap_excluded` |
| Art. 39(2) | An employer recruiting through an agency must give the agency truthful information about job requirements. | `vacancy_gap_iff`, `vacancy_gap_excluded` |
| Art. 39(3) | No organization or individual may use placement activities to infringe workers’ lawful rights and interests. | `rights_breach_iff`, `rights_breach_excluded` |
| Art. 39(2) | Failure to supply job requirements and infringement through placement activities call for separate findings. | `disclosure_and_harm_differ` |
| Art. 36 | Check the statute, edition, articles and paragraphs for all eight excerpts from Articles 36 to 39. | `agency_service_sources` |
