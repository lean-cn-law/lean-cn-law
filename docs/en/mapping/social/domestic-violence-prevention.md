## Who does what in preventing domestic violence?

See Articles 8–12 of the [Anti-Domestic Violence Law](https://www.pwccw.gd.gov.cn/gjzc/content/post_15416.html) and its [promulgation text](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=91377). A gap can be excluded because a duty does not apply or because the work was done. Article 9 concerns scope only. For the external conditions for lawful mediation, see Articles 3 and 17 of the [People’s Mediation Law](https://fgw.sh.gov.cn/cmsres/c3/c3d26c28a1a4456aa630407a399d228f/44f5b53b0e4533eeb4642b834d9c750c.pdf).

Module and theorem prefix `CnLaw.Semantics.Social.DomesticViolence.Prevention`.

| Provision | Legal test | Theorems |
| --- | --- | --- |
| Art. 8 | Check whether a township government or subdistrict office failed to organize prevention work in the area and period under review. | `organizing_gap_iff`, `organizing_gap_excluded` |
| Art. 8 | A residents’ committee, villagers’ committee or social work agency must assist with relevant work. Even after the organizer acts, assistance can be missing or uncertain. | `assistance_gap_iff`, `assistance_gap_excluded`, `organized_but_assistance_open` |
| Art. 8 | Locate both duties in Article 8. | `local_sources` |
| Art. 9 | Both lists are open. A government’s support duty can cover other qualifying social organizations and other qualifying services. Scope alone gives no entitlement to funding. | `support_scope_iff`, `support_scope_excluded`, `both_lists_remain_open` |
| Art. 9 | Check the version and provision for government support. | `service_source` |
| Art. 10 | For a people’s mediation body, an express refusal rules out this failure to mediate. Absence of refusal leaves voluntariness and the other conditions to be checked. | `mediation_gap_iff`, `mediation_gap_excluded`, `refusal_and_missing_consent` |
| Art. 10 | Check the version and provision for lawful mediation. | `mediation_source` |
| Art. 11 | The employer must have discovered domestic violence involving its own personnel. Criticism and education alone cannot rule out a gap in mediation or efforts to resolve the conflict. | `employer_gap_iff`, `employer_gap_excluded`, `criticism_alone_and_discovery` |
| Art. 11 | Check the version and provision for the employer’s response. | `employer_source` |
| Art. 12 | Check each positive duty of a minor’s guardian, covering appropriate methods of family education and lawful discharge of guardianship and educational duties. | `care_gap_iff`, `care_gap_excluded` |
| Art. 12 | Check separately whether the guardian committed domestic violence. An inappropriate educational method alone does not prove a breach of the ban. | `ban_iff`, `ban_excluded`, `care_does_not_decide_violence` |
| Art. 12 | Locate both the guardian’s positive duties and the ban in Article 12. | `guardian_sources` |
