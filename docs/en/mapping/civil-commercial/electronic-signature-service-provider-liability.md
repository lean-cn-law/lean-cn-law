## Electronic Signature Law Art. 31: Correction Order, License Revocation, Ten-Year Ban and Announcement for Provider Violations

[Electronic Signature Law of the PRC, Article 31](https://www.miit.gov.cn/jgsj/zfs/fl/art/2022/art_e3f623f70c23497e88a941170093446a.html) (`cn_03_019`, amended 2019-04-23).

Module `CnLaw.Semantics.CivilCommercial.ElectronicSignature.ServiceProviderLiability` · namespace `CnLaw.Semantics.CivilCommercial.ElectronicSignature.ServiceProviderLiability`

| Provision | Rule and limits | Proofs |
| --- | --- | --- |
| Violation | At least one of the three statutory alternatives. | `art31_violation_iff`, `art31_violation_negated_iff`, `art31_violation_edges` |
| Corrective order | A violation calls for a time-limited order from the competent State Council department. | `art31_corrective_order_iff`, `art31_corrective_order_negated_iff`, `art31_corrective_order_edges` |
| Revocation | Failure to correct on time calls for license revocation. | `art31_license_revocation_iff`, `art31_license_revocation_negated_iff`, `art31_license_revocation_edges` |
| Duration | Given revocation under this article, exactly ten years matches. Shorter and longer periods both fail. | `art31_ten_year_ban_iff`, `art31_ten_year_ban_negated_iff`, `art31_ten_year_ban_exact`, `art31_ten_year_ban_edges` |
| Announcement and notice | Revocation requires announcement and notification to the industry and commerce authority. | `art31_announcement_iff`, `art31_announcement_negated_iff`, `art31_announcement_edges` |

First check the three alternatives of failing to follow certification rules, failing to preserve certification information properly or committing another unlawful act. Separate conditional checks cover a corrective order, revocation following failure to correct on time, the statutory ban period, and announcement and notice after revocation. A measure being required does not prove that it occurred.

In the revocation scenario following a failure to correct under this article, the input counts only the years prescribed by Article 31 for the supervisors directly in charge and other directly responsible personnel. Exactly ten years matches. Nine shortens the term and eleven exceeds it. The model leaves start and end dates, actual professional activity and restrictions under other legal grounds outside scope.

The duration check is conditional. Excluding revocation under this article or reporting exactly ten years satisfies the conditional. Only established revocation and a duration other than ten refute it. Satisfaction alone establishes neither revocation, an active ban nor compliance in practice.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_03_019/articles/第031条.md`; national coverage registration is in [`data/semantic_coverage/electronic-signature-service-provider-liability.json`](../../../../data/semantic_coverage/electronic-signature-service-provider-liability.json).
