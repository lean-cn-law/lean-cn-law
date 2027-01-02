## Missing contents and no signature on file. Can the postal enterprise claim the ordinary mail exemption?

Module `CnLaw.Semantics.Economic.PostalLaw.OrdinaryLoss`, namespace `CnLaw.Semantics.Economic.PostalLaw.OrdinaryLoss`.

Articles 45 and 46 of the [Postal Law](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_4a75c57f63864fc88e8ccfcca0e8c352.html) (second amendment effective 24 April 2015) rely on the ordinary mail definition in Article 84. The question is whether a recipient signature is **required** on delivery. The absence of a signature record after loss cannot establish that no signature was required.

Assume mail within the universal service scope, no receipt issued at acceptance, a proven shortage of contents and intentional causation by the postal enterprise ruled out. The table tests whether Article 46 supplies an exemption.

| Signature on delivery | Loss caused by gross negligence | Article 46 exemption |
| --- | --- | --- |
| Not required | Ruled out | Available |
| Unresolved | Ruled out | Pending |
| Required | Ruled out | Unavailable because the ordinary mail definition fails |
| Not required | Unresolved | Pending |
| Not required | Established | Unavailable under the statutory exception |

Only the ordinary mail component of the [classification model](../../../../CnLaw/Semantics/Economic/PostalLaw/DefinitionsAndSupplementary.lean) is used. This connects the [existing rules](../../../../CnLaw/Semantics/Economic/PostalServices/LossAndInquiry.lean) for routing a loss and checking the exemption within its scope. If Article 46 is unavailable, classification as recorded mail, liability and amount still need separate review. Express items and special rules for international services are outside this test.

| Source and check | Proof |
| --- | --- |
| Article 45(1) and (2). Chapter V covers both mail and remittance losses within universal service. The express referral to civil law outside that scope names mail alone. Remittances do not require the mail loss categories | `remittance_bounds`, `civil_cannot_use_exemption` |
| Articles 45(3), 46 and 84. Loss, damage or missing contents suffice for the loss element. Check scope, receipt and signature requirements too. Mere delay supplies none of the three loss categories | `ordinary_bounds`, `ordinary_pending` |
| Article 46. Intent or gross negligence must cause the loss. Either defeats the exemption even if other facts are pending | `exemption_bounds`, `exemption_pending`, `shortage_controls` |
| Four extracted records for [Article 45](../../../../corpus/national/cn_05_006/articles/第045条.md) and [Article 46](../../../../corpus/national/cn_05_006/articles/第046条.md). Distinguish mail from remittances and test omitted loss categories, changed connectives, the wrong mail type and missing exceptions | `terms_and_controls` |
| Article 45 paragraphs 1–3, Article 46 and Article 84 paragraph 9. Check the edition and paragraph for remittances, non-universal mail, loss, exemption and classification | `ordinary_loss_sources` |

The [record checks](../../../../CnLaw/Generated/Economic/S006/NormVerify.lean) use the actual Postal Law records to compare the subject, statement and exceptions.
