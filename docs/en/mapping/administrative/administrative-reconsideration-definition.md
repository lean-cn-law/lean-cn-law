---

## Administrative Reconsideration Law, Arts. 2 and 19 — definition of administrative act and scope of reconsideration

[PRC Administrative Reconsideration Law](https://flk.npc.gov.cn/), as revised in 2023 and effective on 1 January 2024 (`cn_04_036`; checked 15 December 2026).
Module `CnLaw.Semantics.Administrative.Reconsideration.Definitions`, theorem namespace `CnLaw.Semantics.ReconsiderationDefinitions`.
Linked to [legal review claim #444](https://github.com/lean-cn-law/lean-cn-law/issues/444).

| Provision | Scenario and result | Public theorems |
| --- | --- | --- |
| Art. 2(2) | An administrative act includes acts of administrative organs and acts of organizations authorized by laws, regulations or rules when the authorization basis is present. | `administrativeAct2_iff` |
| Art. 2(1) | Application of this Law requires all five elements: applicant qualification, an administrative act, belief that lawful rights are infringed, filing of an application, and handling by the reconsideration organ; the belief of infringement remains an external fact. | `scope2_iff` |
| Arts. 2(1), 2(2) | Compares a closed-list reading limited to organizations authorized by laws, regulations or rules with an expansive reading also covering entrusted organizations or other public-function bodies. Both are `unverified`, do not enter the current rule set, and disagree in a synthetic case where only an entrusted organization acted. | `art2Candidates_disagree_and_pending` |
| Art. 19(1), (3) | Where an entrusted organization acts, the entrusting administrative organ is the respondent; an authorized organization is the respondent only when both the authorized act and statutory authorization basis are present. | `entrusted_respondent_iff`, `authorized_respondent_iff` |

Model boundary: the supplied text does not contain the text of Administrative Litigation Law Art. 2(2), so no cross-statute quotation is invented and no divergence between the two definitions is decided; the cross-statute scope boundary awaits legal review. Both candidate readings are `unverified` and excluded from the current rule set, and are not classified as legislative defects, interpretive gaps or constructive leave. All theorems are anti-false-positive checks, not defects entered into the ledger, and await legal review. Independent Norm comparison and legal review remain pending.
