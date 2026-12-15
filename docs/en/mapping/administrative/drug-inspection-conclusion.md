---

## Drug Administration Law, Arts. 98, 100 and 121 — classification of counterfeit or substandard drugs and stating the inspection conclusion

[PRC Drug Administration Law](https://flk.npc.gov.cn/), as revised on 26 August 2019 and effective on 1 December 2019 (`cn_04_007`; checked 15 December 2026).
Module `CnLaw.Semantics.Administrative.DrugAdministration.InspectionConclusion`, theorem namespace `CnLaw.Semantics.DrugAdministrationInspection`.
Linked to [legal review claim #444](https://github.com/lean-cn-law/lean-cn-law/issues/444).

| Provision | Scenario and result | Public theorems |
| --- | --- | --- |
| Art. 98 | Being counterfeit or substandard satisfies the classification and is separately conjoined with production, sale or use; unapproved production or import requires both the conduct and absence of approval. The specific items in paragraphs 2 and 3 are not expanded in the supplied skeleton and remain external facts. | `violations98_production_iff`, `violations98_unapproved_iff` |
| Art. 100(1), (2) | Compliant sampling inspection requires both charging no fee and purchasing the samples. | `samplingDuty_iff` |
| Art. 121 | A penalty decision for counterfeit or substandard drugs triggers the duty to state the quality inspection conclusion; where such a decision exists but no quality inspection conclusion is available, the universal duty produces an unsatisfiable statement state. | `duty121_iff`, `duty_without_conclusion` |
| Art. 121 | Compares two parallel readings: applying universally to all counterfeit/substandard drug penalty decisions, and limiting it to cases legally requiring and having a quality inspection. Both are `unverified`, do not enter the current rule set, and disagree in a synthetic case where counterfeit/substandard status is established without inspection. | `art121Candidates_disagree_and_pending` |

Model boundary: the supplied skeleton of Art. 98 does not expand the items in paragraphs 2 and 3, so the model does not invent statutory text and treats counterfeit or substandard classification as an external fact. The interpretation of Art. 121 retains two parallel candidates, all `unverified`, excluded from the current rule set, and is not classified as a legislative defect, interpretive gap or constructive leave. All theorems are anti-false-positive checks, not defects entered into the ledger, and await legal review. Independent Norm comparison and legal review remain pending.
