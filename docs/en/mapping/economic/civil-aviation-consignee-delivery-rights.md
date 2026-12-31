## Civil Aviation Law Art. 124: Consignee's Rights and Duties to Take Delivery

Article 124 of the PRC Civil Aviation Law (`cn_05_024`, revised 2025-12-27, effective 2026-07-01) sets out in four paragraphs the consignee's right to take delivery, the carrier's notice on arrival, overdue-pickup fees, claims where cargo is admitted lost or not arrived within seven days of the due date, and the relationship with Art. 123.

Module `CnLaw.Semantics.Economic.CivilAviation.ConsigneeDeliveryRights`, namespace `CnLaw.Semantics.Economic.CivilAviation.ConsigneeDeliveryRights`. It does not duplicate the existing `CivilAviation` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 124(1) (right to take delivery) | Not among Art. 123 situations ∧ cargo arrived at destination ∧ due amounts paid ∧ transport conditions performed → paragraph 1 holds. | `art124_consignee_delivery_right_iff`, `art124_consignee_delivery_right_negated_iff`, `art124_consignee_delivery_right_edges` |
| Art. 124(2) first sentence (arrival notice and timely pickup) | No other agreement ∧ cargo arrived ∧ carrier immediately notifies consignee → carrier's notice duty holds; the consignee's timely pickup duty is modeled separately. | `art124_carrier_arrival_notice_iff`, `art124_carrier_arrival_notice_negated_iff`, `art124_carrier_arrival_notice_edges`, `art124_consignee_timely_pickup_iff`, `art124_consignee_timely_pickup_negated_iff`, `art124_consignee_timely_pickup_edges` |
| Art. 124(2) second sentence (overdue pickup fees) | Consignee overdue in picking up ∧ pays storage and other costs to carrier → second sentence holds. | `art124_consignee_overdue_fees_iff`, `art124_consignee_overdue_fees_negated_iff`, `art124_consignee_overdue_fees_edges` |
| Art. 124(3) (claim on loss or non-arrival) | Carrier admits cargo lost ∨ (seven days after due arrival (`daysSinceDueArrival ≥ 7`) ∧ cargo still not arrived) → consignee entitled to claim against carrier under the air cargo transport contract. | `art124_consignee_claim_on_loss_iff`, `art124_consignee_claim_on_loss_negated_iff`, `art124_consignee_claim_on_loss_edges` |
| Art. 124(4) (relationships unaffected) | Consignor-consignee relationship ∧ relationship of third parties deriving rights from consignor or consignee are both unaffected → paragraph 4 holds. | `art124_relationship_preserved_iff`, `art124_relationship_preserved_negated_iff`, `art124_relationship_preserved_edges` |

**Not included.** Specific findings on Art. 123 situations, other agreements, immediate notice, timely pickup, overdue pickup, storage and other costs, admission of loss, due arrival date and third-party relationships are left to external facts or authoritative interpretation; "seven days" in paragraph 3 is expressed as an exact integer number of days (`Nat`) with 6/7/8-day boundary checks.

**Usage note.** The paragraphs and clauses are modeled separately; models sharing the complete quotation of one paragraph are noted. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Economic.CivilAviation.ConsigneeDeliveryRights`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/CivilAviation/ConsigneeDeliveryRights.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_024/articles/第124条.md`; national coverage registration is in [`data/semantic_coverage/civil-aviation-consignee-delivery-rights.json`](../../../../data/semantic_coverage/civil-aviation-consignee-delivery-rights.json).
