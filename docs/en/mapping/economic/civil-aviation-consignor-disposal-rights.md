## Civil Aviation Law Art. 123: Consignor's Right of Disposal over the Cargo

Article 123 of the PRC Civil Aviation Law (`cn_05_024`, revised 2025-12-27, effective 2026-07-01) sets out in four paragraphs the consignor's right of disposal, notification of unexecutable instructions, the carrier's liability and the termination of the consignor's rights.

Module `CnLaw.Semantics.Economic.CivilAviation.ConsignorDisposalRights`, namespace `CnLaw.Semantics.Economic.CivilAviation.ConsignorDisposalRights`. It does not duplicate the existing `CivilAviation` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 123(1) first part (right of disposal) | Performs contractual obligations ∧ exercises an enumerated disposal right → the first part holds. | `art123_consignor_disposal_right_iff`, `art123_consignor_disposal_right_negated_iff`, `art123_consignor_disposal_right_edges` |
| Art. 123(1) proviso (no loss and payment of costs) | No loss to the carrier or other consignors from exercising the right ∧ pays resulting costs → the proviso holds. | `art123_disposal_right_proviso_iff`, `art123_disposal_right_proviso_negated_iff`, `art123_disposal_right_proviso_edges` |
| Art. 123(2) (notice where instruction cannot be executed) | Instruction cannot be executed ∧ carrier immediately notifies the consignor → paragraph 2 holds. | `art123_instruction_notification_iff`, `art123_instruction_notification_negated_iff`, `art123_instruction_notification_edges` |
| Art. 123(3) (carrier's liability) | Handles cargo per instruction ∧ does not require presentation of the air waybill ∧ causes loss to the lawful holder → carrier bears liability. | `art123_carrier_handling_liability_iff`, `art123_carrier_handling_liability_negated_iff`, `art123_carrier_handling_liability_edges` |
| Art. 123(3) proviso (recovery) | Liability does not preclude recovery from the consignor → the proviso holds. | `art123_carrier_recovery_iff`, `art123_carrier_recovery_negated_iff`, `art123_carrier_recovery_edges` |
| Art. 123(4) (termination and restoration of consignor's rights) | Consignee's rights begin under Art. 124 ∧ not (consignee refuses acceptance ∨ carrier cannot contact consignee) → consignor's rights terminate. | `art123_consignor_rights_termination_iff`, `art123_consignor_rights_termination_negated_iff`, `art123_consignor_rights_termination_edges` |

**Not included.** Determining performance of contractual obligations, exercise of disposal rights, loss, costs, unexecutability of instructions, immediate notice, presentation of documents, lawful holder, recovery and the beginning of the consignee's rights is left to external facts or authoritative interpretation; the specific requirements of Art. 124 are not part of this model.

**Usage note.** The paragraphs and clauses are modeled separately; models sharing the complete quotation of one paragraph are noted. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Economic.CivilAviation.ConsignorDisposalRights`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/CivilAviation/ConsignorDisposalRights.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_024/articles/第123条.md`; national coverage registration is in [`data/semantic_coverage/civil-aviation-consignor-disposal-rights.json`](../../../../data/semantic_coverage/civil-aviation-consignor-disposal-rights.json).
