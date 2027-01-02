## Diplomatic Privileges Regulations Art. 11: Diplomatic Couriers, Temporary Couriers and Captain Transmission of Diplomatic Bags

Article 11 of the PRC Regulations on Diplomatic Privileges and Immunities (`cn_02_011`, adopted and effective 1986-09-05) provides for courier certificates and inviolability, equivalent immunity for temporary couriers, and transmission of diplomatic bags by aircraft captains.

Module `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.DiplomaticCouriersAndBags`, namespace `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.DiplomaticCouriersAndBags`. It does not duplicate existing `DiplomaticPrivileges` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 11(1) first sentence (courier certificate) | Diplomatic courier holds certificate from sending-State authority → requirement holds. | `art11_courier_certificate_iff`, `art11_courier_certificate_negated_iff`, `art11_courier_certificate_edges` |
| Art. 11(1) second sentence (inviolability) | Courier is inviolable and not subject to arrest or detention → requirement holds. | `art11_courier_inviolability_iff`, `art11_courier_inviolability_negated_iff`, `art11_courier_inviolability_edges` |
| Art. 11(2) (temporary courier) | Holds temporary certificate ∧ while responsible for carrying bag ∧ enjoys same immunity → paragraph 2 holds. | `art11_temporary_courier_immunity_iff`, `art11_temporary_courier_immunity_negated_iff`, `art11_temporary_courier_immunity_edges` |
| Art. 11(3) first sentence (captain transmission) | Captain entrusted to transmit bag ∧ holds official certificate stating bag count → first sentence holds. | `art11_captain_transmission_iff`, `art11_captain_transmission_negated_iff`, `art11_captain_transmission_edges` |
| Art. 11(3) second sentence (not regarded as courier) | Captain shall not be regarded as diplomatic courier → second sentence holds. | `art11_captain_not_courier_iff`, `art11_captain_not_courier_negated_iff`, `art11_captain_not_courier_edges` |
| Art. 11(3) third sentence (embassy receipt) | Embassy sends personnel to receive and hand over the bag → third sentence holds. | `art11_embassy_receives_bag_iff`, `art11_embassy_receives_bag_negated_iff`, `art11_embassy_receives_bag_edges` |

**Not included.** Specific findings on certificates, inviolability, temporary courier immunity, captain transmission and receipt are left to external facts or authoritative interpretation.

**Usage note.** The paragraphs and clauses are modeled separately, sharing the complete quotation of each paragraph. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.DiplomaticCouriersAndBags`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/DiplomaticCouriersAndBags.lean --check-downstream` (18 candidates: 18 valid, 0 invalid; 18/18 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_011/articles/第011条.md`; national coverage registration is in [`data/semantic_coverage/diplomatic-privileges-couriers-bags.json`](../../../../data/semantic_coverage/diplomatic-privileges-couriers-bags.json).
