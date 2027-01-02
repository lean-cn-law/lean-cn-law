## Consular Privileges Regulations Art. 11: Consular Couriers, Temporary Couriers and Captain/Master Transmission of Consular Bags

Article 11 of the PRC Regulations on Consular Privileges and Immunities (`cn_02_019`, adopted and effective 1990-10-30) provides for consular courier nationality, certificates and inviolability, equivalent immunity for temporary couriers, and transmission of consular bags by commercial aircraft captains or ship masters and receipt by consular posts.

Module `CnLaw.Semantics.Constitutional.ConsularPrivileges.ConsularCouriersAndBags`, namespace `CnLaw.Semantics.Constitutional.ConsularPrivileges.ConsularCouriersAndBags`. It does not duplicate existing `ConsularPrivileges` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 11(1) first sentence (nationality and residence) | Courier is sending-State national ∧ not permanently resident in China → requirement holds. | `art11_courier_nationality_iff`, `art11_courier_nationality_negated_iff`, `art11_courier_nationality_edges` |
| Art. 11(1) second sentence (certificate) | Holds certificate from sending-State authority → requirement holds. | `art11_courier_certificate_iff`, `art11_courier_certificate_negated_iff`, `art11_courier_certificate_edges` |
| Art. 11(1) third sentence (inviolability) | Courier inviolable and not subject to arrest or detention → requirement holds. | `art11_courier_inviolability_iff`, `art11_courier_inviolability_negated_iff`, `art11_courier_inviolability_edges` |
| Art. 11(2) (temporary courier) | Temporary certificate ∧ while responsible for consular bag ∧ same immunity → paragraph 2 holds. | `art11_temporary_courier_immunity_iff`, `art11_temporary_courier_immunity_negated_iff`, `art11_temporary_courier_immunity_edges` |
| Art. 11(3) first sentence (captain/master transmission) | Entrusted to transmit bag ∧ holds official certificate stating bag count → first sentence holds. | `art11_captain_transmission_iff`, `art11_captain_transmission_negated_iff`, `art11_captain_transmission_edges` |
| Art. 11(3) second sentence (not courier) | Captain or master shall not be regarded as consular courier → second sentence holds. | `art11_captain_not_courier_iff`, `art11_captain_not_courier_negated_iff`, `art11_captain_not_courier_edges` |
| Art. 11(3) third sentence (receipt by post) | Agreed with local PRC Government competent authority ∧ consular post sends member to receive bag → third sentence holds. | `art11_consular_post_receives_bag_iff`, `art11_consular_post_receives_bag_negated_iff`, `art11_consular_post_receives_bag_edges` |

**Not included.** Specific findings on certificates, inviolability, temporary courier immunity, captain/master transmission and receipt are left to external facts or authoritative interpretation.

**Usage note.** The paragraphs and clauses are modeled separately, sharing the complete quotation of each paragraph. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.ConsularCouriersAndBags`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/ConsularCouriersAndBags.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_019/articles/第011条.md`; national coverage registration is in [`data/semantic_coverage/consular-privileges-couriers-bags.json`](../../../../data/semantic_coverage/consular-privileges-couriers-bags.json).
