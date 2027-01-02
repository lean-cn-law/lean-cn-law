## Diplomatic Privileges Regulations Art. 22: Transiting or Staying Persons and Third-State Diplomatic Couriers

Article 22 of the PRC Regulations on Diplomatic Privileges and Immunities (`cn_02_011`, adopted and effective 1986-09-05) provides that three categories of persons transiting or staying in China enjoy necessary immunity and inviolability, and that third-State diplomatic couriers and bags transiting China are handled with reference to Arts. 10 and 11.

Module `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.TransitingPersonsAndCouriers`, namespace `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.TransitingPersonsAndCouriers`. It does not duplicate existing `DiplomaticPrivileges` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 22(1) (transiting or staying persons) | Belongs to one of items (1)–(3) → enjoys necessary immunity and inviolability during transit or stay. | `art22_transiting_persons_iff`, `art22_transiting_persons_negated_iff`, `art22_transiting_persons_edges` |
| Art. 22(2) (third-State couriers) | Third-State diplomatic courier and bag transiting China ∧ handled with reference to Arts. 10 and 11 → paragraph 2 holds. | `art22_third_state_courier_reference_iff`, `art22_third_state_courier_reference_negated_iff`, `art22_third_state_courier_reference_edges` |

**Not included.** Specific findings on the three categories, third-State couriers and handling under Arts. 10 and 11 are left to external facts or authoritative interpretation.

**Usage note.** The paragraphs are modeled separately; the paragraph 1 quotation includes the full list. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.TransitingPersonsAndCouriers`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/TransitingPersonsAndCouriers.lean --check-downstream` (16 candidates: 16 valid, 0 invalid; 16/16 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_011/articles/第022条.md`; national coverage registration is in [`data/semantic_coverage/diplomatic-privileges-transiting-persons-couriers.json`](../../../../data/semantic_coverage/diplomatic-privileges-transiting-persons-couriers.json).
