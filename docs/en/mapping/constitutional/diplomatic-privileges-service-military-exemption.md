## Diplomatic Privileges Regulations Art. 17: Exemption from Personal and Public Services and Military Obligations

Article 17 of the PRC Regulations on Diplomatic Privileges and Immunities (`cn_02_011`, adopted and effective 1986-09-05) provides that diplomatic agents are exempt from all personal and public services and military obligations.

Module `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.ExemptionFromServicesAndMilitaryObligations`, namespace `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.ExemptionFromServicesAndMilitaryObligations`. It does not duplicate existing `DiplomaticPrivileges` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 17 (service and military exemption) | Diplomatic agent exempt from all personal and public services and military obligations → Art. 17 holds. | `art17_service_military_exemption_iff`, `art17_service_military_exemption_negated_iff`, `art17_service_military_exemption_edges` |

**Not included.** Specific findings on diplomatic agent status and scope of services and military obligations are left to external facts or authoritative interpretation.

**Usage note.** Art. 17 has a single requirement. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.ExemptionFromServicesAndMilitaryObligations`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/ExemptionFromServicesAndMilitaryObligations.lean --check-downstream` (2 candidates: 2 valid, 0 invalid; 2/2 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_011/articles/第017条.md`; national coverage registration is in [`data/semantic_coverage/diplomatic-privileges-service-military-exemption.json`](../../../../data/semantic_coverage/diplomatic-privileges-service-military-exemption.json).
