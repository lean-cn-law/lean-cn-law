## Consular Privileges Regulations Art. 18: Exemption from Services and Military Obligations, and from Foreigner Registration and Residence Permit Obligations

Article 18 of the PRC Regulations on Consular Privileges and Immunities (`cn_02_019`, adopted and effective 1990-10-30) provides that consular members are exempt from all personal and public services and military obligations, and that consular officers and consular administrative and technical staff are exempt from obligations under PRC laws and regulations on foreigner registration and residence permits.

Module `CnLaw.Semantics.Constitutional.ConsularPrivileges.ServiceAndRegistrationExemptions`, namespace `CnLaw.Semantics.Constitutional.ConsularPrivileges.ServiceAndRegistrationExemptions`. It does not duplicate existing `ConsularPrivileges` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 18(1) (services and military) | Consular members exempt from personal/public services and military obligations → paragraph 1 holds. | `art18_service_military_exemption_iff`, `art18_service_military_exemption_negated_iff`, `art18_service_military_exemption_edges` |
| Art. 18(2) (registration and residence permit) | Officers and admin/technical staff exempt from registration and residence permit obligations → paragraph 2 holds. | `art18_registration_exemption_iff`, `art18_registration_exemption_negated_iff`, `art18_registration_exemption_edges` |

**Not included.** Specific findings on scope of consular members/officers, services/military obligations and registration/residence permit obligations are left to external facts or authoritative interpretation.

**Usage note.** The paragraphs are modeled separately. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.ServiceAndRegistrationExemptions`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/ServiceAndRegistrationExemptions.lean --check-downstream` (4 candidates: 4 valid, 0 invalid; 4/4 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_019/articles/第018条.md`; national coverage registration is in [`data/semantic_coverage/consular-privileges-service-registration-exemptions.json`](../../../../data/semantic_coverage/consular-privileges-service-registration-exemptions.json).
