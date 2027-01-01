## Diplomatic Privileges Regulations Art. 2: Nationality Principle, Consent and Revocation

Article 2 of the PRC Regulations on Diplomatic Privileges and Immunities (`cn_02_011`, adopted and effective 1986-09-05) provides that embassy diplomatic personnel shall in principle have the nationality of the sending State, that appointing Chinese or third-State nationals requires consent of the competent Chinese authority, and that the Chinese authority may revoke such consent at any time.

Module `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.DiplomaticPersonnelNationality`, namespace `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.DiplomaticPersonnelNationality`. It does not duplicate existing `DiplomaticPrivileges` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 2 first sentence (nationality principle) | Embassy diplomatic personnel have sending-State nationality in principle → nationality principle holds. | `art2_nationality_principle_iff`, `art2_nationality_principle_negated_iff`, `art2_nationality_principle_edges` |
| Art. 2 second sentence (consent) | Appoints Chinese or third-State nationals ∧ obtains consent of competent Chinese authority → consent requirement holds. | `art2_third_state_national_consent_iff`, `art2_third_state_national_consent_negated_iff`, `art2_third_state_national_consent_edges` |
| Art. 2 third sentence (revocation) | Competent Chinese authority may revoke such consent at any time → revocation power holds. | `art2_revocation_of_consent_iff`, `art2_revocation_of_consent_negated_iff`, `art2_revocation_of_consent_edges` |

**Not included.** Specific findings on nationality, appointment, consent and revocation are left to external facts or authoritative interpretation; "may revoke" is discretionary and marked by input facts.

**Usage note.** The sentences are modeled separately and share the complete quotation of Art. 2. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.DiplomaticPersonnelNationality`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/DiplomaticPersonnelNationality.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; 6/6 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_011/articles/第002条.md`; national coverage registration is in [`data/semantic_coverage/diplomatic-privileges-personnel-nationality.json`](../../../../data/semantic_coverage/diplomatic-privileges-personnel-nationality.json).
