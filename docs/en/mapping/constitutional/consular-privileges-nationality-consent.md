## Consular Privileges Regulations Art. 2: Nationality and Consent for Consular Officers

Article 2 of the PRC Regulations on Consular Privileges and Immunities (`cn_02_019`, adopted and effective 1990-10-30) provides that consular officers shall be nationals of the sending State; appointing a person of Chinese or third-State nationality, or a person permanently resident in China of the sending State, requires consent of the Chinese competent authority; and the Chinese competent authority may revoke such consent at any time.

Module `CnLaw.Semantics.Constitutional.ConsularPrivileges.NationalityAndConsent`, namespace `CnLaw.Semantics.Constitutional.ConsularPrivileges.NationalityAndConsent`. It does not duplicate existing `ConsularPrivileges` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 2 first sentence (nationality) | Consular officer is of sending-State nationality → requirement holds. | `art2_nationality_iff`, `art2_nationality_negated_iff`, `art2_nationality_edges` |
| Art. 2 second sentence (consent) | Not of specified nationality/residence ∧ or consent obtained → holds; specified case without consent → negated. | `art2_consent_iff`, `art2_consent_negated_iff`, `art2_consent_edges` |
| Art. 2 third sentence (revocation) | Chinese competent authority may revoke consent at any time → requirement holds. | `art2_revocation_iff`, `art2_revocation_negated_iff`, `art2_revocation_edges` |

**Not included.** Specific findings on nationality, permanent residence, consent and revocation are left to external facts or authoritative interpretation; "may" is discretionary.

**Usage note.** Sentences are modeled separately, sharing the complete Article 2 quotation. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.NationalityAndConsent`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/NationalityAndConsent.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; 6/6 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_019/articles/第002条.md`; national coverage registration is in [`data/semantic_coverage/consular-privileges-nationality-consent.json`](../../../../data/semantic_coverage/consular-privileges-nationality-consent.json).
