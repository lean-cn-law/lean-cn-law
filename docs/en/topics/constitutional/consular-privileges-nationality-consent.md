# Nationality and consent for consular officers: Consular Privileges Regulations Art. 2

[中文](../../../topics/constitutional/consular-privileges-nationality-consent.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/ConsularPrivileges/NationalityAndConsent.lean) · [Mapping shard](../../mapping/constitutional/consular-privileges-nationality-consent.md)

Article 2 of the Regulations provides that consular officers shall be nationals of the sending State; appointing a person of Chinese or third-State nationality or permanent residence in China of the sending State requires Chinese competent authority consent; and such consent may be revoked at any time.

## Source and scope

- PRC Regulations on Consular Privileges and Immunities (`cn_02_019`, adopted and effective 1990-10-30).
- Sentences are modeled separately, sharing the complete quotation.
- Not included: specific findings on nationality, permanent residence, consent and revocation.

## Boundary checked by the model

- **First sentence**: consular officer is of sending-State nationality.
- **Second sentence**: not in specified nationality/residence case ∨ consent obtained.
- **Third sentence**: Chinese competent authority may revoke consent at any time.

## Examples and boundaries

- The second sentence is conditional: holds when condition is negated; negated when condition holds without consent; undetermined when condition undetermined and consent negated.

## Questions for legal review

1. **"Person permanently resident in China of the sending State"**: determination of permanent residence.
2. **"Consent of the Chinese competent authority"**: form and effect of revocation.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 2 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.NationalityAndConsent`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/NationalityAndConsent.lean --check-downstream`: 6 candidates (6 valid, 0 invalid), 6/6 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
