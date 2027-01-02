# Nationality principle, consent and revocation for embassy diplomatic personnel: Diplomatic Privileges Regulations Art. 2

[中文](../../../topics/constitutional/diplomatic-privileges-personnel-nationality.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/DiplomaticPrivileges/DiplomaticPersonnelNationality.lean) · [Mapping shard](../../mapping/constitutional/diplomatic-privileges-personnel-nationality.md)

Article 2 of the Regulations provides that embassy diplomatic personnel shall in principle have the sending-State nationality, that appointing Chinese or third-State nationals requires consent of the competent Chinese authority, and that the Chinese authority may revoke consent at any time.

## Source and scope

- PRC Regulations on Diplomatic Privileges and Immunities (`cn_02_011`, adopted and effective 1986-09-05).
- The sentences are modeled separately and share the complete quotation of Art. 2.
- Not included: specific findings on nationality, appointment, consent and revocation; "may revoke" is discretionary.

## Boundary checked by the model

- **First sentence**: embassy diplomatic personnel have sending-State nationality in principle.
- **Second sentence**: appoints Chinese or third-State nationals ∧ obtains consent of competent Chinese authority.
- **Third sentence**: competent Chinese authority may revoke consent at any time.

## Examples and boundaries

- Sentences 1 and 3 have a single requirement; sentence 2 is a two-requirement conjunction.
- Holds when all requirements hold; negated when any is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"In principle"**: exceptions and proof.
2. **"Competent Chinese authority"**: specific organ and form of consent.
3. **"Revoke at any time"**: procedure and effect.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 2 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.DiplomaticPersonnelNationality`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/DiplomaticPersonnelNationality.lean --check-downstream`: 6 candidates (6 valid, 0 invalid), 6/6 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
