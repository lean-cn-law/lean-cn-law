# Mobilisation, military measures and free blood donation certificates: Blood Donation Law Art. 6

[中文](../../../topics/administrative/blood-donation-organization-certificates.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/BloodDonation/OrganizationAndCertificates.lean) · [Mapping shard](../../mapping/administrative/blood-donation-organization-certificates.md)

Article 6 of the Blood Donation Law sets out the mobilisation duties of state organs, the military, social groups, enterprises and institutions, residents' committees and villagers' committees, the authority to formulate measures for active-duty servicemen, and the issuance of free blood donation certificates and appropriate subsidies.

## Source and scope

- PRC Blood Donation Law (`cn_04_032`, adopted 1997-12-29, effective 1998-10-01).
- The paragraphs are modeled separately without duplication.
- Not included: specific findings on organisation categories, age-eligible citizens, military measures and certificates; "may give appropriate subsidy" is discretionary.

## Boundary checked by the model

- **Art. 6(1)**: listed organisation or committee ∧ mobilises and organises age-eligible citizens of the unit or residential area.
- **Art. 6(2)**: PLA health authority formulates mobilisation measures for active-duty servicemen.
- **Art. 6(3)**: issues free blood donation certificate made by State Council health department ∧ relevant unit may give appropriate subsidy.

## Examples and boundaries

- Paragraphs 1 and 3 are two-requirement conjunctions; paragraph 2 has a single requirement.
- Holds when all requirements hold; negated when any is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Age-eligible citizens"**: whether the age standard refers to Art. 2.
2. **"Appropriate subsidy"**: nature and cap.
3. **"PLA health authority"**: current institutional correspondence.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 6 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Administrative.BloodDonation.OrganizationAndCertificates`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/BloodDonation/OrganizationAndCertificates.lean --check-downstream`: 14 candidates (14 valid, 0 invalid), 14/14 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
