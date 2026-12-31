# Persons with insurable interest and contract invalidity: Insurance Law Art. 31

[中文](../../../topics/civil-commercial/insurance-interest.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/Insurance/InsuranceInterest.lean) · [Mapping shard](../../mapping/civil-commercial/insurance-interest.md)

Article 31 of the Insurance Law sets out the four categories of persons in whom the policyholder has an insurable interest, deemed interest where the insured consents, and invalidity of a contract where the policyholder lacks insurable interest in the insured at formation.

## Source and scope

- PRC Insurance Law (`cn_03_010`, amended and effective 2015-04-24).
- The paragraphs are modeled separately without duplication.
- Not included: specific findings on identity relations, consent and the existence of insurable interest.

## Boundary checked by the model

- **Art. 31(1)**: one of self / spouse, children, parents / other family members or close relatives with a maintenance or support relationship / workers with a labour relationship with the policyholder.
- **Art. 31(2)**: outside paragraph 1 persons ∧ insured consents to the policyholder concluding the contract → deemed insurable interest.
- **Art. 31(3)**: at contract formation ∧ policyholder lacks insurable interest in insured → contract void.

## Examples and boundaries

- Paragraph 1 four-way disjunction: holds if any one holds; negated when all four are negated; undetermined where partly undetermined with no established item.
- Paragraphs 2 and 3 are two-requirement conjunctions: hold when both hold; negated when either is negated.

## Questions for legal review

1. **Item (3) "maintenance or support relationship"**: test.
2. **Item (4) "labour relationship"**: whether de facto labour relations count.
3. **Consent under paragraph 2**: form and timing.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 31 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.Insurance.InsuranceInterest`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Insurance/InsuranceInterest.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
