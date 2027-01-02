# Definition of reinsurance and written disclosure duty: Insurance Law Art. 28

[中文](../../../topics/civil-commercial/insurance-reinsurance-definition-disclosure.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/Insurance/ReinsuranceDefinitionAndDisclosure.lean) · [Mapping shard](../../mapping/civil-commercial/insurance-reinsurance-definition-disclosure.md)

Article 28 of the Insurance Law defines reinsurance and requires the ceding insurer, at the reinsurer's request, to disclose in writing its retained liability and relevant information on the original insurance.

## Source and scope

- PRC Insurance Law (`cn_03_010`, amended and effective 2015-04-24).
- The paragraphs are modeled separately without duplication.
- Not included: specific findings on facts and legal concepts.

## Boundary checked by the model

- **Art. 28(1)**: insurer transfers underwritten business ∧ transfers it partially to other insurers in reinsurance form → reinsurance.
- **Art. 28(2)**: at reinsurer's request ∧ ceding insurer discloses in writing its retained liability and original insurance information.

## Examples and boundaries

- Holds when both requirements hold; negated when either is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Partial transfer"**: proportion and form.
2. **"Retained liability and original insurance information"**: scope of disclosure and written form.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 28 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.Insurance.ReinsuranceDefinitionAndDisclosure`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Insurance/ReinsuranceDefinitionAndDisclosure.lean --check-downstream`: 12 candidates (12 valid, 0 invalid), 12/12 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
