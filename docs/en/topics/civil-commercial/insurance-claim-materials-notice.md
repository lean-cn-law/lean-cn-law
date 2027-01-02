# Provision of claim evidence and notice to supplement: Insurance Law Art. 22

[中文](../../../topics/civil-commercial/insurance-claim-materials-notice.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/Insurance/ClaimMaterialsAndNotice.lean) · [Mapping shard](../../mapping/civil-commercial/insurance-claim-materials-notice.md)

Article 22 of the Insurance Law provides for the claimant's duty to supply available relevant evidence and materials and the insurer's duty to give a prompt one-time notice to supplement incomplete materials.

## Source and scope

- PRC Insurance Law (`cn_03_010`, amended and effective 2015-04-24).
- The paragraphs are modeled separately without duplication.
- Not included: specific findings on facts and legal concepts.

## Boundary checked by the model

- **Art. 22(1)**: insurance accident occurs ∧ claim for indemnity or benefit under the contract ∧ supplies available relevant evidence and materials.
- **Art. 22(2)**: insurer, per the contract, considers materials incomplete ∧ gives prompt one-time notice to supplement.

## Examples and boundaries

- Paragraph 1 holds when all three requirements hold; negated when any is negated; undetermined when the rest hold and some condition is undetermined.
- Paragraph 2 holds when both requirements hold; negated when either is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Available to it"**: evidentiary capacity and objective scope.
2. **"Prompt one-time notice"**: timeliness standard and effect of repeated requests.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 22 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.Insurance.ClaimMaterialsAndNotice`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Insurance/ClaimMaterialsAndNotice.lean --check-downstream`: 16 candidates (16 valid, 0 invalid), 16/16 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
