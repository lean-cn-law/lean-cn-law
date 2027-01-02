# Prohibitions in reinsurance: Insurance Law Art. 29

[中文](../../../topics/civil-commercial/insurance-reinsurance-prohibitions.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/Insurance/ReinsuranceProhibitions.lean) · [Mapping shard](../../mapping/civil-commercial/insurance-reinsurance-prohibitions.md)

Article 29 of the Insurance Law prohibits the reinsurer from demanding premium from the original policyholder, prohibits the original insured or beneficiary from claiming directly against the reinsurer, and prohibits the ceding insurer from refusing or delaying performance of its original insurance liability on the ground that the reinsurer failed to perform.

## Source and scope

- PRC Insurance Law (`cn_03_010`, amended and effective 2015-04-24).
- The paragraphs are modeled separately without duplication.
- Not included: specific findings on conduct and legal concepts.

## Boundary checked by the model

- **Art. 29(1)**: no demand for premium by the reinsurer from the original policyholder.
- **Art. 29(2)**: no claim by the original insured or beneficiary against the reinsurer.
- **Art. 29(3)**: no combination of (reinsurer's non-performance ∧ ceding insurer's refusal or delay).

## Examples and boundaries

- Paragraphs 1 and 2: hold where the conduct is absent; negated where present; undetermined when undetermined.
- Paragraph 3: holds where either requirement is negated; negated where both are established; with no negated requirement, undetermined when some requirement is undetermined.

## Questions for legal review

1. **"Non-performance of reinsurance obligations"**: test and defence.
2. **"Refusal or delay in performance"**: forms of conduct and proof.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 29 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.Insurance.ReinsuranceProhibitions`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Insurance/ReinsuranceProhibitions.lean --check-downstream`: 10 candidates (10 valid, 0 invalid), 10/10 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
