# Social capital, insurance business and cooperative benefit-linking: Black Soil Protection Law Art. 25

[中文](../../../topics/ecology/black-soil-market-social-participation.md) · [Lean model](../../../../CnLaw/Semantics/Ecology/BlackSoil/MarketAndSocialParticipation.lean) · [Mapping shard](../../mapping/ecology/black-soil-market-social-participation.md)

Article 25 has three paragraphs covering social capital investment principles and investor protection, encouragement of insurance business, and support for cooperatives to establish benefit-linking and socialized service mechanisms.

## Source and scope

- PRC Black Soil Protection Law (`cn_07_021`, adopted 2022-06-24, effective 2022-08-01).
- Does not duplicate existing `BlackSoil` modules.
- Not included: specific findings on social capital, insurance business, benefit-linking and scale operation.

## Boundary checked by the model

- **Art. 25 para. 1**: policy support ∧ social participation ∧ market-oriented operation ∧ encourage social capital investment ∧ protect investors' legitimate rights.
- **Art. 25 para. 2**: encourage insurance institutions to carry out insurance business ∧ related to black soil protection.
- **Art. 25 para. 3**: establish benefit-linking mechanism ∧ socialized service mechanism ∧ appropriate scale operation ∧ quality/brand/standardized production ∧ improve black soil output efficiency.

## Examples and boundaries

- Paras. 1 and 3 hold where all listed requirements hold; negated where any is negated; undetermined where any is undetermined.
- Para. 2 holds where both requirements hold; negated where either is negated; undetermined where either is undetermined.

## Questions for legal review

1. **"Policy support, social participation, market-oriented operation" in para. 1**: policy tools and investor protection mechanism.
2. **"Black soil protection-related insurance business" in para. 2**: product scope and alignment with policy-based insurance.
3. **"Appropriate scale operation" in para. 3**: scale criteria and protection of farmers' rights.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 25 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Ecology.BlackSoil.MarketAndSocialParticipation`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/MarketAndSocialParticipation.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
