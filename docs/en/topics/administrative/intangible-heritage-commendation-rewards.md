# Commendation and rewards: Intangible Cultural Heritage Law Art. 10

[中文](../../../topics/administrative/intangible-heritage-commendation-rewards.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/IntangibleHeritage/CommendationAndRewards.lean) · [Mapping shard](../../mapping/administrative/intangible-heritage-commendation-rewards.md)

Article 10 of the Intangible Cultural Heritage Law provides for commendation and rewards, in accordance with relevant State rules, to organisations and individuals making significant contributions to intangible cultural heritage protection.

## Source and scope

- PRC Intangible Cultural Heritage Law (`cn_04_056`, adopted 2011-02-25, effective 2011-06-01).
- Does not duplicate existing `IntangibleHeritage` modules.
- Not included: specific findings on significant contribution and commendation/rewards.

## Boundary checked by the model

- **Art. 10**: organisation or individual makes significant contribution ∧ commended and rewarded per State rules.

## Examples and boundaries

- Holds when both requirements hold; negated when either is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Significant contribution"**: criteria and procedure.
2. **"Relevant State rules"**: normative basis for rewards.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 10 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.CommendationAndRewards`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/CommendationAndRewards.lean --check-downstream`: 6 candidates (6 valid, 0 invalid), 6/6 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
