# Kitchen waste reduction, nutrition/support, reporting, local measures and commencement (Arts. 24–27, 31–32): Anti-Food Waste Law thematic batch

[中文](../../../topics/administrative/food-waste-final-provisions.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/FoodWaste/FinalProvisions.lean) · [Mapping shard](../../mapping/administrative/food-waste-final-provisions.md)

The final thematic batch covers kitchen waste source reduction, nutrition monitoring/popularisation, government support/procurement/tax policy, report handling, local measures and commencement.

## Source and scope

- PRC Anti-Food Waste Law (`cn_04_074`, adopted and effective 2021-04-29).
- Does not duplicate existing modules or the previous three batches; covers 6 articles with 8 models and completes 32/32 open PR coverage of the Law.
- Not included: specific findings on kitchen waste reduction, nutrition monitoring, procurement/tax policy, report handling and local measures.

## Boundary checked by the model

- **Art. 24**: units, households and individuals generating kitchen waste must fulfil source reduction obligations according to law (conditional norm).
- **Art. 25**: nutrition monitoring ∧ knowledge popularisation ∧ scientific dietary habits ∧ reduced disease risk.
- **Art. 26**: county-level and above governments support research/technology development; government procurement conducive to preventing waste; State tax policies conducive to preventing waste (three paragraphs).
- **Art. 27**: right to report discovered food waste ∧ receiving departments handle timely according to law.
- **Art. 31**: provincial or prefecture-level cities/autonomous prefectures formulate local specific measures based on circumstances and needs.
- **Art. 32**: in force from valid Gregorian date ≥ 2021-04-29; invalid undetermined.

## Examples and boundaries

- Conditional norm: no kitchen waste generation not triggered and holds; generation with obligation fulfilled holds; generation without fulfilment negated; undetermined facts propagate under strong Kleene semantics.
- Conjunctive models hold where all listed items hold; negated where any is negated; undetermined where any is undetermined.
- Art. 32: 2021-04-28 and 2021-01-01 not yet in force; 2021-04-29, 2021-04-30 and 2022-04-29 in force; 2021-13-01 and 2021-02-29 invalid dates undetermined.

## Questions for legal review

1. **"Kitchen waste source reduction obligation" in Art. 24**: alignment with the Solid Waste Pollution Prevention Law.
2. **"Tax policies conducive to preventing food waste" in Art. 26**: specific taxes and incentives.
3. **"Effective from the date of promulgation" in Art. 32**: whether the promulgation date is 2021-04-29 and same-day effect.

## Scope and validation

- The model proves the logical consequence of the conditions in Arts. 24–27, 31–32 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Administrative.FoodWaste.FinalProvisions`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- All eight models provide dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/FoodWaste/FinalProvisions.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
