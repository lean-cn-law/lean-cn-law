# Prevention measures and standards by food sector (Arts. 7, 9, 11–16): Anti-Food Waste Law thematic batch

[中文](../../../topics/administrative/food-waste-prevention-measures.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/FoodWaste/PreventionMeasures.lean) · [Mapping shard](../../mapping/administrative/food-waste-prevention-measures.md)

This thematic batch covers anti-food waste measures for catering, schools, tourism, retail, events/families/individuals, grain processing and shelf-life marking.

## Source and scope

- PRC Anti-Food Waste Law (`cn_04_074`, adopted and effective 2021-04-29).
- Does not duplicate existing modules or the Arts. 1–6 batch; covers 8 articles with 17 models.
- Exclusions: Arts. 8, 10, 22 already modelled on main; Art. 17 onward left for later batches.

## Boundary checked by the model

- **Art. 7**: five operator measures; prohibition on inducing/misleading over-ordering; menu information/prompts and serving utensils/packaging; clean-plate rewards and obvious-waste fee with clear standard; digital scientific management.
- **Art. 9**: school monitoring/evaluation, canteen management, off-campus provider entry/exit and best selection; canteen refined management, meal supply/matching, specifications/tastes/opinions, quality assurance.
- **Art. 11**: tourism operators guide civilized/healthy dining, agencies/guides arrange group meals/reminders, inclusion in quality standard grading.
- **Art. 12**: daily inspection by supermarkets/malls and classified management of near-expiry food with special marking or central display.
- **Art. 13**: governments oppose extravagance and build economy atmosphere; weddings/funerals etc. dining moderately prepared/ordered and civilized/healthy (conditional norm).
- **Art. 14**: individual consumption concepts and rational ordering/taking; family good habits and need-based purchase/storage/preparation.
- **Art. 15**: national standards, technology promotion, moderate/comprehensive processing and loss reduction; operator storage/transport/processing improvement, utilization, avoiding over-processing/excess raw materials.
- **Art. 16**: standards consider anti-food waste as important factor and maximize prevention while ensuring safety; shelf-life scientifically set, prominently marked and identifiable.

## Examples and boundaries

- Conjunctive models hold where all listed items hold; negated where any is negated; undetermined where any is undetermined.
- Art. 13 para. 2 conditional norm: no dining requirement is treated as not triggered and holds; dining requirement with moderate preparation and civilized/healthy dining holds; any failed consequence is negated; undetermined facts propagate under strong Kleene semantics.

## Questions for legal review

1. **Permissive measures in Art. 7**: whether rewards, fees and digital management must be implemented.
- **"Best selection" in Art. 9**: standards and procedure for selecting off-campus meal providers.
- **"Near expiry" in Art. 12**: threshold definition and classification methods.
- **"Scientifically and reasonably set shelf-life" in Art. 16**: alignment with Food Safety Law shelf-life labelling rules.

## Scope and validation

- The model proves the logical consequence of the conditions in Arts. 7, 9, 11–16 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Administrative.FoodWaste.PreventionMeasures`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- All 17 models provide dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/FoodWaste/PreventionMeasures.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
