# General provisions and responsibilities (Arts. 1–6): Anti-Food Waste Law chapter batch

[中文](../../../topics/administrative/food-waste-general-provisions.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/FoodWaste/GeneralProvisions.lean) · [Mapping shard](../../mapping/administrative/food-waste-general-provisions.md)

Articles 1–6 of the Anti-Food Waste Law in one chapter/thematic batch: legislative purposes, food and waste definitions, economy/advocacy principles, government and State Council department duties, and official dining norms.

## Source and scope

- PRC Anti-Food Waste Law (`cn_04_074`, adopted and effective 2021-04-29).
- Does not duplicate existing `Enforcement`/`MediaDuties` modules; this batch covers Arts. 1–6 (15 models).
- Not included: Art. 7 onward, to be covered in subsequent thematic batches.

## Boundary checked by the model

- **Art. 1**: prevent food waste, safeguard food security, promote traditional virtues, practice core values, save resources, protect environment, promote sustainable development, enacted per Constitution.
- **Art. 2**: food definition (two paragraphs); food waste definition (two paragraphs).
- **Art. 3**: strict economy and opposing waste; four principles and feasible/reasonable measures; civilized/healthy consumption and green/low-carbon lifestyle.
- **Art. 4**: six tasks of governments at all levels; annual disclosure, measures and continuous promotion by county-level and above local governments.
- **Art. 5**: five paragraphs of duties for development and reform, commerce, market regulation, grain and strategic reserves, and other State Council departments.
- **Art. 6**: official organs etc. refine official dining norms, strengthen management, lead economy; dining arrangements frugal and within standards (conditional norm).

## Examples and boundaries

- Conjunctive models hold where all listed items hold; negated where any is negated; undetermined where any is undetermined.
- Art. 6 para. 2 conditional norm: no requirement to dine is treated as not triggered and holds; dining requirement with frugal arrangement and within standards holds; exceeding standards or non-frugal arrangement is negated; undetermined facts propagate under strong Kleene semantics.

## Questions for legal review

1. **"Rationally utilized according to functional purpose" in Art. 2 para. 2**: treatment of bread, near-expiry food and similar cases.
2. **Four principles in Art. 3**: split or holistic determination and weighting.
3. **Departmental duties in Art. 5**: overlaps and coordination among departments.
4. **"Prescribed standards" in Art. 6 para. 2**: basis for official reception dining standards and determination of exceedance.

## Scope and validation

- The model proves the logical consequence of the conditions in Arts. 1–6 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Administrative.FoodWaste.GeneralProvisions`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- All 15 models provide dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/FoodWaste/GeneralProvisions.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
