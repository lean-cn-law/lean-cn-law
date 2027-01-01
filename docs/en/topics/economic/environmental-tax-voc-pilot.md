# Volatile organic compounds environmental protection tax pilot: Environmental Protection Tax Law Art. 27

[中文](../../../topics/economic/environmental-tax-voc-pilot.md) · [Lean model](../../../../CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxVOCPilot.lean) · [Mapping shard](../../mapping/economic/environmental-tax-voc-pilot.md)

Article 27 has three paragraphs covering the VOC pilot and measures formulation/filing, four pilot tasks, and reporting plus amendment suggestions within five years.

## Source and scope

- PRC Environmental Protection Tax Law (`cn_05_049`, consolidated text as amended and effective 2025-10-28).
- Does not duplicate existing `EnvironmentalTaxDischarge` and other modules.
- Not included: specific findings on VOC scope, pilot implementation, report content and amendment suggestions.

## Boundary checked by the model

- **Art. 27 para. 1**: State Council conducts pilot ∧ measures formulated by State Council ∧ filed with NPC Standing Committee.
- **Art. 27 para. 2**: reasonable tax scope and amount range ∧ improved monitoring and emission calculation methods ∧ strengthened coordination ∧ accelerated pilot.
- **Art. 27 para. 3**: years since measures effective ≤ 5 ∧ report to NPC Standing Committee ∧ propose law amendment suggestions.

## Examples and boundaries

- Para. 1 holds where all three hold; negated where any is negated.
- Para. 2 holds where all four hold; negated where any is negated.
- Para. 3 holds where years 0–5 with report and suggestions; years 6 negated; negated report or suggestions yields negation; undetermined facts propagate under strong Kleene semantics.

## Questions for legal review

1. **"Within five years from the date of effect"**: whether the effective day is included and whether the deadline is the corresponding day in year five or year end.
2. **"Pilot implementation measures"**: relation to the Tax Collection and Administration Law and State Council normative documents.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 27 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxVOCPilot`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxVOCPilot.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
