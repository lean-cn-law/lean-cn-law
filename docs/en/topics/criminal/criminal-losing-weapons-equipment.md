# Losing weapons and equipment: elements and fixed-term bounds under Criminal Law Art. 441

[中文](../../../topics/criminal/criminal-losing-weapons-equipment.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/LosingWeaponsEquipmentCrime.lean) · [Mapping](../../mapping/criminal/criminal-losing-weapons-equipment.md)

Article 441 of the Criminal Law provides: losing weapons and equipment without timely reporting or with other serious circumstances — up to three years or criminal detention.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 441; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “weapons and equipment”, “losing”, “failure to report timely” and “other serious circumstances”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention.

## Boundaries proved by the model

- **Article 441 (elements)**: loses weapons and equipment ∧ (fails to report timely ∨ other serious circumstances) → elements established.
- **Article 441 fixed-term bounds**: up to three years = 6–36 months (criminal detention not modeled).

## Examples and boundaries

- Conjunction plus alternative: where loss is established, at least one of failure to report timely or other serious circumstances established → established; loss negated or both aggravating circumstances negated → negated; where loss is established, failure to report undetermined and other serious circumstances established → established, failure to report undetermined and other serious circumstances negated → undetermined.
- Month bounds: 5 negated, 6 and 36 established, 37 negated.

## Questions for legal review

1. **“Weapons and equipment”**: scope.
2. **“Losing”**: the assessment standard.
3. **“Failure to report timely”**: time limit and procedure.
4. **“Other serious circumstances”**: the assessment standard.
5. **Boundary with Article 436 (accidents involving weapons and equipment) and other offences**: left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 441 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.LosingWeaponsEquipmentCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/LosingWeaponsEquipmentCrime.lean --check-downstream` generated 23 candidates (23 valid, 0 invalid), killed 23/23 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
