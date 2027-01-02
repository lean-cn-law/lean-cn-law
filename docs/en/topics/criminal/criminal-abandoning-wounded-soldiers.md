# Intentionally abandoning wounded or sick soldiers on the battlefield: elements and fixed-term bounds under Criminal Law Art. 444

[中文](../../../topics/criminal/criminal-abandoning-wounded-soldiers.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/AbandoningWoundedSoldiersCrime.lean) · [Mapping](../../mapping/criminal/criminal-abandoning-wounded-soldiers.md)

Article 444 of the Criminal Law provides: intentionally abandoning wounded or sick soldiers on the battlefield, in vile circumstances — for the directly responsible persons, up to five years.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 444; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “battlefield”, “intentionally abandoning”, “wounded or sick soldiers”, “vile circumstances” and “directly responsible persons”; surrender, meritorious service, combined punishment; sentencing discretion.

## Boundaries proved by the model

- **Article 444 (elements)**: intentionally abandons wounded or sick soldiers on the battlefield ∧ vile circumstances → elements established (punishable subject: directly responsible persons).
- **Article 444 fixed-term bounds**: up to five years = 6–60 months (the only penalty provided is up to five years).

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.
- Month bounds: 5 negated, 6 and 60 established, 61 negated.

## Questions for legal review

1. **“Battlefield”**: scope.
2. **“Intentionally abandoning”**: forms of conduct and assessment of intent.
3. **“Wounded or sick soldiers”**: scope.
4. **“Vile circumstances”**: the assessment standard.
5. **“Directly responsible persons”**: scope.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 444 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AbandoningWoundedSoldiersCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/AbandoningWoundedSoldiersCrime.lean --check-downstream` generated 23 candidates (23 valid, 0 invalid), killed 23/23 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
