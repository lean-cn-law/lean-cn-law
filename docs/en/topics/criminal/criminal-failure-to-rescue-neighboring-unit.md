# Refusing to rescue a neighboring unit: elements and fixed-term bounds under Criminal Law Art. 429

[中文](../../../topics/criminal/criminal-failure-to-rescue-neighboring-unit.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/FailureToRescueNeighboringUnitCrime.lean) · [Mapping](../../mapping/criminal/criminal-failure-to-rescue-neighboring-unit.md)

Article 429 of the Criminal Law provides: on the battlefield, knowing that a neighboring unit is in a critical situation and has requested rescue, being able to rescue but failing to do so, causing major losses to the neighboring unit — for commanders, up to five years.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 429; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “battlefield”, “neighboring unit”, “critical situation”, “request for rescue”, “able to rescue”, “fails to rescue”, “major losses” and “commanders”; surrender, meritorious service, combined punishment; sentencing discretion.

## Boundaries proved by the model

- **Article 429 (elements)**: knows the neighboring unit is in a critical situation ∧ requests rescue ∧ is able to rescue ∧ fails to rescue ∧ causes major losses to the neighboring unit → elements established (punishable subject: commanders).
- **Article 429 fixed-term bounds**: up to five years = 6–60 months (the only penalty provided is up to five years).

## Examples and boundaries

- Five-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.
- Month bounds: 5 negated, 6 and 60 established, 61 negated.

## Questions for legal review

1. **“Neighboring unit” and “critical situation”**: the assessment standard.
2. **“Requests rescue” and “able to rescue but fails to rescue”**: the assessment standard and capability judgment.
3. **“Causes major losses to the neighboring unit”**: the assessment standard and causation.
4. **“Commanders”**: scope.
5. **Boundary with disobeying orders in wartime and other offences**: left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 429 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.FailureToRescueNeighboringUnitCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/FailureToRescueNeighboringUnitCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
