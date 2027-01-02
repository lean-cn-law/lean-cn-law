# Aggravating or mitigating punishment within the statutory range: the two requirements under Criminal Law Art. 62

[中文](../../../topics/criminal/criminal-sentencing-within-range.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/SentencingWithinRangeCrime.lean) · [Mapping](../../mapping/criminal/criminal-sentencing-within-range.md)

Article 62 of the Criminal Law provides: where an offender has circumstances for heavier or lighter punishment provided in this Law, the punishment shall be imposed within the limits of the statutory penalty.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 62.
- Distinct from the existing modules; no duplication.
- Not covered: the scope of “circumstances for heavier or lighter punishment provided in this Law” and the specific limits of the “statutory penalty”; Article 63 (mitigated punishment) and Article 61 (basis for sentencing).

## Boundaries proved by the model

- **Article 62 (within statutory range)**: has statutory aggravating or mitigating circumstances ∧ punished within the limits of the statutory penalty → Article 62 requirement satisfied.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; both established → established.

## Questions for legal review

1. **“Circumstances for heavier or lighter punishment provided in this Law”**: the specific provisions.
2. **“Limits of the statutory penalty”**: interaction with the statutory penalty ranges of specific offences.
3. **Boundary with Article 63 (mitigated punishment)**: left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 62 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SentencingWithinRangeCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/SentencingWithinRangeCrime.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
