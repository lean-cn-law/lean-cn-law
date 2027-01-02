# Probation excluded for recidivists and ringleaders of criminal groups: Article 74 of the Criminal Law

[中文](../../../topics/criminal/criminal-probation-exclusion.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/ProbationExclusionCrime.lean) · [Mapping](../../mapping/criminal/criminal-probation-exclusion.md)

Article 74 of the Criminal Law provides: probation shall not be granted to recidivists or ringleaders of criminal groups.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 74.
- Distinct from the existing general-part modules; no duplication.
- Not covered: the assessment of “recidivist”, “criminal group” and “ringleader”; Article 72 probation conditions, Article 73 probation period, Articles 65 and 66 recidivism provisions, Article 26 criminal group provisions; surrender, meritorious service, combined punishment; sentencing discretion.

## Boundaries proved by the model

- **Article 74 (probation exclusion)**: recidivist ∨ ringleader of a criminal group → probation not applied.

## Examples and boundaries

- Alternative requirement: either recidivist or ringleader established → probation not applied; both negated → exclusion not established; one undetermined with the other negated → undetermined.

## Questions for legal review

1. **“Recidivist”**: interaction with Articles 65 and 66.
2. **“Ringleader of a criminal group”**: interaction with Article 26 paras. 2–3.
3. **Overlap with Article 72 probation conditions**: not modeled.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 74 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ProbationExclusionCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ProbationExclusionCrime.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
