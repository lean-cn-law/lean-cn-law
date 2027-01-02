# Selling infringing copies: elements and fixed-term bounds under Criminal Law Art. 218

[中文](../../../topics/criminal/criminal-infringing-copies-sale.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/InfringingCopiesSaleCrime.lean) · [Mapping](../../mapping/criminal/criminal-infringing-copies-sale.md)

Article 218 of the Criminal Law provides: for the purpose of profit, selling copies knowing them to be infringing copies provided in Article 217, where the illegal gains are huge or other serious circumstances exist — up to five years, and a fine or solely a fine.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 218; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “for profit”, “knowingly”, “infringing copies under Article 217” and “huge illegal gains or other serious circumstances”; fine; surrender, meritorious service, combined punishment; sentencing discretion.

## Boundaries proved by the model

- **Article 218 (elements)**: for profit ∧ sells infringing copies under Article 217 knowingly ∧ huge illegal gains or other serious circumstances → elements established.
- **Article 218 fixed-term bounds**: up to five years = 6–60 months.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.
- Month bounds: 5 negated, 6 and 60 established, 61 negated.

## Questions for legal review

1. **“For profit”**: assessment.
2. **“Knowingly”**: the assessment standard.
3. **“Huge illegal gains or other serious circumstances”**: amount standard and circumstances.
4. **Interaction with Article 217 elements**: left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 218 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.InfringingCopiesSaleCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/InfringingCopiesSaleCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
