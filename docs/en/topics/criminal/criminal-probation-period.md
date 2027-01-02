# Probation period: closed-interval verification of Criminal Law Art. 73

[中文](../../../topics/criminal/criminal-probation-period.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/ProbationPeriodCrime.lean) · [Mapping](../../mapping/criminal/criminal-probation-period.md)

Article 73 of the Criminal Law provides: the probation period for criminal detention is from the term originally imposed up to one year, but not less than two months. The probation period for fixed-term imprisonment is from the term originally imposed up to five years, but not less than one year. The probation period runs from the date the judgment becomes final.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 73; supporting source is Article 99 (above, below and within include the number itself).
- Distinct from the existing general-part modules; no duplication.
- Not covered: announcing the “original term” and probation period, para. 3 commencement date, Article 72 probation conditions, revocation of probation, combined punishment and sentencing discretion.

## Boundaries proved by the model

- **Article 73 para. 1 (detention probation period)**: original detention term ≤ probation period ≤ 12 months, and probation period ≥ 2 months (i.e. [max(original term, 2), 12]).
- **Article 73 para. 2 (fixed-term probation period)**: original fixed-term term ≤ probation period ≤ 60 months, and probation period ≥ 12 months (i.e. [max(original term, 12), 60]).

## Examples and boundaries

- Detention: with an original term of 3 months, a 2-month probation period is negated (below the original term), 3 and 12 months are established, and 13 months is negated; with an original term of 1 month, 1 month is negated (below the 2-month floor) and 2 months is established.
- Fixed-term: with an original term of 24 months, 11 months is negated, 12 months is negated (below the original term), 24 and 60 months are established, and 61 months is negated; with an original term of 6 months, 12 months is established.

## Questions for legal review

1. **“Original term”**: the term imposed in the judgment, and its interaction with the detention term range in Article 42 (1–6 months).
2. **Para. 3 commencement date**: runs from the date the judgment becomes final (not modeled).
3. **Interaction with Article 72 probation conditions and Article 74 exclusions**: not modeled.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 73 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ProbationPeriodCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ProbationPeriodCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
