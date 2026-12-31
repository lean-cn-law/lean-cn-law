# Execution of criminal detention and monthly home-visit days: the day range under Criminal Law Art. 43

[中文](../../../topics/criminal/criminal-detention-home-visit-days.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/DetentionHomeVisitDaysCrime.lean) · [Mapping](../../mapping/criminal/criminal-detention-home-visit-days.md)

Article 43 of the Criminal Law provides: offenders sentenced to criminal detention are executed by public security organs nearby. During execution, an offender sentenced to criminal detention may go home for one to two days each month; where the offender participates in labor, appropriate remuneration may be given.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 43.
- Distinct from the existing general-part modules; no duplication.
- Not covered: discretion whether to permit home visits (“may”), appropriate remuneration for labor, execution arrangements by public security organs nearby; the Article 42 detention term and Article 44 term credit.

## Boundaries proved by the model

- **Article 43 para. 2 (monthly home-visit days)**: the monthly home-visit days of an offender in criminal detention must be between 1 and 2 days (inclusive).

## Examples and boundaries

- Day bounds: 0 days negated, 1 and 2 days established, 3 days negated.

## Questions for legal review

1. **“One to two days”**: whether it refers only to the day range of permitted home visits.
2. **Discretion of “may go home”**: approval conditions and procedure (not modeled).
3. **“Appropriate remuneration”**: standard (not modeled).

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 43 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DetentionHomeVisitDaysCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/DetentionHomeVisitDaysCrime.lean --check-downstream` generated 8 candidates (8 valid, 0 invalid), killed 8/8 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
