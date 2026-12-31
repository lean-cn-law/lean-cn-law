# Leniency for persons aged 75 or over: Criminal Law Art. 17-1

[中文](../../../topics/criminal/criminal-elderly-leniency.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/ElderlyLeniencyCrime.lean) · [Mapping](../../mapping/criminal/criminal-elderly-leniency.md)

Article 17-1 of the Criminal Law provides: where a person who has reached the age of seventy-five commits an intentional crime, the person may be given a lighter or mitigated punishment; where the person commits a negligent crime, the person shall be given a lighter or mitigated punishment.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 17-1.
- Distinct from the existing modules; no duplication.
- Not covered: the specific discretion of “lighter or mitigated punishment”.

## Boundaries proved by the model

- **Article 17-1 (intentional crime)**: commits intentional crime ∧ age ≥ 75 → may be given lighter or mitigated punishment.
- **Article 17-1 (negligent crime)**: commits negligent crime ∧ age ≥ 75 → shall be given lighter or mitigated punishment.

## Examples and boundaries

- Age boundaries: 74 negated; 75 and 76 established.

## Questions for legal review

1. **“Intentional crime” and “negligent crime”**: assessment.
2. **“May be given lighter or mitigated punishment”**: discretionary standard.
3. **“Shall be given lighter or mitigated punishment”**: choice between lighter and mitigated.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 17-1 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ElderlyLeniencyCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.ElderlyLeniencyCrime.lean --check-downstream` generated 23 candidates (23 valid, 0 invalid), killed 23/23 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
