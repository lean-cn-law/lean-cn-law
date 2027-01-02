# Conditions for and prohibitions on parole: execution thresholds and exclusion under Criminal Law Art. 81

[中文](../../../topics/criminal/criminal-parole-conditions.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/ParoleConditionsCrime.lean) · [Mapping](../../mapping/criminal/criminal-parole-conditions.md)

Article 81 of the Criminal Law provides: offenders sentenced to fixed-term imprisonment who have executed half or more of the original term, or offenders sentenced to life imprisonment who have actually executed thirteen years or more, who conscientiously observe prison regulations, accept education and reform, and show true repentance and no danger of reoffending, may be granted parole. In special circumstances, with approval by the Supreme People's Court, the execution-term limits may be waived. Parole shall not be granted to recidivists or offenders sentenced to ten years or more or life imprisonment for intentional homicide, rape, robbery, kidnapping, arson, explosion, dissemination of dangerous substances, or organized violent crimes. When deciding parole, the impact on the community of residence shall be considered.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 81.
- Distinct from the existing general-part modules; no duplication.
- Not covered: “conscientiously observe prison regulations, accept education and reform, show true repentance and no danger of reoffending”, Supreme People's Court approval, impact on the community of residence; the assessment of “recidivist” and “sentenced to ten years or more or life imprisonment for listed violent crimes”; surrender, meritorious service, combined punishment; sentencing discretion.

## Boundaries proved by the model

- **Article 81 para. 1 (fixed-term execution threshold)**: half or more of the original term ↔ 2 × executed ≥ original term (months).
- **Article 81 para. 1 (life execution threshold)**: thirteen years actually executed ↔ actual executed months ≥ 156 (13 × 12).
- **Article 81 para. 2 (parole exclusion)**: recidivist ∨ sentenced to ten years or more or life imprisonment for intentional homicide, rape, robbery, kidnapping, arson, explosion, dissemination of dangerous substances, or organized violent crimes → parole not granted.

## Examples and boundaries

- Original term 60 months: 29 executed (58 < 60) negated, 30 established, 31 established.
- Life imprisonment: 155 months negated, 156 established, 157 established.
- Exclusion: either recidivist or listed violent crime established → no parole; both negated → exclusion not established; one undetermined with the other negated → undetermined.

## Questions for legal review

1. **“Half or more of the original term”**: interaction with terms after Articles 70 and 71 combined punishment.
2. **“Thirteen years actually executed”**: commencement and computation (not modeled).
3. **“Special circumstances with Supreme People's Court approval”**: assessment and procedure.
4. **“Sentenced to ten years or more or life imprisonment for listed violent crimes”**: scope.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 81 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ParoleConditionsCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ParoleConditionsCrime.lean --check-downstream` generated 18 candidates (18 valid, 0 invalid), killed 18/18 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
