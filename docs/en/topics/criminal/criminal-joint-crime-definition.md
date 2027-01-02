# Joint crime: requirements and exclusion of joint negligence under Criminal Law Art. 25

[中文](../../../topics/criminal/criminal-joint-crime-definition.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/JointCrimeDefinitionCrime.lean) · [Mapping](../../mapping/criminal/criminal-joint-crime-definition.md)

Article 25 of the Criminal Law provides: a joint crime is an intentional crime committed by two or more persons jointly. Where two or more persons commit a crime through joint negligence, it is not treated as a joint crime; those who should bear criminal responsibility are punished respectively according to the crimes they committed.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 25.
- Distinct from the existing general-part modules; no duplication.
- Not covered: the assessment of “two or more persons”, “joint intentional crime”, “joint negligent crime” and “should bear criminal responsibility”; classification of joint offenders and the punishment principles in Articles 26–29; sentencing discretion for “punished respectively”.

## Boundaries proved by the model

- **Article 25 para. 1 (joint crime)**: two or more persons ∧ joint intentional crime → joint crime established.
- **Article 25 para. 2 (exclusion of joint negligence)**: two or more persons ∧ joint negligent crime → not treated as a joint crime.

## Examples and boundaries

- Para. 1: both elements established → joint crime established; any element negated → not established; with no element negated, an undetermined element → undetermined.
- Para. 2: both elements established → not treated as a joint crime; any element negated → exclusion not established; with no element negated, an undetermined element → undetermined.

## Questions for legal review

1. **“Two or more persons”**: joint crime involving unit crimes and the interaction with Articles 30 and 31.
2. **“Joint intentional crime”**: assessment of joint intent.
3. **“Joint negligent crime”**: the assessment standard and the interaction with “punished respectively”.
4. **Classification of joint offenders and punishment principles**: not modeled.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 25 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.JointCrimeDefinitionCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/JointCrimeDefinitionCrime.lean --check-downstream` generated 12 candidates (12 valid, 0 invalid), killed 12/12 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
