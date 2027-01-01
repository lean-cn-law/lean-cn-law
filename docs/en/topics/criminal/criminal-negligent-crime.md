# Negligent crime: definition and criminal liability under Criminal Law Art. 15

[中文](../../../topics/criminal/criminal-negligent-crime.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/NegligentCrime.lean) · [Mapping](../../mapping/criminal/criminal-negligent-crime.md)

Article 15 of the Criminal Law provides: where a person should have foreseen that his act might cause harmful social consequences, but fails to foresee them due to negligence, or has foreseen them but believes they can be avoided, and the consequences occur, it is a negligent crime. A negligent crime bears criminal responsibility only where the law provides.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 15.
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “should have foreseen”, “fails to foresee due to negligence”, “believes it can be avoided”, “harmful social consequence” and “the law provides”; the elements of specific offences.

## Boundaries proved by the model

- **Article 15 para. 1 (definition)**: should foresee ∧ (negligent inadvertence or foresees but believes avoidable) ∧ result occurs → negligent crime.
- **Article 15 para. 2 (liability only where law provides)**: negligent crime ∧ law provides → only then bears criminal responsibility.

## Examples and boundaries

- Negligent inadvertence and overconfidence are alternatives; if both are negated, the disjunction is negated.

## Questions for legal review

1. **“Should have foreseen”**: the standard for the duty to foresee.
2. **“Negligence” and “believes it can be avoided”**: assessment.
3. **“The law provides”**: scope of specific offences.
4. **Boundary with Article 14 (intentional crime)**: left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 15 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.NegligentCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.NegligentCrime.lean --check-downstream` generated 20 candidates (20 valid, 0 invalid), killed 20/20 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
