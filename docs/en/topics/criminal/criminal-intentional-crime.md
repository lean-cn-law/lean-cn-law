# Intentional crime: definition and criminal liability under Criminal Law Art. 14

[中文](../../../topics/criminal/criminal-intentional-crime.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/IntentionalCrime.lean) · [Mapping](../../mapping/criminal/criminal-intentional-crime.md)

Article 14 of the Criminal Law provides: knowingly committing an act that will cause harmful social consequences and hoping for or allowing such consequences to occur, thereby constituting a crime, is an intentional crime. An intentional crime shall bear criminal responsibility.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 14.
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “knowingly”, “hopes for or allows”, “harmful social consequence” and “thus constitutes a crime”; the definition of crime in Article 13 and the elements of specific offences.

## Boundaries proved by the model

- **Article 14 para. 1 (definition)**: knows the act will cause harmful social consequence ∧ hopes for or allows the consequence ∧ thus constitutes a crime → intentional crime.
- **Article 14 para. 2 (liability)**: intentional crime → shall bear criminal responsibility.

## Examples and boundaries

- Para. 1 three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Knowingly”**: the assessment standard.
2. **“Hopes for or allows”**: distinction between direct and indirect intent.
3. **“Harmful social consequence”**: assessment.
4. **Boundary with Article 15 (negligent crime)**: left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 14 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.IntentionalCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.IntentionalCrime.lean --check-downstream` generated 12 candidates (12 valid, 0 invalid), killed 12/12 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
