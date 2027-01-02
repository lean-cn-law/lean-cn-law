# Definition of serious injury: the three categories under Criminal Law Art. 95

[中文](../../../topics/criminal/criminal-serious-injury-definition.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/SeriousInjuryDefinitionCrime.lean) · [Mapping](../../mapping/criminal/criminal-serious-injury-definition.md)

Article 95 of the Criminal Law provides: “serious injury” as used in this Law means: (1) injury causing disability of a limb or disfigurement; (2) injury causing loss of hearing, sight or the function of any other organ; (3) other injury causing major harm to personal health.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 95.
- Distinct from the existing general-part modules; no duplication.
- Not covered: the assessment of “disability of a limb or disfigurement”, “loss of hearing, sight or other organ function” and “other major harm to personal health”; application of forensic injury assessment standards.

## Boundaries proved by the model

- **Article 95 (serious injury)**: belongs to disability of a limb or disfigurement, loss of hearing, sight or other organ function, or other major harm to personal health → serious injury.

## Examples and boundaries

- Three-way alternative: any category established → serious injury; all three negated → not; one undetermined with the rest negated → undetermined.

## Questions for legal review

1. **“Disability of a limb or disfigurement”**: scope.
2. **“Loss of hearing, sight or other organ function”**: scope.
3. **“Other major harm to personal health”**: specific assessment standard.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 95 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SeriousInjuryDefinitionCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/SeriousInjuryDefinitionCrime.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
