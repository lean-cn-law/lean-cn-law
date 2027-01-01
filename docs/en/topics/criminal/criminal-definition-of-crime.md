# Definition of crime: Criminal Law Art. 13 and its proviso

[中文](../../../topics/criminal/criminal-definition-of-crime.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/DefinitionOfCrime.lean) · [Mapping](../../mapping/criminal/criminal-definition-of-crime.md)

Article 13 of the Criminal Law provides: all acts that endanger national sovereignty, territorial integrity and security; split the State, subvert the people's democratic dictatorship or overthrow the socialist system; disrupt social or economic order; infringe on State-owned or collectively-owned property; infringe on citizens' private property; infringe on citizens' personal rights, democratic rights or other rights; or other acts harmful to society, which are punishable by criminal penalty according to law, are crimes; however, where the circumstances are significantly minor and the harm is insignificant, they are not deemed crimes.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 13.
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “circumstances significantly minor”, “harm insignificant” and “punishable by law”; the elements of specific offences and Articles 14, 15, 16.

## Boundaries proved by the model

- **Article 13 (seven categories of harmful acts)**: any one of the seven categories → harmful social act.
- **Article 13 (definition of crime)**: harmful act ∧ punishable by law ∧ not “circumstances significantly minor and harm insignificant” → crime.
- **Article 13 proviso (not deemed a crime)**: circumstances significantly minor ∧ harm insignificant → not deemed a crime.

## Examples and boundaries

- Seven-way disjunction: any one established → established; all seven negated → negated; an undetermined element with none established → undetermined.
- Definition three-way conjunction and proviso two-way conjunction work the same way.

## Questions for legal review

1. **“Circumstances significantly minor and harm insignificant”**: the assessment standard.
2. **“Punishable by criminal penalty according to law”**: interaction with statutory penalties of specific offences.
3. **Relation between the proviso and Article 16 (unforeseeable accident)**: left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 13 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DefinitionOfCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.DefinitionOfCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
