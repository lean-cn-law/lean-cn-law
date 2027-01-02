# Special recidivism: elements under Criminal Law Art. 66

[中文](../../../topics/criminal/criminal-special-recidivism.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/SpecialRecidivismCrime.lean) · [Mapping](../../mapping/criminal/criminal-special-recidivism.md)

Article 66 of the Criminal Law provides: offenders of crimes endangering national security, terrorist activities, or organized crimes of a gangland nature who, after the punishment has been completely executed or pardoned, commit again at any time any crime of the above categories, are all treated as recidivists.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 66.
- Distinct from the existing general-part modules; no duplication.
- Not covered: the assessment of “crimes endangering national security, terrorist activities, organized crimes of a gangland nature”, “punishment completed or pardoned” and “commits again any listed category crime”; Article 65 general recidivism, Article 67 surrender, Article 68 meritorious service; combined punishment and sentencing discretion.

## Boundaries proved by the model

- **Article 66 (special recidivism)**: prior crime in the listed categories ∧ after punishment completed or pardoned ∧ commits again at any time any listed category crime → treated as recidivist.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; an undetermined element → undetermined; all established → established.
- This article imposes no time limit (“at any time”), unlike the five-year limit of Article 65 general recidivism (Article 65 not modeled).

## Questions for legal review

1. **“Crimes endangering national security, terrorist activities, organized crimes of a gangland nature”**: scope and specific offences.
2. **“Punishment completed or pardoned”**: the assessment standard.
3. **“Commits again at any time any listed category crime”**: interaction with Article 65 general recidivism.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 66 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SpecialRecidivismCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/SpecialRecidivismCrime.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
