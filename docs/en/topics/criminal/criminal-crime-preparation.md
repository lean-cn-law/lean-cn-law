# Preparation for a crime: elements under Criminal Law Art. 22

[中文](../../../topics/criminal/criminal-crime-preparation.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/CrimePreparationCrime.lean) · [Mapping](../../mapping/criminal/criminal-crime-preparation.md)

Article 22 of the Criminal Law provides: preparing tools or creating conditions for the purpose of committing a crime is preparation for a crime. For a preparer, punishment may be given more leniently, mitigated or exempted by reference to an accomplished crime.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 22.
- Distinct from the existing general-part modules; no duplication.
- Not covered: the assessment of “for the purpose of crime”, “preparing tools” and “creating conditions”; the para. 2 leniency; the boundary with attempt and desistance.

## Boundaries proved by the model

- **Article 22 para. 1 (elements)**: for the purpose of crime ∧ (prepares tools ∨ creates conditions) → preparation for a crime established.

## Examples and boundaries

- Conjunction plus alternative: where purpose of crime holds, at least one of preparing tools or creating conditions established → established; purpose of crime negated or both acts negated → negated; where purpose of crime holds, one act undetermined and the other established → established, one act undetermined and the other negated → undetermined.

## Questions for legal review

1. **“For the purpose of crime”**: assessment of subjective purpose.
2. **“Preparing tools” and “creating conditions”**: forms of conduct.
3. **Boundary with attempt and desistance**: interaction with Articles 23 and 24 (separate modules).

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 22 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.CrimePreparationCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/CrimePreparationCrime.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
