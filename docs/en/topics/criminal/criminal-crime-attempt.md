# Attempt of a crime: elements under Criminal Law Art. 23

[中文](../../../topics/criminal/criminal-crime-attempt.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/CrimeAttemptCrime.lean) · [Mapping](../../mapping/criminal/criminal-crime-attempt.md)

Article 23 of the Criminal Law provides: a crime that has been commenced but fails to succeed because of reasons independent of the offender's will is an attempt. For an attempted offender, punishment may be given more leniently or mitigated by reference to an accomplished crime.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 23.
- Distinct from the existing general-part modules; no duplication.
- Not covered: the assessment of “has commenced committing the crime”, “does not succeed” and “reasons outside the offender's will”; the para. 2 leniency; the boundary with preparation and desistance.

## Boundaries proved by the model

- **Article 23 para. 1 (elements)**: has commenced committing the crime ∧ does not succeed ∧ fails due to reasons outside the offender's will → attempt established.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Has commenced committing the crime”**: the standard for commencement of the act.
2. **“Does not succeed”**: assessment that the result has not occurred.
3. **“Reasons outside the offender's will”**: scope.
4. **Boundary with preparation and desistance**: interaction with Articles 22 and 24.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 23 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.CrimeAttemptCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/CrimeAttemptCrime.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
