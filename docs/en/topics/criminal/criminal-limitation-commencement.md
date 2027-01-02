# Commencement and restart of the limitation period: exclusive rules under Criminal Law Art. 89

[中文](../../../topics/criminal/criminal-limitation-commencement.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/LimitationCommencementCrime.lean) · [Mapping](../../mapping/criminal/criminal-limitation-commencement.md)

Article 89 of the Criminal Law provides: the limitation period runs from the date of the crime; where the criminal act is continuous or continuing, it runs from the date the act terminates. Where another crime is committed within the limitation period, the limitation period for the prior crime runs from the date of the later crime.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 89.
- Distinct from the existing general-part modules; no duplication.
- Not covered: the assessment of “continuous or continuing state”, “the date the act terminates” and “another crime committed within the limitation period”; the Article 87 limitation periods themselves; Article 88 cases not subject to the limitation period.

## Boundaries proved by the model

- **Article 89 para. 1 (commencement rule)**: criminal act continuous or continuing → runs from the date the act terminates; not continuous or continuing → runs from the date of the crime; the two rules are exclusive.
- **Article 89 para. 2 (restart)**: another crime committed within the limitation period → prior limitation period runs from the date of the later crime; otherwise not restarted from the later crime; the two are exclusive.

## Examples and boundaries

- Commencement: continuous or continuing state established → runs from termination established, from crime date negated; negated → the reverse; undetermined → both undetermined.
- Restart: another crime within the limitation period established → runs from the later crime established, not restarted negated; negated → the reverse; undetermined → both undetermined.

## Questions for legal review

1. **“Continuous or continuing state”**: the assessment standard.
2. **“The date the act terminates”**: the assessment standard.
3. **“Another crime committed within the limitation period”**: interaction with Articles 87 and 88.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 89 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.LimitationCommencementCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/LimitationCommencementCrime.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
