# Cases not subject to the limitation period: elements under Criminal Law Art. 88

[中文](../../../topics/criminal/criminal-limitation-exemption.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/LimitationExemptionCrime.lean) · [Mapping](../../mapping/criminal/criminal-limitation-exemption.md)

Article 88 of the Criminal Law provides: after the people's procuratorate, public security organ or state security organ has filed a case for investigation, or the people's court has accepted the case, if the offender evades investigation or trial, the case is not subject to the limitation period. Where a victim files a complaint within the limitation period, and the people's court, people's procuratorate or public security organ should file a case but does not, the case is not subject to the limitation period.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 88.
- Distinct from the existing general-part modules; no duplication.
- Not covered: the assessment of “filing a case for investigation”, “accepting the case”, “evading investigation or trial”, “within the limitation period” and “should file but does not”; the Article 87 limitation periods themselves; Article 89 commencement and interruption.

## Boundaries proved by the model

- **Article 88 para. 1 (evading investigation or trial)**: (case filed for investigation or accepted) ∧ evades investigation or trial → not subject to the limitation period.
- **Article 88 para. 2 (victim complaint without filing)**: victim complains within the limitation period ∧ should file but does not → not subject to the limitation period.

## Examples and boundaries

- Para. 1: after filing or acceptance and evading investigation or trial → established; any element negated → negated; with no element negated, an undetermined element → undetermined.
- Para. 2: victim complains within the limitation period and should file but does not → established; any element negated → negated; with no element negated, an undetermined element → undetermined.

## Questions for legal review

1. **“Filing a case for investigation” and “accepting the case”**: timing and scope.
2. **“Evading investigation or trial”**: forms of conduct.
3. **“Victim files a complaint within the limitation period”**: scope.
4. **“Should file but does not”**: the assessment standard.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 88 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.LimitationExemptionCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/LimitationExemptionCrime.lean --check-downstream` generated 12 candidates (12 valid, 0 invalid), killed 12/12 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
