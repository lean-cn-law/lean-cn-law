# Voluntary desistance from crime: elements and disposition tiers under Criminal Law Art. 24

[中文](../../../topics/criminal/criminal-voluntary-desistance.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/VoluntaryDesistanceCrime.lean) · [Mapping](../../mapping/criminal/criminal-voluntary-desistance.md)

Article 24 of the Criminal Law provides: voluntarily abandoning a crime, or voluntarily and effectively preventing the result of the crime, in the course of committing it, constitutes voluntary desistance. For the desisting offender, where no harm is caused, punishment shall be exempted; where harm is caused, punishment shall be mitigated.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 24.
- Distinct from the existing general-part modules; no duplication.
- Not covered: the assessment of “in the course of committing the crime”, “voluntarily abandoning the crime”, “voluntarily and effectively preventing the result” and “causing harm”; surrender, meritorious service, combined punishment; sentencing discretion.

## Boundaries proved by the model

- **Article 24 para. 1 (elements)**: crime in progress ∧ (voluntarily abandons the crime ∨ voluntarily and effectively prevents the result) → voluntary desistance established.
- **Article 24 para. 2 (disposition tiers)**: voluntary desistance established ∧ no harm caused → punishment shall be exempted; voluntary desistance established ∧ harm caused → punishment shall be mitigated; the tiers are exclusive.

## Examples and boundaries

- Conjunction plus alternative: where crime in progress holds, at least one of voluntary abandonment or voluntary effective prevention of the result established → established; crime not in progress or both modes negated → negated; where crime in progress holds, one mode undetermined and the other established → established, one mode undetermined and the other negated → undetermined.
- Exclusivity: when voluntary desistance is established and whether harm was caused is undetermined, both tiers are undetermined.

## Questions for legal review

1. **“In the course of committing the crime”**: boundary with preparation and attempt.
2. **“Voluntarily abandoning the crime”**: voluntariness and completeness.
3. **“Voluntarily and effectively preventing the result”**: assessment of effectiveness.
4. **“Causing harm”**: scope.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 24 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.VoluntaryDesistanceCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/VoluntaryDesistanceCrime.lean --check-downstream` generated 23 candidates (23 valid, 0 invalid), killed 23/23 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
