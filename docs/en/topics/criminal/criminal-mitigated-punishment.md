# Mitigated punishment: statutory mitigation and approved mitigation under Criminal Law Art. 63

[中文](../../../topics/criminal/criminal-mitigated-punishment.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/MitigatedPunishmentCrime.lean) · [Mapping](../../mapping/criminal/criminal-mitigated-punishment.md)

Article 63 of the Criminal Law provides: where an offender has circumstances for mitigated punishment provided in this Law, punishment shall be imposed below the statutory penalty; where this Law provides several sentencing ranges, punishment shall be imposed within the next lower sentencing range of the statutory range. Although an offender does not have circumstances for mitigated punishment provided in this Law, the offender may, in light of the special circumstances of the case and upon approval by the Supreme People's Court, be sentenced below the statutory penalty.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 63.
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “circumstances for mitigated punishment provided in this Law”, “below the statutory penalty”, “next lower sentencing range”, “special circumstances of the case” and “approval by the Supreme People's Court”.

## Boundaries proved by the model

- **Article 63 para. 1 first sentence (below statutory range)**: has statutory mitigating circumstances ∧ sentenced below the statutory penalty → requirement satisfied.
- **Article 63 para. 1 second sentence (next lower range)**: has statutory mitigating circumstances ∧ several sentencing ranges ∧ sentenced within the next lower range → requirement satisfied.
- **Article 63 para. 2 (special circumstances approved by SPC)**: lacks statutory mitigating circumstances ∧ special circumstances of the case ∧ approved by the Supreme People's Court → may be sentenced below the statutory penalty.

## Examples and boundaries

- Para. 1 first sentence two-way conjunction, second sentence three-way conjunction, para. 2 three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Circumstances for mitigated punishment provided in this Law”**: scope.
2. **“Below the statutory penalty”**: lower boundary and conversion of punishment types.
3. **“Next lower sentencing range”**: identification of multiple sentencing ranges.
4. **“Special circumstances of the case” and SPC approval procedure**: left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 63 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.MitigatedPunishmentCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/MitigatedPunishmentCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
