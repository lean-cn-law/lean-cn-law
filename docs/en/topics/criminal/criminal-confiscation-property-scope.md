# Scope and prohibitions of confiscation of property: elements under Criminal Law Art. 59

[中文](../../../topics/criminal/criminal-confiscation-property-scope.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/ConfiscationPropertyScopeCrime.lean) · [Mapping](../../mapping/criminal/criminal-confiscation-property-scope.md)

Article 59 of the Criminal Law provides: confiscation of property means the confiscation of part or all of the property owned by the offender personally. Where all property is confiscated, necessary living expenses shall be retained for the offender and his dependent family members. When confiscation of property is imposed, property owned by or due to family members of the offender shall not be confiscated.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 59.
- Distinct from the existing general-part modules; no duplication.
- Not covered: the assessment of “personal property”, “part or all”, “necessary living expenses”, “dependent family members” and “property owned by or due to family members”; Article 60 repayment of legitimate debts from confiscated property; execution procedures; surrender, meritorious service, combined punishment; sentencing discretion.

## Boundaries proved by the model

- **Article 59 para. 1 first sentence (scope)**: confiscates part ∨ confiscates all of the offender's personal property → within the scope of confiscation.
- **Article 59 para. 1 second sentence (living expenses)**: confiscates all property ∧ fails to retain necessary living expenses for the offender and dependent family → violates the retention duty.
- **Article 59 para. 2 (family property)**: when imposing confiscation ∧ confiscates property owned by or due to family members → violates the prohibition.

## Examples and boundaries

- Scope: part or all established → within scope; both negated → not within scope; one undetermined with the other negated → undetermined.
- Both violations are two-way conjunctions: any element negated → no violation; with no element negated, an undetermined element → undetermined.

## Questions for legal review

1. **“Personal property” and “part or all”**: scope.
2. **“Necessary living expenses”**: the standard.
3. **“Property owned by or due to family members”**: scope.
4. **Article 60 repayment of legitimate debts from confiscated property**: not modeled.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 59 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ConfiscationPropertyScopeCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ConfiscationPropertyScopeCrime.lean --check-downstream` generated 18 candidates (18 valid, 0 invalid), killed 18/18 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
