# Repayment of legitimate debts from confiscated property: the three requirements under Criminal Law Art. 60

[中文](../../../topics/criminal/criminal-debt-repayment-confiscated-property.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/DebtRepaymentConfiscatedPropertyCrime.lean) · [Mapping](../../mapping/criminal/criminal-debt-repayment-confiscated-property.md)

Article 60 of the Criminal Law provides: where legitimate debts owed by the offender before confiscation of property need to be repaid from the confiscated property, they shall be repaid upon the request of the creditors.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 60.
- Distinct from the existing general-part modules; no duplication.
- Not covered: the assessment of “legitimate debts”, “before confiscation”, “need to be repaid from confiscated property” and “creditor request”; priority of repayment; the Article 59 scope of confiscation.

## Boundaries proved by the model

- **Article 60 (repayment from confiscated property)**: legitimate debts owed before confiscation ∧ need to be repaid from confiscated property ∧ creditor requests → shall be repaid from confiscated property.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Legitimate debts”**: scope and assessment standard.
2. **“Need to be repaid from confiscated property”**: the assessment standard.
3. **Priority of repayment**: relationship with Article 36 civil compensation and others (not modeled).

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 60 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DebtRepaymentConfiscatedPropertyCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/DebtRepaymentConfiscatedPropertyCrime.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
