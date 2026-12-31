# Suspension of secured rights and borrowing security during reorganization: Enterprise Bankruptcy Law Art. 75

[中文](../../../topics/civil-commercial/bankruptcy-secured-rights-reorganization.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/Bankruptcy/SecuredRightsInReorganization.lean) · [Mapping](../../mapping/civil-commercial/bankruptcy-secured-rights-reorganization.md)

Article 75 of the Enterprise Bankruptcy Law provides: 在重整期间，对债务人的特定财产享有的担保权暂停行使。但是，担保物有损坏或者价值明显减少的可能，足以危害担保权人权利的，担保权人可以向人民法院请求恢复行使担保权。在重整期间，债务人或者管理人为继续营业而借款的，可以为该借款设定担保。

## Sources and scope

- The Enterprise Bankruptcy Law of the PRC (`cn_03_020`, adopted 2006-08-27, effective 2007-06-01).
- Distinct from the existing `Bankruptcy` modules; no duplication.
- Not covered: specific assessment of reorganization period, suspension, collateral risk, restoration request and borrowing security.

## Boundaries proved by the model

- **Article 75(1) first sentence**: reorganization period ∧ security right over specific debtor property suspended.
- **Article 75(1) proviso**: reorganization period ∧ risk of damage or significant value decrease sufficient to harm rights ∧ request to court to restore exercise.
- **Article 75(2)**: reorganization period ∧ debtor or administrator borrows for continued operation ∧ may provide security for the loan.

## Examples and boundaries

- Three parts modelled separately, each a conjunction; “may provide security” is treated as a discretionary action input.

## Questions for legal review

1. **“Possibility of significant value decrease”**: risk assessment standards.
2. **“Security for the loan”**: priority order of the security.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 75 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.Bankruptcy.SecuredRightsInReorganization` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.CivilCommercial.Bankruptcy.SecuredRightsInReorganization.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
