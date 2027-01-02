# Bribery by financial institution staff: elements and offence referral under Criminal Law Art. 184

[中文](../../../topics/criminal/criminal-financial-bribery-referral.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/FinancialBriberyReferralCrime.lean) · [Mapping](../../mapping/criminal/criminal-financial-bribery-referral.md)

Article 184 of the Criminal Law provides: bank or other financial institution staff who, in financial activities, solicit property from others or illegally accept property from others to seek benefits for them, or in violation of State regulations accept rebates or service fees under various names and keep them for themselves, are convicted and punished under Article 163. Where staff of State-owned financial institutions, or persons delegated by State-owned financial institutions to perform public duties in non-State-owned financial institutions, commit the act in the preceding paragraph, they are convicted and punished under Articles 385 and 386.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 184.
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “bank or financial institution staff”, “financial activities”, “soliciting or illegally accepting property to seek benefits for others”, “taking rebates or service fees for self” and “persons delegated to perform public duties in non-State-owned financial institutions”; the quantitative standards and sentencing of Articles 163, 385 and 386.

## Boundaries proved by the model

- **Article 184 para. 1 (elements)**: bank or financial institution staff ∧ in financial activities ∧ solicits or illegally accepts property to seek benefits for others or takes rebates or service fees for self → convicted and punished under Article 163.
- **Article 184 para. 2 (elements)**: staff of State-owned financial institutions or persons delegated to perform public duties in non-State-owned financial institutions ∧ commits the act in the preceding paragraph → convicted and punished under Articles 385 and 386.

## Examples and boundaries

- Para. 1: all three elements established → referral established; any element negated → negated; with no element negated, an undetermined element → undetermined.
- Para. 2: both elements established → referral established; any element negated → negated; with no element negated, an undetermined element → undetermined.

## Questions for legal review

1. **“In financial activities”**: scope.
2. **“Rebates and service fees”**: scope and what “in violation of State regulations” refers to.
3. **“Persons delegated by State-owned financial institutions to perform public duties in non-State-owned financial institutions”**: scope.
4. **Interaction with Articles 163, 385 and 386**: not modeled.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 184 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.FinancialBriberyReferralCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/FinancialBriberyReferralCrime.lean --check-downstream` generated 16 candidates (16 valid, 0 invalid), killed 16/16 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
