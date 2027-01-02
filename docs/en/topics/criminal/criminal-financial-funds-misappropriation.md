# Financial institution staff misappropriating funds: elements and offence referral under Criminal Law Art. 185

[中文](../../../topics/criminal/criminal-financial-funds-misappropriation.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/FinancialFundsMisappropriationCrime.lean) · [Mapping](../../mapping/criminal/criminal-financial-funds-misappropriation.md)

Article 185 of the Criminal Law provides: staff of commercial banks, stock exchanges, futures exchanges, securities companies, futures brokerage companies, insurance companies or other financial institutions who, taking advantage of their position, misappropriate funds of their unit or of clients, are convicted and punished under Article 272. Where staff of State-owned commercial banks, stock exchanges, futures exchanges, securities companies, futures brokerage companies, insurance companies or other State-owned financial institutions, or persons delegated by such institutions to perform public duties in non-State-owned institutions referred to in the preceding paragraph, commit the act in the preceding paragraph, they are convicted and punished under Article 384.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 185.
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “financial institution staff”, “taking advantage of position”, “misappropriating unit or client funds” and “persons delegated to perform public duties in non-State-owned institutions”; the quantitative standards and sentencing of Articles 272 and 384.

## Boundaries proved by the model

- **Article 185 para. 1 (elements)**: staff of commercial banks and other financial institutions ∧ takes advantage of position ∧ misappropriates unit or client funds → convicted and punished under Article 272.
- **Article 185 para. 2 (elements)**: staff of State-owned financial institutions or persons delegated to perform public duties in non-State-owned institutions ∧ commits the act in the preceding paragraph → convicted and punished under Article 384.

## Examples and boundaries

- Para. 1: all three elements established → referral established; any element negated → negated; with no element negated, an undetermined element → undetermined.
- Para. 2: both elements established → referral established; any element negated → negated; with no element negated, an undetermined element → undetermined.

## Questions for legal review

1. **“Taking advantage of position”**: the assessment standard.
2. **“Misappropriating unit or client funds”**: scope.
3. **“Persons delegated by State-owned financial institutions to perform public duties in non-State-owned institutions”**: scope.
4. **Interaction with Articles 272 and 384**: not modeled.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 185 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.FinancialFundsMisappropriationCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/FinancialFundsMisappropriationCrime.lean --check-downstream` generated 16 candidates (16 valid, 0 invalid), killed 16/16 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
