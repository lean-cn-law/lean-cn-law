# Impairing liquidation: elements, fixed-term and fine bounds under Criminal Law Art. 162

[中文](../../../topics/criminal/criminal-liquidating-company-fraud.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/LiquidatingCompanyFraudCrime.lean) · [Mapping](../../mapping/criminal/criminal-liquidating-company-fraud.md)

Article 162 of the Criminal Law provides: when a company or enterprise is being liquidated, concealing property, making false entries in the balance sheet or property inventory, or distributing company or enterprise property before debts are paid, seriously harming the interests of creditors or others — for the directly responsible persons in charge and other directly responsible personnel, up to five years or criminal detention, and/or a fine of 20,000 yuan or more but 200,000 yuan or less.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 162; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “company or enterprise being liquidated”, “concealing property”, “false entries”, “distribution before debts are paid”, “seriously harming creditors or others” and “directly responsible personnel”; criminal detention; the choice between combined and sole fine; surrender, meritorious service, combined punishment; sentencing discretion.

## Boundaries proved by the model

- **Article 162 (elements)**: company or enterprise being liquidated ∧ acts of concealing property, false entries or distribution before debts are paid ∧ seriously harms creditors or others ∧ punishable subject is the directly responsible personnel → elements established.
- **Article 162 fixed-term bounds**: up to five years = 6–60 months.
- **Article 162 fine bounds**: 2,000,000–20,000,000 fen (20,000 yuan or more up to 200,000 yuan, inclusive; 1 yuan = 100 fen).

## Examples and boundaries

- Four-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.
- Fixed-term: 5 months negated, 6 and 60 months established, 61 negated.
- Fine: 1,999,999 fen negated, 2,000,000 fen established, 20,000,000 fen established, 20,000,001 fen negated.

## Questions for legal review

1. **“Concealing property”, “false entries”, “distribution before debts are paid”**: specific forms of conduct.
2. **“Seriously harming creditors or others”**: the assessment standard.
3. **“Directly responsible persons in charge and other directly responsible personnel”**: scope.
4. **Combined or sole fine**: the selection standard (not modeled).

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 162 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.LiquidatingCompanyFraudCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/LiquidatingCompanyFraudCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
