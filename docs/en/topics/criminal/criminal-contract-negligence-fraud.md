# State organ personnel defrauded through gross negligence in concluding or performing contracts: elements and fixed-term bounds under Criminal Law Art. 406

[中文](../../../topics/criminal/criminal-contract-negligence-fraud.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/ContractNegligenceFraudCrime.lean) · [Mapping](../../mapping/criminal/criminal-contract-negligence-fraud.md)

Article 406 of the Criminal Law provides: state organ personnel who, in the course of concluding or performing a contract, are defrauded because of gross negligence and thereby cause major losses to state interests — up to three years or criminal detention; causing especially major losses: three to seven years.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 406; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “state organ personnel”, “in the course of concluding or performing a contract”, “gross negligence”, “defrauded”, “major losses” and “especially major losses”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention.

## Boundaries proved by the model

- **Article 406 (elements)**: state organ personnel in the course of concluding or performing a contract ∧ defrauded because of gross negligence ∧ cause major losses to state interests → elements established.
- **Article 406 (two penalty tiers)**: elements established and no especially major losses → basic tier; elements established and especially major losses → aggravated tier; the tiers are exclusive.
- **Article 406 fixed-term bounds**: basic tier up to three years = 6–36 months; aggravated tier three to seven years = 36–84 months.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; an undetermined element → undetermined; all established → established.
- Exclusivity: when elements are established and especially major losses are undetermined, both tiers are undetermined.
- Month bounds: in the 6–36 tier, 5 negated, 6 and 36 established, 37 negated; in the 36–84 tier, 35 negated, 36 and 84 established, 85 negated.

## Questions for legal review

1. **“State organ personnel”**: scope.
2. **“In the course of concluding or performing a contract”**: timing and scope.
3. **“Gross negligence”**: the assessment standard.
4. **“Major losses” and “especially major losses”**: the amount thresholds.
5. **Concurrence with dereliction of duty and other offences**: left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 406 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ContractNegligenceFraudCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ContractNegligenceFraudCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
