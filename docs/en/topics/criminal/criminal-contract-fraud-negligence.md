# Dereliction of duty in signing or performing contracts resulting in fraud: elements and fixed-term bounds under Criminal Law Art. 167

[中文](../../../topics/criminal/criminal-contract-fraud-negligence.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/ContractFraudNegligenceCrime.lean) · [Mapping](../../mapping/criminal/criminal-contract-fraud-negligence.md)

Article 167 of the Criminal Law provides: directly responsible personnel of State-owned companies, enterprises and institutions who, in signing or performing contracts, are defrauded due to serious irresponsibility, causing major losses to State interests — up to three years or criminal detention; causing especially major losses to State interests: three to seven years.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 167; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “directly responsible personnel of State-owned companies, enterprises and institutions”, “in signing or performing contracts”, “seriously irresponsible and defrauded”, “major losses to State interests” and “especially major losses”; criminal detention; surrender, meritorious service, combined punishment; sentencing discretion.

## Boundaries proved by the model

- **Article 167 (elements)**: directly responsible personnel of State-owned companies, enterprises and institutions ∧ in signing or performing contracts ∧ defrauded due to serious irresponsibility ∧ causes major losses to State interests → elements established.
- **Article 167 (two penalty tiers)**: elements established and no especially major loss → basic tier; elements established and especially major loss → aggravated tier; the tiers are exclusive.
- **Article 167 fixed-term bounds**: basic tier up to three years = 6–36 months; aggravated tier three to seven years = 36–84 months.

## Examples and boundaries

- Four-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.
- Exclusivity: when elements are established and especially major loss is undetermined, both tiers are undetermined.
- Month bounds: in the 6–36 tier, 5 negated, 6 and 36 established, 37 negated; in the 36–84 tier, 35 negated, 36 and 84 established, 85 negated.

## Questions for legal review

1. **“Directly responsible personnel”**: scope.
2. **“Seriously irresponsible and defrauded”**: the assessment standard.
3. **“Major losses” and “especially major losses to State interests”**: the assessment standard.
4. **Boundary with Article 168 (dereliction of duty by personnel of State-owned companies, enterprises and institutions)**: left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 167 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ContractFraudNegligenceCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ContractFraudNegligenceCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
