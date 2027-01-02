# Illegally approving land expropriation, requisition or occupation; illegally transferring state-owned land use rights at low prices: elements and fixed-term bounds under Criminal Law Art. 410

[中文](../../../topics/criminal/criminal-land-approval-transfer-abuse.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/LandApprovalTransferAbuseCrime.lean) · [Mapping](../../mapping/criminal/criminal-land-approval-transfer-abuse.md)

Article 410 of the Criminal Law provides: state organ personnel who engage in favouritism and malpractice, violate land administration regulations and abuse their power by illegally approving expropriation, requisition or occupation of land, or by illegally transferring state-owned land use rights at low prices, if the circumstances are serious — up to three years or criminal detention; causing especially major losses to state or collective interests: three to seven years.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 410; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “state organ personnel”, “favouritism and malpractice”, “abuse of power”, “land administration regulations”, “illegally approving expropriation, requisition or occupation of land”, “illegally transferring state-owned land use rights at low prices”, “serious circumstances” and “especially major losses”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention.

## Boundaries proved by the model

- **Article 410 (elements)**: state organ personnel engage in favouritism and abuse of power ∧ violate land administration regulations ∧ (illegally approve expropriation, requisition or occupation of land ∨ illegally transfer state-owned land use rights at low prices) ∧ serious circumstances → elements established.
- **Article 410 (two penalty tiers)**: elements established and no especially major losses → basic tier; elements established and especially major losses to state or collective interests → aggravated tier; the tiers are exclusive.
- **Article 410 fixed-term bounds**: basic tier up to three years = 6–36 months; aggravated tier three to seven years = 36–84 months.

## Examples and boundaries

- Conjunction plus alternative plus serious circumstances: either of the two acts established suffices; where the three common conditions all hold, one act undetermined and the other established → established, one act undetermined and the other negated → undetermined; both acts negated, or any of the three common conditions negated → negated.
- Exclusivity: when elements are established and especially major losses are undetermined, both tiers are undetermined.
- Month bounds: in the 6–36 tier, 5 negated, 6 and 36 established, 37 negated; in the 36–84 tier, 35 negated, 36 and 84 established, 85 negated.

## Questions for legal review

1. **“Land administration regulations”**: scope.
2. **“Illegally approving expropriation, requisition or occupation of land”**: forms of conduct and approval authority.
3. **“Illegally transferring state-owned land use rights at low prices”**: the low-price standard.
4. **“Serious circumstances” and “especially major losses”**: the assessment standard and thresholds.
5. **Whether “serious circumstances” is an element**: this model treats it as an element; its relation to the second tier's “especially major losses” is left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 410 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.LandApprovalTransferAbuseCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/LandApprovalTransferAbuseCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
