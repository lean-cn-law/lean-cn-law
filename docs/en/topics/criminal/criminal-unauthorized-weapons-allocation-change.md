# Changing the allocation use of weapons and equipment without authorization: elements and fixed-term bounds under Criminal Law Art. 437

[中文](../../../topics/criminal/criminal-unauthorized-weapons-allocation-change.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/UnauthorizedWeaponsAllocationChangeCrime.lean) · [Mapping](../../mapping/criminal/criminal-unauthorized-weapons-allocation-change.md)

Article 437 of the Criminal Law provides: violating weapons equipment management regulations and changing the allocation use of weapons and equipment without authorization, causing serious consequences — up to three years or criminal detention; causing especially serious consequences: three to seven years.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 437; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “weapons equipment management regulations”, “changing the allocation use of weapons and equipment without authorization”, “serious consequences” and “especially serious consequences”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention.

## Boundaries proved by the model

- **Article 437 (elements)**: violates weapons equipment management regulations ∧ changes the allocation use of weapons and equipment without authorization ∧ causes serious consequences → elements established.
- **Article 437 (two penalty tiers)**: elements established and consequences not especially serious → basic tier; elements established and especially serious consequences → aggravated tier; the tiers are exclusive.
- **Article 437 fixed-term bounds**: basic tier up to three years = 6–36 months; aggravated tier three to seven years = 36–84 months.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.
- Exclusivity: when elements are established and especially serious consequences are undetermined, both tiers are undetermined.
- Month bounds: in the 6–36 tier, 5 negated, 6 and 36 established, 37 negated; in the 36–84 tier, 35 negated, 36 and 84 established, 85 negated.

## Questions for legal review

1. **“Weapons equipment management regulations”**: scope.
2. **“Allocation use”**: meaning and forms of unauthorized change.
3. **“Serious consequences” and “especially serious consequences”**: the assessment standard.
4. **Boundary with Article 436 (accidents involving weapons and equipment) and other offences**: left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 437 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.UnauthorizedWeaponsAllocationChangeCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/UnauthorizedWeaponsAllocationChangeCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
