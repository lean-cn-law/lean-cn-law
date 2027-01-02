# Personnel of hotels and similar units organizing, forcing, inducing, harbouring or introducing prostitution under Criminal Law Art. 361

[中文](../../../topics/criminal/criminal-hotel-prostitution-facilitation.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/HotelProstitutionFacilitationCrime.lean) · [Mapping](../../mapping/criminal/criminal-hotel-prostitution-facilitation.md)

Article 361 of the Criminal Law provides: personnel of hotels, catering services, cultural and entertainment businesses, taxi services and similar units who, using the conditions of their unit, organize, force, induce, harbour or introduce others into prostitution — convicted and punished under Articles 358 and 359. Where the principal person in charge of a unit listed in the preceding paragraph commits the crime in the preceding paragraph: punished more severely.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 361.
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “personnel of listed units”, “using the unit's conditions”, “organizing, forcing, inducing, harbouring or introducing others into prostitution” and “principal person in charge”; the elements and penalties of Articles 358 and 359; the concrete extent of “punished more severely”.

## Boundaries proved by the model

- **Article 361 para. 1 (elements)**: personnel of listed units ∧ uses the unit's conditions ∧ organizes, forces, induces, harbours or introduces others into prostitution → convicted and punished under Articles 358 and 359.
- **Article 361 para. 2 (principal punished more severely)**: principal person in charge of a listed unit ∧ commits the para. 1 crime → punished more severely.

## Examples and boundaries

- Para. 1 three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → referral established.
- Para. 2 two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; both established → established.

## Questions for legal review

1. **“Personnel of listed units”**: scope of the listed industries.
2. **“Using the unit's conditions”**: the assessment standard.
3. **“Principal person in charge of the unit”**: scope.
4. **Concrete extent of “punished more severely”**: left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 361 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.HotelProstitutionFacilitationCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/HotelProstitutionFacilitationCrime.lean --check-downstream` generated 16 candidates (16 valid, 0 invalid), killed 16/16 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
