# Application of the General Part to other laws with penal provisions: the two tiers under Criminal Law Art. 101

[中文](../../../topics/criminal/criminal-general-part-applicability.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/GeneralPartApplicabilityCrime.lean) · [Mapping](../../mapping/criminal/criminal-general-part-applicability.md)

Article 101 of the Criminal Law provides: the General Part of this Law applies to other laws that contain penal provisions, except where those other laws have special provisions.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 101.
- Distinct from the existing general-part modules; no duplication.
- Not covered: the assessment of “other law with penal provisions” and “special provisions”; validity and conflict resolution of penal provisions in other laws.

## Boundaries proved by the model

- **Article 101 (General Part vs special provisions tiers)**: other law with penal provisions ∧ no special provision → General Part applies; other law with penal provisions ∧ special provision → special provision applies; the tiers are exclusive.

## Examples and boundaries

- Exclusivity: other law with penal provisions and no special provision → first tier established, second negated; with special provision → the reverse; special provision undetermined → both tiers undetermined.

## Questions for legal review

1. **“Other law with penal provisions”**: scope.
2. **“Special provisions”**: meaning and assessment standard.
3. **Special provisions in single-law criminal statutes and ancillary criminal law**: left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 101 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.GeneralPartApplicabilityCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/GeneralPartApplicabilityCrime.lean --check-downstream` generated 13 candidates (13 valid, 0 invalid), killed 13/13 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
