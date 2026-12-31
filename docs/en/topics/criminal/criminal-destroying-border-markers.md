# Intentionally destroying border markers, boundary posts or permanent surveying markers: elements and fixed-term bounds under Criminal Law Art. 323

[中文](../../../topics/criminal/criminal-destroying-border-markers.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/DestroyingBorderMarkersCrime.lean) · [Mapping](../../mapping/criminal/criminal-destroying-border-markers.md)

Article 323 of the Criminal Law provides: intentionally destroying boundary tablets or boundary posts on the national border, or permanent surveying markers — up to three years or criminal detention.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 323; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “boundary tablets or posts on the national border”, “permanent surveying markers” and “intentionally destroying”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention.

## Boundaries proved by the model

- **Article 323 (elements)**: intentionally destroys boundary tablets or posts on the national border ∨ intentionally destroys permanent surveying markers → elements established.
- **Article 323 fixed-term bounds**: up to three years = 6–36 months (criminal detention not modeled).

## Examples and boundaries

- Alternative elements: either object intentionally destroyed → established; both negated → negated; one undetermined with the other negated → undetermined; one undetermined with the other established → established.
- Month bounds: 5 negated, 6 and 36 established, 37 negated.

## Questions for legal review

1. **“Boundary tablets or posts on the national border”**: the scope of objects.
2. **“Permanent surveying markers”**: scope and assessment.
3. **“Intentionally destroying”**: forms of conduct and any severity requirement.
4. **Relationship with intentional destruction of property and other offences**: concurrence is left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 323 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DestroyingBorderMarkersCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/DestroyingBorderMarkersCrime.lean --check-downstream` generated 19 candidates (19 valid, 0 invalid), killed 19/19 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
